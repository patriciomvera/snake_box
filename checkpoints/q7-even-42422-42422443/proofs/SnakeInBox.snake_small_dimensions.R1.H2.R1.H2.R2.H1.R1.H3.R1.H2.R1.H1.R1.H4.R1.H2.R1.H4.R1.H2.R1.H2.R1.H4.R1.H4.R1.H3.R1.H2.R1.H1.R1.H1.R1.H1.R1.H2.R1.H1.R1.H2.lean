import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s26159 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473751) (lf 90117) (lf 90117)) (node (lf 2214797329) (lf 1134999473395957800) (lf 2214797329) (lf 2214797329)) (node (lf 8486466157489704943750) (lf 945860934504169484) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1639378441399468076) (lf 1098979471933243440) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 900812293645844612) (lf 116561319460908) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 59927477723179) (lf 109955995140140) (lf 59927477723179) (lf 59927477723179)) (node (lf 102158438002440724053245970) (lf 1004418178778546244) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986667575) (lf 9003074060844199149628) (lf 7986667575) (lf 7986667575))) (node (node (lf 114909770817677) (lf 7600959357463881646096) (lf 114909770817677) (lf 114909770817677)) (node (lf 135802102669479) (lf 102258876825652) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733439131) (lf 666609713886167052) (lf 121510733439131) (lf 121510733439131)) (lf 9445872510601273245884)) (node (node (lf 10537361547) (lf 14362001432) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311925) (lf 117661166649416) (lf 68723839311925) (lf 68723839311925)) (node (lf 942147) (lf 1098959680723877908) (lf 942147) (lf 942147)) (lf 3490073))) (node (node (node (lf 1409359877) (lf 3260771) (lf 1409359877) (lf 1409359877)) (node (lf 1867908) (lf 1116985074618204200) (lf 1867908) (lf 1867908)) (node (lf 114912455598217) (lf 1099000915765919782) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040960209) (lf 108858631045168) (lf 16040960209) (lf 16040960209))) (node (node (lf 13624369291) (lf 79168327057424) (lf 13624369291) (lf 13624369291)) (node (lf 1071961176664260750) (lf 14227767340) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327672045651) (lf 14765514844) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905775554745) (lf 120959567364166) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12013723795) (lf 10469212184) (lf 12013723795) (lf 12013723795)) (node (lf 31339772715033) (lf 14630469684) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725987057749) (lf 828739301008605196) (lf 68725987057749) (lf 68725987057749)) (lf 2023647)) (node (node (lf 85837127663781805736280076) (lf 900805692213264412) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516151) (lf 123159530176596) (lf 516151) (lf 516151)) (node (lf 7852630117) (lf 828753594659766310) (lf 7852630117) (lf 7852630117)) (lf 3506479))) (node (node (node (lf 2617319431) (lf 3309941) (lf 2617319431) (lf 2617319431)) (node (lf 1035927981531660455) (lf 927837185984806956) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 44535523139655) (lf 1564720) (lf 44535523139655) (lf 44535523139655)) (node (lf 16443662547) (lf 101167015591986) (lf 16443662547) (lf 16443662547))) (node (node (lf 85771571798154) (lf 7379454313390888255504) (lf 85771571798154) (lf 85771571798154)) (node (lf 92487031319405306755432466) (lf 1117010363385823276) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 134704470319253) (lf 8707493781512778776584) (lf 134704470319253) (lf 134704470319253)) (lf 16980598971)) (node (node (lf 117108525670547) (lf 113254932512792) (lf 117108525670547) (lf 117108525670547)) (node (lf 136351858475176) (lf 136351656640566) (lf 136351858475176) (lf 136351858475176)) (node (lf 1008927827197329564) (lf 828739304229896204) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 17249018081)) (node (node (lf 121508719730829) (lf 1134992876326256668) (lf 121508719730829) (lf 121508719730829)) (node (lf 680003) (lf 1564767) (lf 680003) (lf 680003)) (node (lf 6912794663) (lf 93465468076074) (lf 6912794663) (lf 6912794663)) (lf 3350935))) (node (node (node (lf 22541666230281) (lf 3539327) (lf 22541666230281) (lf 22541666230281)) (node (lf 12416524425) (lf 100059853537324) (lf 12416524425) (lf 12416524425)) (node (lf 44535523123217) (lf 12348547128) (lf 44535523123217) (lf 44535523123217)) (node (lf 139104933028083) (lf 9002956965054864048184) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13892968591) (lf 7379481334988652527632) (lf 13892968591) (lf 13892968591)) (node (lf 64325524332597) (lf 8265042160611307880494) (lf 64325524332597) (lf 64325524332597)) (node (lf 135804116066455) (lf 101164197019656) (lf 135804116066455) (lf 135804116066455)) (lf 139105067180253)) (node (node (lf 14429642887) (lf 900819985864507416) (lf 14429642887) (lf 14429642887)) (node (lf 9224227824150620029082) (lf 1008916274136809536) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12987084341976450695248) (lf 120955675049996) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3260681)) (node (node (lf 1826977) (lf 117658213859356) (lf 1826977) (lf 1826977)) (node (lf 47834058006599) (lf 891817738707189768) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040960235) (lf 11409358890) (lf 16040960235) (lf 16040960235)) (lf 3424585)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178845) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6509830161) (lf 95668786282536) (lf 6509830161) (lf 6509830161)) (node (lf 40136939708425) (lf 105012756545548) (lf 40136939708425) (lf 40136939708425)) (node (lf 1957999) (lf 103361072824368) (lf 1957999) (lf 1957999))) (node (node (lf 2885787659) (lf 13087653934) (lf 2885787659) (lf 2885787659)) (node (lf 59926672416781) (lf 117653516058668) (lf 59926672416781) (lf 59926672416781)) (node (lf 118211795902611) (lf 1098986074036666436) (lf 118211795902611) (lf 118211795902611)) (node (lf 16712130743) (lf 114362363281476) (lf 16712130743) (lf 16712130743))) (node (node (lf 936836693155233932) (lf 9298059812248247402512) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 7010591510958326464662) (lf 109955995140148) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675210) (lf 81373255860236) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 974959)) (node (node (lf 14698111123) (lf 16912449560) (lf 14698111123) (lf 14698111123)) (node (lf 33538661785629) (lf 138551887888456) (lf 33538661785629) (lf 33538661785629)) (node (lf 1925349) (lf 101165002326036) (lf 1925349) (lf 1925349)) (lf 3522845))) (node (node (node (lf 4630683653) (lf 3211625) (lf 4630683653) (lf 4630683653)) (node (lf 56628540203047) (lf 8265042157312772997160) (lf 56628540203047) (lf 56628540203047)) (node (lf 114362699776136) (lf 12819185706) (lf 114362699776136) (lf 114362699776136)) (node (lf 15973843152) (lf 1098992666072973360) (lf 15973843152) (lf 15973843152))) (node (node (lf 24740152582155) (lf 900799095143333904) (lf 24740152582155) (lf 24740152582155)) (node (lf 26941189365777) (lf 16643981356) (lf 26941189365777) (lf 26941189365777)) (node (lf 64327135158293) (lf 15839256684) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153058410315284664) (lf 120960372670546) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14161436819) (lf 819747494782369816) (lf 14161436819) (lf 14161436819)) (node (lf 35737953542169) (lf 954876376337989684) (lf 35737953542169) (lf 35737953542169)) (node (lf 12839492372788973043740) (lf 936825693676109836) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 9445859000902036996286)) (node (node (lf 103914386186381) (lf 1008892084880769052) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564847) (lf 123159664394326) (lf 1564847) (lf 1564847)) (node (lf 15906676933) (lf 936839987327270950) (lf 15906676933) (lf 15906676933)) (lf 3162419))) (node (node (node (lf 9597689991) (lf 3449251) (lf 9597689991) (lf 9597689991)) (node (lf 1384489) (lf 1116988373152940076) (lf 1384489) (lf 1384489)) (node (lf 114912858300615) (lf 1004406082942500914) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846315731) (lf 7305757431078695960632) (lf 16846315731) (lf 16846315731))) (node (node (lf 3154255887) (lf 819734300642869264) (lf 3154255887) (lf 3154255887)) (node (lf 102266796662930) (lf 1135043453861691436) (lf 102266796662930) (lf 102266796662930)) (node (lf 1098999269653364932) (lf 93467615510536) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16846250171)) (node (node (lf 116558702747794) (lf 136347495268376) (lf 116558702747794) (lf 116558702747794)) (node (lf 33539064487979) (lf 12482773050) (lf 33539064487979) (lf 33539064487979)) (node (lf 1135030266232471708) (lf 7305757406889440149516) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3195139)) (node (node (lf 8117414157133615939724) (lf 102265050841116) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1728707) (lf 1004384089891045384) (lf 1728707) (lf 1728707)) (node (lf 16577781927) (lf 6936804527508742930474) (lf 16577781927) (lf 16577781927)) (lf 3473729))) (node (node (node (lf 79791760533807327459983364) (lf 107212853051420) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 90068884478223274941366282) (lf 954863182198259756) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027448521) (lf 105015709335608) (lf 14027448521) (lf 14027448521)) (node (lf 139104933028053) (lf 134152767569976) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 26939175837705) (lf 79169132593168) (lf 26939175837705) (lf 26939175837705)) (node (lf 93091568025198314593337364) (lf 119858445107246) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108007568553853078) (lf 7305793433487435923464) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 141304224653533)) (node (node (lf 10330320810210796666888) (lf 109955995140120) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 35738222026805) (lf 14227767360) (lf 35738222026805) (lf 35738222026805)) (node (lf 12987084341976450596896) (lf 9003074034455920082956) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3244301)) (node (node (lf 1826971) (lf 138548935098396) (lf 1826971) (lf 1826971)) (node (lf 98531217821732469624815622) (lf 14966390792) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943819) (lf 828760191729549360) (lf 16040943819) (lf 16040943819)) (lf 3440975)))) (node (node (node (node (lf 1597573) (lf 3408225) (lf 1597573) (lf 1597573)) (node (lf 15100813457) (lf 92363272126504) (lf 15100813457) (lf 15100813457)) (node (lf 57729796874309) (lf 1004400583371014164) (lf 57729796874309) (lf 57729796874309)) (node (lf 1958119) (lf 936856480001851440) (lf 1958119) (lf 1958119))) (node (node (lf 5033517067) (lf 548928) (lf 5033517067) (lf 5033517067)) (node (lf 91277957943850287122169870) (lf 138546787123244) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 133605361377491) (lf 108864469794886) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781943) (lf 13154189380) (lf 16577781943) (lf 16577781943))) (node (node (lf 3422724115) (lf 119856431841296) (lf 3422724115) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 136347495432244) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956382669815962) (lf 765688905688498188) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2105583)) (node (node (lf 1286173) (lf 756690503600504860) (lf 1286173) (lf 1286173)) (node (lf 139100906021021) (lf 116562057658446) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990887) (lf 107762072190996) (lf 1990887) (lf 1990887)) (lf 3490079))) (node (node (node (lf 13221568645) (lf 3178861) (lf 13221568645) (lf 13221568645)) (node (lf 88859811120682653817520134) (lf 136350717116456) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12175328519691862294538) (lf 122607492284464) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1990771) (lf 14764703792) (lf 1990771) (lf 1990771))) (node (node (lf 9887580933094851559428) (lf 702640709660016656) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 35737416605737) (lf 1117005965339246636) (lf 35737416605737) (lf 35737416605737)) (node (lf 64327135043605) (lf 129755190755432) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389615731) (lf 15838576744) (lf 8389615731) (lf 8389615731))) (node (node (lf 46731190542357) (lf 1116985074618007576) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737953443865) (lf 981901273039798324) (lf 35737953443865) (lf 35737953443865)) (node (lf 139103053766869) (lf 1062926485121531916) (lf 139103053766869) (lf 139103053766869)) (lf 8658067521)) (node (node (lf 103914654638229) (lf 819740897712701468) (lf 103914654638229) (lf 103914654638229)) (node (lf 96716463925156082222497824) (lf 138553095848026) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1876165) (lf 8707709970787567370278) (lf 1876165) (lf 1876165)) (lf 3424567))) (node (node (node (lf 11208351879) (lf 3219847) (lf 11208351879) (lf 11208351879)) (node (lf 57728185999399) (lf 4295393324) (lf 57728185999399) (lf 57728185999399)) (node (lf 113813078204559) (lf 12819251250) (lf 113813078204559) (lf 113813078204559)) (node (lf 2007157) (lf 7748515317645549535288) (lf 2007157) (lf 2007157))) (node (node (lf 9731956875) (lf 9664036880) (lf 9731956875) (lf 9731956875)) (node (lf 1089973376620322962) (lf 1135002771930906670) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 9003002017000365523092) (lf 882780298319101960) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 70926889558125)) (node (node (lf 1237015) (lf 927837185984806936) (lf 1237015) (lf 1237015)) (node (lf 103916399648939) (lf 981886979388473402) (lf 103916399648939) (lf 103916399648939)) (node (lf 778319) (lf 8117414146134136815628) (lf 778319) (lf 778319)) (lf 3285391)) (node (node (lf 270351) (lf 954848888547180572) (lf 270351) (lf 270351)) (node (lf 11953940559313576148996) (lf 122604673695752) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13282196222757368004680) (lf 7305757423382114566186) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3178821))) (node (node (node (lf 110510650499207) (lf 13086654508) (lf 110510650499207) (lf 110510650499207)) (node (lf 128655344124075) (lf 1135007169977434156) (lf 128655344124075) (lf 128655344124075)) (node (lf 14027399313) (lf 1004411581171810364) (lf 14027399313) (lf 14027399313)) (node (lf 1135043461982863588) (lf 8707746011679214305340) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 82208726765350394861289480) (lf 100065222246416) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 31339772698647) (lf 8265069182209072152622) (lf 31339772698647) (lf 31339772698647)) (node (lf 67626206978123) (lf 7674737322161552801800) (lf 67626206978123) (lf 67626206978123)) (lf 139104664527037)) (node (node (lf 10330428900450345582600) (lf 136347495432216) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 33539064504365) (lf 16643981376) (lf 33539064504365) (lf 33539064504365)) (node (lf 1153045214564941984) (lf 93468420816916) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3440913)) (node (node (lf 1564815) (lf 819747494782402600) (lf 1564815) (lf 1564815)) (node (lf 118210990497927) (lf 860280996711710732) (lf 118210990497927) (lf 118210990497927)) (node (lf 15772246187) (lf 846777889042399280) (lf 15772246187) (lf 15772246187)) (lf 3162451)))) (node (node (node (node (lf 1597579) (lf 3514795) (lf 1597579) (lf 1597579)) (node (lf 417827) (lf 9150404808059149271080) (lf 417827) (lf 417827)) (node (lf 12101424440460528091144) (lf 14966489108) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16040943791) (lf 1062957271447273520) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624254603) (lf 16912449603) (lf 13624254603) (lf 13624254603)) (node (lf 131403384971431) (lf 1008916274136809516) (lf 131403384971431) (lf 131403384971431)) (node (lf 8929206032956583854226) (lf 14966980688) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 66528306077753) (lf 1098986069003403332) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10134659219) (lf 9150539902853831098384) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136309) (lf 1135017065582231604) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332555816989) (lf 7305676342096147333132) (lf 53332555816989) (lf 53332555816989)) (lf 2056431)) (node (node (lf 51131384569869) (lf 85765396987932) (lf 51131384569869) (lf 51131384569869)) (node (lf 16912982172) (lf 136353267253326) (lf 16912982172) (lf 16912982172)) (node (lf 1876069) (lf 129752305074196) (lf 1876069) (lf 1876069)) (lf 3309863))) (node (node (node (lf 1220741) (lf 3285391) (lf 1220741) (lf 1220741)) (node (lf 100616656707719) (lf 837765192095219756) (lf 100616656707719) (lf 100616656707719)) (node (lf 1053955576127045770) (lf 107764957872176) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8255332403) (lf 1062970465587003440) (lf 8255332403) (lf 8255332403))) (node (node (lf 86321394720901) (lf 85771570872336) (lf 86321394720901) (lf 86321394720901)) (node (lf 11215841098488869093392) (lf 1117009263874179116) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 121510330785989) (lf 6272523563778688778248) (lf 121510330785989) (lf 121510330785989)) (lf 8255135803)) (node (node (lf 83417800140907063963435012) (lf 102258474057752) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 94298575369917379513745432) (lf 1116992771199598646) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 123709890928797) (lf 7231952416195958210572) (lf 123709890928797) (lf 123709890928797)) (lf 17249050873)) (node (node (lf 121508719763613) (lf 10469408796) (lf 121508719763613) (lf 121508719763613)) (node (lf 96718788228421268019740704) (lf 9150539936938691559502) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7047274567) (lf 846770192460939306) (lf 7047274567) (lf 7047274567)) (lf 3359035))) (node (node (node (lf 13356032135) (lf 3539325) (lf 13356032135) (lf 13356032135)) (node (lf 57728185999369) (lf 116553870114860) (lf 57728185999369) (lf 57728185999369)) (node (lf 8781650092566125265038) (lf 1099000916571226162) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 66528305913909) (lf 108863999754296) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 11745222795) (lf 1008885487811002384) (lf 11745222795) (lf 11745222795)) (node (lf 33538661834773) (lf 1116988373153087534) (lf 33538661834773) (lf 33538661834773)) (node (lf 12618104422856248672278) (lf 74773770403848) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 114852675792889672658419772)) (node (node (lf 5838921751) (lf 426008) (lf 5838921751) (lf 5838921751)) (node (lf 138001394393259) (lf 7822320309438543102010) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827023) (lf 107761535320076) (lf 1827023) (lf 1827023)) (lf 3449251)) (node (node (lf 1319067) (lf 7822320292945868685340) (lf 1319067) (lf 1319067)) (node (lf 954873085387358340) (lf 860290892048072712) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 13282196222757233557544) (lf 8707709972986590625834) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3293509))) (node (node (node (lf 110512261177481) (lf 109955995164716) (lf 110512261177481) (lf 110512261177481)) (node (lf 33538393350187) (lf 954865381221548076) (lf 33538393350187) (lf 33538393350187)) (node (lf 50033618231379) (lf 14966816828) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135043461982748884) (lf 120958896275516) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 114908697059469) (lf 1008885487811166224) (lf 114908697059469) (lf 114908697059469)) (node (lf 93696104730989123407757334) (lf 12214255668) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 67626072629275) (lf 936823496263729160) (lf 67626072629275) (lf 67626072629275)) (lf 9445872513900345131196)) (node (node (lf 6107144219) (lf 1008916274136809496) (lf 6107144219) (lf 6107144219)) (node (lf 68723570860077) (lf 1135023662652096576) (lf 68723570860077) (lf 68723570860077)) (node (lf 942181) (lf 936830091722620948) (lf 942181) (lf 942181)) (lf 3293461)) (node (node (lf 2214830105) (lf 11274649640) (lf 2214830105) (lf 2214830105)) (node (lf 8486466157489772093634) (lf 860290892316508172) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13429788191944845590572) (lf 12348489776) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3342675))))) (node (node (node (node (node (lf 155653) (lf 3490135) (lf 155653) (lf 155653)) (node (lf 4362346521) (lf 783718697629237288) (lf 4362346521) (lf 4362346521)) (node (lf 1646665) (lf 1004418175020449804) (lf 1646665) (lf 1646665)) (node (lf 16980484331) (lf 882808885621522480) (lf 16980484331) (lf 16980484331))) (node (node (lf 900812294115631238) (lf 119859854393388) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 59926403964941) (lf 524332) (lf 59926403964941) (lf 59926403964941)) (node (lf 102158438020455122562727954) (lf 14966882372) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130803) (lf 7674737355146901635140) (lf 16712130803) (lf 16712130803))) (node (node (lf 114909770817673) (lf 7822320286348798918672) (lf 114909770817673) (lf 114909770817673)) (node (lf 135802102669463) (lf 900822184887795764) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510733373595) (lf 6789068428839538032652) (lf 121510733373595) (lf 121510733373595)) (lf 1056887)) (node (node (lf 12550643867) (lf 14630469656) (lf 12550643867) (lf 12550643867)) (node (lf 35738221912093) (lf 119860189937736) (lf 35738221912093) (lf 35738221912093)) (node (lf 942115) (lf 97866467393556) (lf 942115) (lf 942115)) (lf 3244315))) (node (node (node (lf 4630585349) (lf 3309923) (lf 4630585349) (lf 4630585349)) (node (lf 1368103) (lf 1134999473396121640) (lf 1368103) (lf 1368103)) (node (lf 114362699792580) (lf 860290894329774122) (lf 114362699792580) (lf 114362699792580)) (node (lf 17248919761) (lf 1062958370958917680) (lf 17248919761) (lf 17248919761))) (node (node (lf 13624500363) (lf 819734300642705424) (lf 13624500363) (lf 13624500363)) (node (lf 1071961176664227982) (lf 14362001452) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51132995624981) (lf 14967079004) (lf 51132995624981) (lf 51132995624981)) (node (lf 141303956283577) (lf 13288407110) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14161207443) (lf 1008892084880637976) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136297) (lf 15033172020) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332555767837) (lf 846753699786522636) (lf 53332555767837) (lf 53332555767837)) (lf 2023615)) (node (node (lf 86322065875085) (lf 10469343260) (lf 86322065875085) (lf 86322065875085)) (node (lf 516143) (lf 136353669906516) (lf 516143) (lf 516143)) (node (lf 7315693637) (lf 846767993437683750) (lf 7315693637) (lf 7315693637)) (lf 3522863))) (node (node (node (lf 4764803079) (lf 3252619) (lf 4764803079) (lf 4764803079)) (node (lf 1035923583082487942) (lf 954858784151683116) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 100949364644900102929465358) (lf 778288) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662515) (lf 103366038880306) (lf 16443662515) (lf 16443662515))) (node (node (lf 85771370446980) (lf 92368640737296) (lf 85771370446980) (lf 85771370446980)) (node (lf 102816619585683) (lf 1135024762163740716) (lf 102816619585683) (lf 102816619585683)) (node (lf 134705007206597) (lf 91268592222216) (lf 134705007206597) (lf 134705007206597)) (lf 16846315739)) (node (node (lf 117108525670533) (lf 116553870049304) (lf 117108525670533) (lf 117108525670533)) (node (lf 136351858475176) (lf 138550679928886) (lf 136351858475176) (lf 136351858475176)) (node (lf 9298167940976811344028) (lf 8707691942095406694412) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 2105569)) (node (node (lf 6936696433977169445004) (lf 100066027552796) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1614019) (lf 860264503768612872) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 1062942977795948586) (lf 16040911047) (lf 16040911047)) (lf 3375425))) (node (node (node (lf 40133852274697) (lf 107212047745040) (lf 40133852274697) (lf 40133852274697)) (node (lf 101166412513416) (lf 900819985864507436) (lf 101166412513416) (lf 101166412513416)) (node (lf 53331750412305) (lf 12819300408) (lf 53331750412305) (lf 53331750412305)) (node (lf 136905641320661) (lf 120958627840056) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 7600842263877932630150) (lf 95667175669776) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64325255864341) (lf 113261375242286) (lf 64325255864341) (lf 64325255864341)) (node (lf 1108007568553951430) (lf 8707691939896383438856) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 139105067180221)) (node (node (lf 14429905047) (lf 12214255640) (lf 14429905047) (lf 14429905047)) (node (lf 9224227824150619963546) (lf 1117002666804314176) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12986944728738600452128) (lf 9396092940) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3293449)) (node (node (lf 1269911) (lf 119857237147676) (lf 1269911) (lf 1269911)) (node (lf 43435608825863) (lf 1004413776705437704) (lf 43435608825863) (lf 43435608825863)) (node (lf 16846266603) (lf 134151828045866) (lf 16846266603) (lf 16846266603)) (lf 3162443)))) (node (node (node (node (lf 1106053) (lf 3342685) (lf 1106053) (lf 1106053)) (node (lf 6510092321) (lf 7600842277067709333544) (lf 6510092321) (lf 6510092321)) (node (lf 57729796874311) (lf 1062954524816015372) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449960527) (lf 1062952873400696880) (lf 7449960527) (lf 7449960527))) (node (node (lf 5033271307) (lf 981891932828155950) (lf 5033271307) (lf 5033271307)) (node (lf 59927477723149) (lf 119852807749676) (lf 59927477723149) (lf 59927477723149)) (node (lf 133605361361107) (lf 1099000917779185732) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577880279) (lf 936856481612562500) (lf 16577880279) (lf 16577880279))) (node (node (lf 936836693155233928) (lf 113259361976336) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 9076653869361651925158) (lf 524340) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8191345281055680184474) (lf 6272640659568023879692) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 115457138689183988937637950)) (node (node (lf 12550627467) (lf 1008922871206674456) (lf 12550627467) (lf 12550627467)) (node (lf 68723570810925) (lf 8265096218100487585864) (lf 68723570810925) (lf 68723570810925)) (node (lf 1990885) (lf 9002839851673342902292) (lf 1990885) (lf 1990885)) (lf 3359007))) (node (node (node (lf 9463472261) (lf 3228009) (lf 9463472261) (lf 9463472261)) (node (lf 56628003266567) (lf 113260972589096) (lf 56628003266567) (lf 56628003266567)) (node (lf 1663051) (lf 14966669354) (lf 1663051) (lf 1663051)) (node (lf 140753462198480) (lf 14093533232) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 24740152582149) (lf 9663873040) (lf 24740152582149) (lf 24740152582149)) (node (lf 35737416622121) (lf 16912449580) (lf 35737416622121) (lf 35737416622121)) (node (lf 64327672045637) (lf 15839518828) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905708437688) (lf 134154512400466) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1220629) (lf 92363272028184) (lf 1220629) (lf 1220629)) (node (lf 66524816023605) (lf 963883575726948404) (lf 66524816023605) (lf 66524816023605)) (node (lf 123709890978005) (lf 9395634188) (lf 123709890978005) (lf 123709890978005)) (lf 2105473)) (node (node (lf 121506572230797) (lf 1116978477548273692) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738222010417) (lf 138552827412566) (lf 35738222010417) (lf 35738222010417)) (node (lf 1941733) (lf 11140464678) (lf 1941733) (lf 1941733)) (lf 3277107))) (node (node (node (lf 10134560903) (lf 3506553) (lf 10134560903) (lf 10134560903)) (node (lf 26940786663433) (lf 1135002771930857516) (lf 26940786663433) (lf 26940786663433)) (node (lf 131405666967755) (lf 882810542271004722) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846315699) (lf 103366441533496) (lf 16846315699) (lf 16846315699))) (node (node (lf 5301739535) (lf 837748699420786704) (lf 5301739535) (lf 5301739535)) (node (lf 133053390700723) (lf 95661807009838) (lf 133053390700723) (lf 133053390700723)) (node (lf 990909030104334484) (lf 8707628889501600137224) (lf 990909030104334484) (lf 990909030104334484)) (lf 16846119099)) (node (node (lf 116558232961156) (lf 138546786959384) (lf 116558232961156) (lf 116558232961156)) (node (lf 67623924949035) (lf 927843783054721082) (lf 67623924949035) (lf 67623924949035)) (node (lf 794719) (lf 7674692288364302270476) (lf 794719) (lf 794719)) (lf 3219847)) (node (node (lf 8117414155484147122316) (lf 9297996768450533867548) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1613893) (lf 860280996443275272) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 101166478721066) (lf 15503777959) (lf 15503777959)) (lf 3506497))) (node (node (node (lf 79791760605864921497911300) (lf 10469269532) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 90068884532266470469812234) (lf 963870381587218476) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15101206735) (lf 1099000916973879352) (lf 15101206735) (lf 15101206735)) (node (lf 136905641205973) (lf 1062950674377801784) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 44531361882121) (lf 900799095143563280) (lf 44531361882121) (lf 44531361882121)) (node (lf 11363716799950966136852) (lf 123156980039726) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 9076798001593970114710) (lf 7674728314962298044424) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 141304224653501)) (node (node (lf 10330428900450345598996) (lf 524312) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 35738222026797) (lf 14362001472) (lf 35738222026797) (lf 35738222026797)) (node (lf 123709890896033) (lf 747678905225494548) (lf 123709890896033) (lf 123709890896033)) (lf 3260685)) (node (node (lf 1237135) (lf 9298113862040845713436) (lf 1237135) (lf 1237135)) (node (lf 118211393167559) (lf 105012488110088) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040943787) (lf 846774590507466800) (lf 16040943787) (lf 16040943787)) (lf 3457359)))) (node (node (node (node (lf 1138823) (lf 3440993) (lf 1138823) (lf 1138823)) (node (lf 123156108116112) (lf 900812289283096616) (lf 123156108116112) (lf 123156108116112)) (node (lf 44535120437257) (lf 882810540257738772) (lf 44535120437257) (lf 44535120437257)) (node (lf 1958095) (lf 13153894448) (lf 1958095) (lf 1958095))) (node (node (lf 9597722763) (lf 119859854393408) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122137102) (lf 13422362668) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8929206034056162730178) (lf 13557555274) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577650871) (lf 129755526299716) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570207763) (lf 123154966773776) (lf 5570207763) (lf 5570207763)) (node (lf 1515577) (lf 138546787123252) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 6789167508031340363788) (lf 1810525) (lf 1810525)) (lf 2105567)) (node (node (lf 33537050976269) (lf 92369446043676) (lf 33537050976269) (lf 33537050976269)) (node (lf 12685099164) (lf 117661569302606) (lf 12685099164) (lf 12685099164)) (node (lf 1990891) (lf 8117504222524730900500) (lf 1990891) (lf 1990891)) (lf 3522847))) (node (node (node (lf 10000375941) (lf 3195245) (lf 10000375941) (lf 10000375941)) (node (lf 100617059377319) (lf 138549740404776) (lf 100617059377319) (lf 100617059377319)) (node (lf 120410416439435) (lf 105015708942384) (lf 120410416439435) (lf 120410416439435)) (node (lf 7852679251) (lf 852016) (lf 7852679251) (lf 7852679251))) (node (node (lf 9887652990688889487364) (lf 702640710196887568) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26941055115281) (lf 1135020364117164076) (lf 26941055115281) (lf 26941055115281)) (node (lf 12544200348022960848916) (lf 134153237332072) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 8389615723) (lf 16375513192) (lf 8389615723) (lf 8389615723))) (node (node (lf 46730922074117) (lf 95660598984728) (lf 46730922074117) (lf 46730922074117)) (node (lf 66524816023593) (lf 900819985864589366) (lf 66524816023593) (lf 66524816023593)) (node (lf 121510733455517) (lf 1098955282677366796) (lf 121510733455517) (lf 121510733455517)) (lf 8658034785)) (node (node (lf 121506840682645) (lf 837755296490618908) (lf 121506840682645) (lf 121506840682645)) (node (lf 96718788228421268288241712) (lf 136354475212896) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1892455) (lf 11140923430) (lf 1892455) (lf 1892455)) (lf 3506487))) (node (node (node (lf 13355835527) (lf 3375485) (lf 13355835527) (lf 13355835527)) (node (lf 57727112241161) (lf 109955995041836) (lf 57727112241161) (lf 57727112241161)) (node (lf 8781650092566125297862) (lf 14966734898) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727597867123) (lf 107764488110136) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9731956871) (lf 927820693310373904) (lf 9731956871) (lf 9731956871)) (node (lf 33538930286643) (lf 837765192497971246) (lf 33538930286643) (lf 33538930286643)) (node (lf 1098999269653250196) (lf 936823494652854280) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 68727329366109)) (node (node (lf 3691192343) (lf 100059182432280) (lf 3691192343) (lf 3691192343)) (node (lf 103916399648923) (lf 1008908577555349562) (lf 103916399648923) (lf 103916399648923)) (node (lf 1843423) (lf 846753702739410956) (lf 1843423) (lf 1843423)) (lf 3293443)) (node (node (lf 221207) (lf 1008892084880932892) (lf 221207) (lf 221207)) (node (lf 97926681115941660810297348) (lf 860285394489851912) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282128667113555558440) (lf 7674692304856976687146) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3195205))) (node (node (node (lf 110512261111943) (lf 107214597963820) (lf 110512261111943) (lf 110512261111943)) (node (lf 128654538793098) (lf 102258876825644) (lf 128654538793098) (lf 128654538793098)) (node (lf 15101206673) (lf 1004413780195098684) (lf 15101206673) (lf 15101206673)) (node (lf 1135043461982863572) (lf 108864268189756) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 82209907429036952849072140) (lf 9150404794865009737744) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 65424633258023) (lf 9150512897748741242926) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398212635) (lf 108860778528776) (lf 51133398212635) (lf 51133398212635)) (lf 139104664395965)) (node (node (lf 1269787) (lf 138546787123224) (lf 1269787) (lf 1269787)) (node (lf 33539064504349) (lf 16912449600) (lf 33539064504349) (lf 33539064504349)) (node (lf 1153045214564843680) (lf 828743699055116308) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3457297)) (node (node (lf 1826959) (lf 837761893560320040) (lf 1826959) (lf 1826959)) (node (lf 127008023109831) (lf 105012756086796) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941613) (lf 882806686598234160) (lf 1941613) (lf 1941613)) (lf 3227987)))) (node (node (node (node (lf 873778601320824964) (lf 3539297) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1376388) (lf 900812289283194920) (lf 1376388) (lf 1376388)) (node (lf 114912455614661) (lf 1099000914557960212) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911055) (lf 1098986069003108400) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476787339) (lf 702640708586242064) (lf 11476787339) (lf 11476787339)) (node (lf 131403384971407) (lf 1117002666804314156) (lf 131403384971407) (lf 131403384971407)) (node (lf 8929206034056095482002) (lf 14094426194) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 70926621024313) (lf 9003074065242245660740) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 10403094675) (lf 85764859985944) (lf 10403094675) (lf 10403094675)) (node (lf 35737953558569) (lf 13825065012) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725718605909) (lf 93467883945996) (lf 68725718605909) (lf 68725718605909)) (lf 2056415)) (node (node (lf 85835946946058649289785356) (lf 819740897712635932) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564735) (lf 138552290541646) (lf 1564735) (lf 1564735)) (node (lf 7315726437) (lf 134150351650836) (lf 7315726437) (lf 7315726437)) (lf 3326247))) (node (node (node (lf 13221666949) (lf 3482023) (lf 13221666949) (lf 13221666949)) (node (lf 127005875314855) (lf 95661806960684) (lf 127005875314855) (lf 127005875314855)) (node (lf 1053962173196812426) (lf 122608700391472) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7718199347) (lf 1098999263142838320) (lf 7718199347) (lf 7718199347))) (node (node (lf 702640716170477700) (lf 756683905188560912) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1466419) (lf 1135023662652096556) (lf 1466419) (lf 1466419)) (node (lf 134705007206611) (lf 630578717843881992) (lf 134705007206611) (lf 134705007206611)) (lf 16980599027)) (node (node (lf 83418980732527781374738436) (lf 4295327768) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 136901614297257) (lf 109963377180726) (lf 136901614297257) (lf 136901614297257)) (node (lf 139103322218653) (lf 7305739392490930634764) (lf 139103322218653) (lf 139103322218653)) (lf 2105597)) (node (node (lf 103914386137229) (lf 927827290380206108) (lf 103914386137229) (lf 103914386137229)) (node (lf 565315) (lf 9150593983432754987092) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 936842186350526506) (lf 7047274535) (lf 7047274535)) (lf 3391803))) (node (node (node (lf 7305658333200028598407) (lf 3359103) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12416524455) (lf 123151745187884) (lf 12416524455) (lf 12416524455)) (node (lf 8781650092016033906830) (lf 882810542673657912) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727329169461) (lf 111063023042616) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13892706443) (lf 1116971880478507024) (lf 13892706443) (lf 13892706443)) (node (lf 64325524299827) (lf 1135002771931004974) (lf 64325524299827) (lf 64325524299827)) (node (lf 12618104422856248573974) (lf 1062924286098276360) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 114852675792889672658288700)) (node (node (lf 12282159251) (lf 116553870114840) (lf 12282159251) (lf 12282159251)) (node (lf 102816351084699) (lf 117660227125306) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843297) (lf 8707745985290935238668) (lf 1843297) (lf 1843297)) (lf 3383707)) (node (node (lf 1319063) (lf 9298059818845317169180) (lf 1319063) (lf 1319063)) (node (lf 1026930679425286276) (lf 1004406080123928584) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315742795) (lf 9002857878166480322602) (lf 7315742795) (lf 7315742795)) (lf 3342661))) (node (node (node (lf 756683911430455428) (lf 109964249595948) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 26941055131661) (lf 981886979388424236) (lf 26941055131661) (lf 26941055131661)) (node (lf 63228026216531) (lf 105015977771068) (lf 63228026216531) (lf 63228026216531)) (node (lf 2023543) (lf 12617318460) (lf 2023543) (lf 2023543))) (node (node (lf 114908697059465) (lf 1116971880478670864) (lf 114908697059465) (lf 114908697059465)) (node (lf 101717107957927) (lf 963870381587218484) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357961242) (lf 9127657480) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 9445872513900345000124)) (node (node (lf 6107389979) (lf 1117002666804314136) (lf 6107389979) (lf 6107389979)) (node (lf 68723570860061) (lf 1135030259721961536) (lf 68723570860061) (lf 68723570860061)) (node (lf 876647) (lf 9932505108) (lf 876647) (lf 876647)) (lf 3326229)) (node (node (lf 2214830097) (lf 927833887449907240) (lf 2214830097) (lf 2214830097)) (node (lf 7896134315035445444742) (lf 1004406080392364044) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1639370194860933164) (lf 990893079265738800) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3424597))))) (node (node (node (node (node (lf 286725) (lf 3440987) (lf 286725) (lf 286725)) (node (lf 6509830169) (lf 783718698434543656) (lf 6509830169) (lf 6509830169)) (node (lf 44535120453701) (lf 12818939916) (lf 44535120453701) (lf 44535120453701)) (node (lf 16980484325) (lf 12616958000) (lf 16980484325) (lf 16980484325))) (node (node (lf 900812294115631236) (lf 123158389325868) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 33538393350157) (lf 113254932676652) (lf 33538393350157) (lf 33538393350157)) (node (lf 120410953392339) (lf 107764958167108) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712130791) (lf 108864805060676) (lf 16712130791) (lf 16712130791))) (node (node (lf 720655664502898824) (lf 8265042144118633463824) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 100617327796375) (lf 12482723892) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003407855819) (lf 6936642381429482881036) (lf 138003407855819) (lf 138003407855819)) (lf 1007735)) (node (node (lf 14698127515) (lf 15033171992) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311917) (lf 123158724870216) (lf 68723839311917) (lf 68723839311917)) (node (lf 106994141370981130044981282) (lf 7231952420594004721684) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391773))) (node (node (node (lf 1409392645) (lf 3342691) (lf 1409392645) (lf 1409392645)) (node (lf 30239724216359) (lf 109962437656616) (lf 30239724216359) (lf 30239724216359)) (node (lf 110514207752328) (lf 1004406082405629994) (lf 110514207752328) (lf 110514207752328)) (node (lf 140753462198480) (lf 13959299120) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 7453250302387237781643) (lf 837748699420622864) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941189365801) (lf 14630469676) (lf 26941189365801) (lf 26941189365801)) (node (lf 64327135158341) (lf 1564776) (lf 64327135158341) (lf 64327135158341)) (node (lf 140754200477940) (lf 129755660517446) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 12013756563) (lf 92361929850904) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136281) (lf 16643981364) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725987057693) (lf 882782497342357516) (lf 68725987057693) (lf 68725987057693)) (lf 1958111)) (node (node (lf 103914386186389) (lf 954848888547016732) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564859) (lf 138552693194836) (lf 1564859) (lf 1564859)) (node (lf 7852564549) (lf 882796790993518630) (lf 7852564549) (lf 7852564549)) (lf 3211569))) (node (node (node (lf 2617368583) (lf 3375481) (lf 2617368583) (lf 2617368583)) (node (lf 1035927981128999046) (lf 963865983540641836) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 100949364644900102929432590) (lf 1826864) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577880275) (lf 134152364916786) (lf 16577880275) (lf 16577880275))) (node (node (lf 85771571798148) (lf 783705503087034384) (lf 85771571798148) (lf 85771571798148)) (node (lf 133603213631667) (lf 1117015860944044076) (lf 133603213631667) (lf 133603213631667)) (node (lf 134705007206549) (lf 765686706665242632) (lf 134705007206549) (lf 134705007206549)) (lf 16846315707)) (node (node (lf 85771907383428) (lf 117653515894808) (lf 85771907383428) (lf 85771907383428)) (node (lf 16644513960) (lf 8265096208204882935862) (lf 16644513960) (lf 16644513960)) (node (lf 1135030266232520860) (lf 9002839847275296391180) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3162371)) (node (node (lf 8117288054694580748428) (lf 837755296893321244) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1630403) (lf 1004379691844468744) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 1098971775351783466) (lf 16040911015) (lf 16040911015)) (lf 3408193))) (node (node (node (lf 40134926016521) (lf 13086588952) (lf 40134926016521) (lf 40134926016521)) (node (lf 1400875) (lf 12214255660) (lf 1400875) (lf 1400875)) (node (lf 53331750363153) (lf 12348809272) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104664576213) (lf 12348883000) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1187857) (lf 9150368766067990708240) (lf 1187857) (lf 1187857)) (node (lf 64325524299797) (lf 116559910174766) (lf 64325524299797) (lf 64325524299797)) (node (lf 999917328870719638) (lf 103363220307976) (lf 999917328870719638) (lf 999917328870719638)) (lf 139105067049149)) (node (node (lf 963870385950048390) (lf 1116992771199516696) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9224227823600260169882) (lf 1135017065582231616) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12987084341976450695200) (lf 134149814779916) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3326217)) (node (node (lf 1269903) (lf 123155772080156) (lf 1269903) (lf 1269903)) (node (lf 47834057990151) (lf 1004418174752014344) (lf 47834057990151) (lf 47834057990151)) (node (lf 15906726091) (lf 1062942977796407338) (lf 15906726091) (lf 15906726091)) (lf 3244363)))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 1138821) (lf 1138821)) (node (lf 10805813393) (lf 8264925063722461151272) (lf 10805813393) (lf 10805813393)) (node (lf 44535120453641) (lf 1098983321835044876) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449731119) (lf 1098981670956531760) (lf 7449731119) (lf 7449731119))) (node (node (lf 2885804043) (lf 107214866481210) (lf 2885804043) (lf 2885804043)) (node (lf 1433647) (lf 123151745286188) (lf 1433647) (lf 1433647)) (node (lf 120410819158163) (lf 13289119814) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577880247) (lf 115461874925636) (lf 16577880247) (lf 16577880247))) (node (node (lf 936836693155217544) (lf 116557896908816) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 9076653869361651925142) (lf 116553870213172) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675162) (lf 6936723446222775697420) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2105595)) (node (node (lf 14698111115) (lf 1117009263874179096) (lf 14698111115) (lf 14698111115)) (node (lf 68723570810909) (lf 8265123239698251857992) (lf 68723570810909) (lf 68723570810909)) (node (lf 1876163) (lf 7674692292762348781588) (lf 1876163) (lf 1876163)) (lf 3408159))) (node (node (node (lf 10000343173) (lf 3309929) (lf 10000343173) (lf 10000343173)) (node (lf 56628540137479) (lf 116559507521576) (lf 56628540137479) (lf 56628540137479)) (node (lf 58829979639883) (lf 105014769811498) (lf 58829979639883) (lf 58829979639883)) (node (lf 17181819088) (lf 990907372917112880) (lf 17181819088) (lf 17181819088))) (node (node (lf 24740957921293) (lf 1008885487810838544) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941189333009) (lf 954876376337989676) (lf 26941189333009) (lf 26941189333009)) (node (lf 51132995510293) (lf 16376127604) (lf 51132995510293) (lf 51132995510293)) (node (lf 140754200477880) (lf 14764802140) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 46730922074131) (lf 900812289282998296) (lf 46730922074131) (lf 46730922074131)) (node (lf 31339638497305) (lf 981897974504865844) (lf 31339638497305) (lf 31339638497305)) (node (lf 139103322218715) (lf 990868890009862156) (lf 139103322218715) (lf 139103322218715)) (lf 8658067577)) (node (node (lf 121508719730843) (lf 1134992876326191132) (lf 121508719730843) (lf 121508719730843)) (node (lf 70922862567473) (lf 123159932829786) (lf 70922862567473) (lf 70922862567473)) (node (lf 16443547845) (lf 1098969576328527910) (lf 16443547845) (lf 16443547845)) (lf 3424565))) (node (node (node (lf 11208302727) (lf 3539321) (lf 11208302727) (lf 11208302727)) (node (lf 57727649128487) (lf 100059182432300) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912858300559) (lf 1004410480989077554) (lf 114912858300559) (lf 114912858300559)) (node (lf 16309182643) (lf 846777891995222072) (lf 16309182643) (lf 16309182643))) (node (node (lf 3154239499) (lf 79169132527632) (lf 3154239499) (lf 3154239499)) (node (lf 133053122240658) (lf 11677368366) (lf 133053122240658) (lf 133053122240658)) (node (lf 1098999269653364884) (lf 828737101985349640) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2072701)) (node (node (lf 954848892909928580) (lf 95661806960664) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 94905178124558541550665754) (lf 954865381221597242) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778331) (lf 7748479264659274694668) (lf 778331) (lf 778331)) (lf 3227907)) (node (node (lf 8117414157133615890572) (lf 900805692213428252) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 11953940565910847266882) (lf 1004396184519131144) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1108016365720617126) (lf 8707691958588081111082) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3522881))) (node (node (node (lf 79791760605869319544422404) (lf 10469531676) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 129205167055019) (lf 1008906378532012076) (lf 129205167055019) (lf 129205167055019)) (node (lf 14027448465) (lf 882810542942093372) (lf 14027448465) (lf 14027448465)) (node (lf 139104664461525) (lf 107764756545596) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 44533509398541) (lf 9664102416) (lf 44533509398541) (lf 44533509398541)) (node (lf 1499191) (lf 136351119769646) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 107761266884616) (lf 1794139) (lf 1794139)) (lf 141304224522429)) (node (node (lf 10330428896601853558792) (lf 116553870213144) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35738222026781) (lf 14630469696) (lf 35738222026781) (lf 35738222026781)) (node (lf 1153045214564942032) (lf 765693303735009300) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3326221)) (node (node (lf 1564823) (lf 783718697226567720) (lf 1564823) (lf 1564823)) (node (lf 113812943986823) (lf 1099000913752653832) (lf 113812943986823) (lf 113812943986823)) (node (lf 16846250187) (lf 882803388063301680) (lf 16846250187) (lf 16846250187)) (lf 3490127)))) (node (node (node (node (lf 1204359) (lf 3473761) (lf 1204359) (lf 1204359)) (node (lf 319523) (lf 11274715176) (lf 319523) (lf 319523)) (node (lf 57729259970569) (lf 1004410478975811604) (lf 57729259970569) (lf 57729259970569)) (node (lf 1958063) (lf 990899676335603760) (lf 1958063) (lf 1958063))) (node (node (lf 10403029131) (lf 13422362659) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943849737030778894) (lf 927851479636181036) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8043744303020015894674) (lf 14966931530) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2039929) (lf 134153572876356) (lf 2039929) (lf 2039929))) (node (node (lf 5570256915) (lf 136349106503696) (lf 5570256915) (lf 5570256915)) (node (lf 35737953558581) (lf 13422362676) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332555817045) (lf 6936741460621285212172) (lf 53332555817045) (lf 53332555817045)) (lf 2105535)) (node (node (lf 51129237020685) (lf 9297915703657241051164) (lf 51129237020685) (lf 51129237020685)) (node (lf 16912982202) (lf 119860592590926) (lf 16912982202) (lf 16912982202)) (node (lf 1990851) (lf 115458653700116) (lf 1990851) (lf 1990851)) (lf 3162407))) (node (node (node (lf 1155205) (lf 3244397) (lf 1155205) (lf 1155205)) (node (lf 96218610196615) (lf 95661001654316) (lf 96218610196615) (lf 96218610196615)) (node (lf 1053962173398212802) (lf 105015977410608) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7852679219) (lf 15838576688) (lf 7852679219) (lf 7852679219))) (node (node (lf 9887652997285959254020) (lf 702640711002193936) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 35737416605713) (lf 963886874261880876) (lf 35737416605713) (lf 35737416605713)) (node (lf 12544308438262509879316) (lf 1099008064269221996) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8389615707) (lf 134156257230956) (lf 8389615707) (lf 8389615707))) (node (node (lf 46732801155093) (lf 3490021400) (lf 46732801155093) (lf 46732801155093)) (node (lf 66524816023577) (lf 12214337590) (lf 66524816023577) (lf 66524816023577)) (node (lf 139103053766813) (lf 6936777489418304241676) (lf 139103053766813) (lf 139103053766813)) (lf 8658034753)) (node (node (lf 103914654638221) (lf 85766202359836) (lf 103914654638221) (lf 103914654638221)) (node (lf 96718788228421268288241696) (lf 138553498501216) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7449944167) (lf 134151559610406) (lf 7449944167) (lf 7449944167)) (lf 3522871))) (node (node (node (lf 11208417415) (lf 3391869) (lf 11208417415) (lf 11208417415)) (node (lf 57728186064937) (lf 426028) (lf 57728186064937) (lf 57728186064937)) (node (lf 8191291231262545068174) (lf 105015306682418) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727597867093) (lf 8707746009480191049784) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11745239183) (lf 954842291477250064) (lf 11745239183) (lf 11745239183)) (node (lf 31339638579221) (lf 900815587818078254) (lf 31339638579221) (lf 31339638579221)) (node (lf 1761367) (lf 9127198728) (lf 1761367) (lf 1761367)) (lf 68727329366077)) (node (node (lf 5838675991) (lf 4295393304) (lf 5838675991) (lf 5838675991)) (node (lf 138001394393267) (lf 1135009369000771642) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827035) (lf 8707709956493916209164) (lf 1827035) (lf 1827035)) (lf 3326211)) (node (node (lf 188431) (lf 1134992876326354972) (lf 188431) (lf 188431)) (node (lf 11953940565910645915652) (lf 1004400582565707784) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 108807751456828358694338600) (lf 103365502009386) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3227973))) (node (node (node (lf 92918464454789) (lf 13086752812) (lf 92918464454789) (lf 92918464454789)) (node (lf 128655344099466) (lf 900822184887795756) (lf 128655344099466) (lf 128655344099466)) (node (lf 1008921229322158224) (lf 1004418178241675324) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1117027414004498644) (lf 8117504244514963456060) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 82209907429036952849072136) (lf 900799095143661584) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 93694038668630720082395158) (lf 837769590141796404) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 67626072694859) (lf 891787499989942280) (lf 67626072694859) (lf 67626072694859)) (lf 139104127525053)) (node (node (lf 1946378251) (lf 13422362648) (lf 1946378251) (lf 1946378251)) (node (lf 68723570860085) (lf 1008922871206674496) (lf 68723570860085) (lf 68723570860085)) (node (lf 843877) (lf 846758097833033748) (lf 843877) (lf 843877)) (lf 3490065)) (node (node (lf 8191210140627507527822) (lf 92363272060968) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 118211393151111) (lf 1004400582834143244) (lf 118211393151111) (lf 118211393151111)) (node (lf 68726792478765) (lf 891813885987192880) (lf 68726792478765) (lf 68726792478765)) (lf 3277139)))) (node (node (node (node (lf 1089541) (lf 3162467) (lf 1089541) (lf 1089541)) (node (lf 1867944) (lf 11274813480) (lf 1867944) (lf 1867944)) (node (lf 110514274869385) (lf 12819152934) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911023) (lf 936857579513495600) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624270987) (lf 79167790186512) (lf 13624270987) (lf 13624270987)) (node (lf 855780147877691534) (lf 1135017065582231596) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1744981) (lf 14966997074) (lf 1744981) (lf 1744981)) (node (lf 13872528070710259515448) (lf 114362497499206) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12013707411) (lf 85766202163224) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558553) (lf 14227767348) (lf 35737953558553) (lf 35737953558553)) (node (lf 51133398294557) (lf 765688909446594572) (lf 51133398294557) (lf 51133398294557)) (lf 2056383)) (node (node (lf 85837127537679366701088780) (lf 837755296490553372) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 532543) (lf 117661971955796) (lf 532543) (lf 532543)) (node (lf 7852597349) (lf 6936741474914936373286) (lf 7852597349) (lf 7852597349)) (lf 3162411))) (node (node (node (lf 1613957) (lf 3195253) (lf 1613957) (lf 1613957)) (node (lf 127004935774343) (lf 900815587817930796) (lf 127004935774343) (lf 127004935774343)) (node (lf 8634058124478159274122) (lf 122609103093808) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577896691) (lf 129749620686896) (lf 16577896691) (lf 16577896691))) (node (node (lf 702640716170477700) (lf 6420223621556246741008) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 32439284441139) (lf 981902372551442476) (lf 32439284441139) (lf 32439284441139)) (node (lf 121510330785941) (lf 6789032397843495747592) (lf 121510330785941) (lf 121510330785941)) (lf 16980599019)) (node (node (lf 83418980840614172431630340) (lf 109955994976280) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12416630952) (lf 9150485880549023481910) (lf 12416630952) (lf 12416630952)) (node (lf 139103053717661) (lf 7674674273965792755724) (lf 139103053717661) (lf 139103053717661)) (lf 17249050849)) (node (node (lf 121506572181645) (lf 954848888547082268) (lf 121506572181645) (lf 121506572181645)) (node (lf 581699) (lf 8265123247394833252438) (lf 581699) (lf 581699)) (node (lf 7449927719) (lf 11408900138) (lf 7449927719) (lf 7449927719)) (lf 3506491))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (node (lf 11342766217) (lf 138546787024940) (lf 11342766217) (lf 11342766217)) (node (lf 1712209) (lf 1004410481391730744) (lf 1712209) (lf 1712209)) (node (lf 112434528969722038816768052) (lf 114361557975096) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 11745222791) (lf 1134986279256424464) (lf 11745222791) (lf 11745222791)) (node (lf 64324987412501) (lf 109962840309806) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804116164807) (lf 6936804508817045258248) (lf 135804116164807) (lf 135804116164807)) (lf 114852675792889672121417788)) (node (node (lf 14429642899) (lf 136347495333912) (lf 14429642899) (lf 14429642899)) (node (lf 7010609527555859234970) (lf 13422362688) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 70925010313297) (lf 108861046964236) (lf 70925010313297) (lf 70925010313297)) (lf 3178761)) (node (node (lf 1319055) (lf 113260167282716) (lf 1319055) (lf 1319055)) (node (lf 1026937276495052932) (lf 882810539452432392) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315742763) (lf 8707746001783609655338) (lf 7315742763) (lf 7315742763)) (lf 3162439))) (node (node (node (lf 900799099506311300) (lf 1597484) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 59926672416811) (lf 1008908577555300396) (lf 59926672416811) (lf 59926672416811)) (node (lf 50033618214931) (lf 1062972120223285308) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121147479) (lf 134153036005436) (lf 8121147479) (lf 8121147479))) (node (node (lf 88520417976457) (lf 1134986279256588304) (lf 88520417976457) (lf 88520417976457)) (node (lf 101717107957911) (lf 1116992771199516724) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733439179) (lf 134149546344456) (lf 121510733439179) (lf 121510733439179)) (lf 9445872513899808129212)) (node (node (lf 85232590957988797898440714) (lf 13825064984) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 35738221977645) (lf 113263120072776) (lf 35738221977645) (lf 35738221977645)) (node (lf 942183) (lf 990873288056373268) (lf 942183) (lf 942183)) (lf 3375385)) (node (node (lf 4362346525) (lf 1008898681950535720) (lf 4362346525) (lf 4362346525)) (node (lf 8486430125394151096454) (lf 882810539720867852) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1639378441399517228) (lf 101162049536048) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3359063))))) (node (node (node (node (node (lf 155655) (lf 3539291) (lf 155655) (lf 155655)) (node (lf 4362346513) (lf 7379481348182792060968) (lf 4362346513) (lf 4362346513)) (node (lf 57729259987013) (lf 14966423564) (lf 57729259987013) (lf 57729259987013)) (node (lf 138554371817700) (lf 990895278289027120) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1138699) (lf 138551552344108) (lf 1138699) (lf 1138699)) (node (lf 59927477755949) (lf 116553870213164) (lf 59927477755949) (lf 59927477755949)) (node (lf 133605092925651) (lf 1062957277017636932) (lf 133605092925651) (lf 133605092925651)) (node (lf 16712130775) (lf 891820485338775620) (lf 16712130775) (lf 16712130775))) (node (node (lf 936828446616682632) (lf 9150485859658302554128) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 135801968418983) (lf 1135009369000722484) (lf 135801968418983) (lf 135801968418983)) (node (lf 120410684874907) (lf 7674512144379207122956) (lf 120410684874907) (lf 120410684874907)) (lf 1007727)) (node (node (lf 12550627475) (lf 16643981336) (lf 12550627475) (lf 12550627475)) (node (lf 68723839311901) (lf 136352864600136) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892581) (lf 7748461254658811691028) (lf 1892581) (lf 1892581)) (lf 3490077))) (node (node (node (lf 4630618117) (lf 3178857) (lf 4630618117) (lf 4630618117)) (node (lf 30239724199943) (lf 7600959370658021179432) (lf 30239724199943) (lf 30239724199943)) (node (lf 114362699792520) (lf 882810541734133802) (lf 114362699792520) (lf 114362699792520)) (node (lf 17181819116) (lf 114356189265968) (lf 17181819116) (lf 17181819116))) (node (node (lf 1155085) (lf 79169132363792) (lf 1155085) (lf 1155085)) (node (lf 35737416622125) (lf 15033172012) (lf 35737416622125) (lf 35737416622125)) (node (lf 46734814781461) (lf 1826920) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153058410315284664) (lf 13959495760) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14161240211) (lf 783718697226534936) (lf 14161240211) (lf 14161240211)) (node (lf 35737953542185) (lf 16912449588) (lf 35737953542185) (lf 35737953542185)) (node (lf 68725718556701) (lf 891789696731316236) (lf 68725718556701) (lf 68725718556701)) (lf 1958079)) (node (node (lf 121506572230805) (lf 963856087935975452) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564855) (lf 119861129461846) (lf 1564855) (lf 1564855)) (node (lf 16443613413) (lf 891803990382477350) (lf 16443613413) (lf 16443613413)) (lf 3244337))) (node (node (node (lf 4765048839) (lf 3424633) (lf 4765048839) (lf 4765048839)) (node (lf 1035927981531652230) (lf 1008901980485435436) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 100949364644899552838074382) (lf 134155384815664) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16577880243) (lf 7231970454783723536440) (lf 16577880243) (lf 16577880243))) (node (node (lf 1171471) (lf 79168327221264) (lf 1171471) (lf 1171471)) (node (lf 133602945163411) (lf 1135030259721961516) (lf 133602945163411) (lf 133602945163411)) (node (lf 134704470204565) (lf 6936741458422261956616) (lf 134704470204565) (lf 134704470204565)) (lf 16846250203)) (node (node (lf 954848892909928580) (lf 123151745122328) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1531963) (lf 900822184887844922) (lf 1531963) (lf 1531963)) (node (lf 1135028616763703452) (lf 7231970430594467725324) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3187075)) (node (node (lf 8117414157133615939732) (lf 7379535384781250838556) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1663171) (lf 860268901815189512) (lf 1663171) (lf 1663171)) (node (lf 16577781959) (lf 6936777505910978658346) (lf 16577781959) (lf 16577781959)) (lf 3440961))) (node (node (node (lf 40134926082057) (lf 756690501989851164) (lf 40134926082057) (lf 40134926082057)) (node (lf 32438747504683) (lf 927841584031383596) (lf 32438747504683) (lf 32438747504683)) (node (lf 123709085573321) (lf 14966784056) (lf 123709085573321) (lf 123709085573321)) (node (lf 139104933028069) (lf 129754720993336) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 44531361898505) (lf 819734300642934800) (lf 44531361898505) (lf 44531361898505)) (node (lf 11363716799950966136882) (lf 117659421818926) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1108007568553951382) (lf 8707709954294892953608) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 141304224719085)) (node (node (lf 31337759285257) (lf 12482723864) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548349) (lf 13825065024) (lf 1548349) (lf 1548349)) (node (lf 106390194929471084095471648) (lf 1062926485121990668) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3178765)) (node (node (lf 1564827) (lf 136349911810076) (lf 1564827) (lf 1564827)) (node (lf 98531217785703672605851654) (lf 12818907144) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906726059) (lf 9003074050948594499626) (lf 15906726059) (lf 15906726059)) (lf 3359055)))) (node (node (node (node (lf 1204357) (lf 3375457) (lf 1204357) (lf 1204357)) (node (lf 15100813469) (lf 9297942731852075089960) (lf 15100813469) (lf 15100813469)) (node (lf 57729259986953) (lf 1099000914021089292) (lf 57729259986953) (lf 57729259986953)) (node (lf 1958123) (lf 891820483057057840) (lf 1958123) (lf 1958123))) (node (node (lf 5033385995) (lf 524323) (lf 5033385995) (lf 5033385995)) (node (lf 26941189349415) (lf 136347495432236) (lf 26941189349415) (lf 26941189349415)) (node (lf 133604958691475) (lf 14966898758) (lf 133604958691475) (lf 133604958691475)) (node (lf 16577781975) (lf 120959433146436) (lf 16577781975) (lf 16577781975))) (node (node (lf 1204243) (lf 117657408552976) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651826838) (lf 123151745286196) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029609626) (lf 8707610877302113878028) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2105591)) (node (node (lf 14698373275) (lf 756690502258327580) (lf 14698373275) (lf 14698373275)) (node (lf 68723570745373) (lf 9298167929425630068808) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925351) (lf 103364025614356) (lf 1925351) (lf 1925351)) (lf 3440927))) (node (node (node (lf 1122437) (lf 3342697) (lf 1122437) (lf 1122437)) (node (lf 88859811084653856798556166) (lf 123156577386536) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12175328513094792527882) (lf 1099000916034355242) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 17181802704) (lf 1098993765584617520) (lf 17181802704) (lf 17181802704))) (node (node (lf 80999653353768227677749252) (lf 1116971880478343184) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 35737416622097) (lf 1008919572671741996) (lf 35737416622097) (lf 35737416622097)) (node (lf 64327672045589) (lf 16376389748) (lf 64327672045589) (lf 64327672045589)) (node (lf 140754200461496) (lf 134155183489116) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 29139004497941) (lf 11274616856) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524279119897) (lf 963886874261880884) (lf 66524279119897) (lf 66524279119897)) (node (lf 123709890977949) (lf 76972793659404) (lf 123709890977949) (lf 123709890977949)) (lf 8658067553)) (node (node (lf 88521223348365) (lf 95667980976156) (lf 88521223348365) (lf 88521223348365)) (node (lf 35737953509409) (lf 136354072559706) (lf 35737953509409) (lf 35737953509409)) (node (lf 2007269) (lf 101166210285606) (lf 2007269) (lf 2007269)) (lf 3359031))) (node (node (node (lf 13355786375) (lf 3187075) (lf 13355786375) (lf 13355786375)) (node (lf 31338833174537) (lf 102258474123308) (lf 31338833174537) (lf 31338833174537)) (node (lf 131405666967751) (lf 1004418177570586674) (lf 131405666967751) (lf 131405666967751)) (node (lf 9224480056519836713138) (lf 8707709980683172020280) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5301985295) (lf 900799095143497744) (lf 5301985295) (lf 5301985295)) (node (lf 133053390676114) (lf 954858784151732270) (lf 133053390676114) (lf 133053390676114)) (node (lf 1098995421161226388) (lf 846751500763267080) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 68727732084845)) (node (node (lf 116558702747780) (lf 11677319192) (lf 116558702747780) (lf 116558702747780)) (node (lf 94905178124558541550600218) (lf 963872580610555962) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778327) (lf 103363488743436) (lf 778327) (lf 778327)) (lf 3252619)) (node (node (lf 270359) (lf 10469507100) (lf 270359) (lf 270359)) (node (lf 11953868501719538221060) (lf 105012487651336) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 66527500509225) (lf 7231970447087142141994) (lf 66527500509225) (lf 66527500509225)) (lf 3547567))) (node (node (node (lf 92918464454791) (lf 107214061027372) (lf 92918464454791) (lf 92918464454791)) (node (lf 102266259726474) (lf 1116992771199516716) (lf 102266259726474) (lf 102266259726474)) (node (lf 15101206729) (lf 1004410481660166204) (lf 15101206729) (lf 15101206729)) (node (lf 9298276040563618513108) (lf 882808888037507132) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 44533509398537) (lf 7379517363785671557136) (lf 44533509398537) (lf 44533509398537)) (node (lf 31339772796967) (lf 138550143057966) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398278219) (lf 882780300735184904) (lf 51133398278219) (lf 51133398278219)) (lf 139104664527069)) (node (node (lf 10330428900450345598984) (lf 123151745286168) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 68723839311931) (lf 15033172032) (lf 68723839311931) (lf 68723839311931)) (node (lf 1013431976714698912) (lf 6936741465019331723284) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3375377)) (node (node (lf 1826967) (lf 92362466754600) (lf 1826967) (lf 1826967)) (node (lf 127008023060679) (lf 860268902083624972) (lf 127008023060679) (lf 127008023060679)) (node (lf 16846250155) (lf 11945787440) (lf 16846250155) (lf 16846250155)) (lf 3539279)))) (node (node (node (node (lf 1204363) (lf 3490145) (lf 1204363) (lf 1204363)) (node (lf 352291) (lf 819747495453573160) (lf 352291) (lf 352291)) (node (lf 57729796874249) (lf 12819005460) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943823) (lf 107759119401008) (lf 16040943823) (lf 16040943823))) (node (node (lf 11476770955) (lf 13422362691) (lf 11476770955) (lf 11476770955)) (node (lf 96218744414351) (lf 954873077803057196) (lf 96218744414351) (lf 96218744414351)) (node (lf 8929188018558074372242) (lf 1099000918181838922) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 70926621122665) (lf 1062957271447568452) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5570453523) (lf 138548129792016) (lf 5570453523) (lf 5570453523)) (node (lf 31339772813337) (lf 954873077803057204) (lf 31339772813337) (lf 31339772813337)) (node (lf 68725987057755) (lf 7231889365801174908940) (lf 68725987057755) (lf 68725987057755)) (lf 2056439)) (node (node (lf 51131384569877) (lf 783712100156801052) (lf 51131384569877) (lf 51131384569877)) (node (lf 138551150198940) (lf 123159127523406) (lf 138551150198940) (lf 138551150198940)) (node (lf 1089999768121016514) (lf 120956211920916) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3211559))) (node (node (node (lf 13221601413) (lf 3342701) (lf 13221601413) (lf 13221601413)) (node (lf 127005338443943) (lf 819750793317302316) (lf 127005338443943) (lf 127005338443943)) (node (lf 981897982089117834) (lf 122608163455024) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7986896947) (lf 16375513136) (lf 7986896947) (lf 7986896947))) (node (node (lf 86321394720907) (lf 7379400270195359711248) (lf 86321394720907) (lf 86321394720907)) (node (lf 35737416572945) (lf 1008922871206674476) (lf 35737416572945) (lf 35737416572945)) (node (lf 12544308438262509764628) (lf 1099008066416705644) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8389615675) (lf 1099008059235991656) (lf 8389615675) (lf 8389615675))) (node (node (lf 46732801187861) (lf 100059182366744) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524279021593) (lf 1008906378532094006) (lf 66524279021593) (lf 66524279021593)) (node (lf 139103322218709) (lf 6936804511016068513804) (lf 139103322218709) (lf 139103322218709)) (lf 8657838145)) (node (node (lf 121506840682637) (lf 900805692213329948) (lf 121506840682637) (lf 121506840682637)) (node (lf 96718788228421268288176160) (lf 138555109113976) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7986815079) (lf 828755793683021866) (lf 7986815079) (lf 7986815079)) (lf 3277113))) (node (node (node (lf 13355901063) (lf 3416479) (lf 13355901063) (lf 13355901063)) (node (lf 57727649128457) (lf 113254932578348) (lf 57727649128457) (lf 57727649128457)) (node (lf 8781650092566125297806) (lf 1062972119552196658) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727597867061) (lf 9002893914660080746552) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13892722831) (lf 963849490866208784) (lf 13892722831) (lf 13892722831)) (node (lf 64325255864371) (lf 11677466670) (lf 64325255864371) (lf 64325255864371)) (node (lf 12617996332616565440534) (lf 990866690986606600) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 68726792364093)) (node (node (lf 5838659603) (lf 109955995041816) (lf 5838659603) (lf 5838659603)) (node (lf 103916399583387) (lf 109963645616186) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827031) (lf 9002857861673805905932) (lf 1827031) (lf 1827031)) (lf 3350935)) (node (node (lf 86441664369572614215221262) (lf 109961632350236) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1026937276696404162) (lf 860288693024784392) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 13282196222757367775272) (lf 846770195413827626) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3260741))) (node (node (node (lf 110512261111941) (lf 109955994976291) (lf 110512261111941) (lf 110512261111941)) (node (lf 1053944579064422538) (lf 12482723884) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1728595) (lf 12819333180) (lf 1728595) (lf 1728595)) (node (lf 1135041812513980628) (lf 8707800054874742849596) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 79724190736521) (lf 9664200720) (lf 79724190736521) (lf 79724190736521)) (node (lf 93696104730989123407855638) (lf 100059853537332) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 67626072694811) (lf 114358336749576) (lf 67626072694811) (lf 67626072694811)) (lf 9445872513900345131228)) (node (node (lf 3959660571) (lf 954873077803057176) (lf 3959660571) (lf 3959660571)) (node (lf 33539064438813) (lf 1117009263874179136) (lf 33539064438813) (lf 33539064438813)) (node (lf 876645) (lf 882786895388868628) (lf 876645) (lf 876645)) (lf 3277077)) (node (node (lf 1318945) (lf 900812289283031080) (lf 1318945) (lf 1318945)) (node (lf 127007486173319) (lf 860288693293219852) (lf 127007486173319) (lf 127007486173319)) (node (lf 1639378441399517284) (lf 936849882931986480) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3293523)))) (node (node (node (node (lf 872488965) (lf 3195235) (lf 872488965) (lf 872488965)) (node (lf 15302197380) (lf 1008898681950699560) (lf 15302197380) (lf 15302197380)) (node (lf 114912455614601) (lf 14966636582) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040714415) (lf 13288128560) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476885643) (lf 783705503086870544) (lf 11476885643) (lf 11476885643)) (node (lf 1071961176664260774) (lf 13825065004) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 51132995625029) (lf 1099000918718709842) (lf 51132995625029) (lf 51132995625029)) (node (lf 13872528070710259417144) (lf 936857581124190278) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14161191059) (lf 900805692213133336) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023607) (lf 14362001460) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718605853) (lf 8707628891700623392780) (lf 68725718605853) (lf 68725718605853)) (lf 2023663)) (node (node (lf 85837127663781805736280084) (lf 85766202294300) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516155) (lf 119860995244116) (lf 516155) (lf 516155)) (node (lf 7047258181) (lf 8707628905994274553894) (lf 7047258181) (lf 7047258181)) (lf 3359023))) (node (node (node (lf 1105927) (lf 3277173) (lf 1105927) (lf 1105927)) (node (lf 819750800968704134) (lf 11677319212) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1695823) (lf 122609640030256) (lf 1695823) (lf 1695823)) (node (lf 16846332147) (lf 1099008059235991600) (lf 16846332147) (lf 16846332147))) (node (node (lf 79174300680324) (lf 756683906530738192) (lf 79174300680324) (lf 79174300680324)) (node (lf 92487031301390908245950482) (lf 1008923970718318636) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134704470319301) (lf 6936606350433440595976) (lf 134704470319301) (lf 134704470319301)) (lf 16980599003)) (node (node (lf 83418980840616371454885892) (lf 360472) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16644513974) (lf 123157516910646) (lf 16644513974) (lf 16644513974)) (node (lf 1135030266232520916) (lf 101164465455116) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 2105593)) (node (node (lf 121508719730837) (lf 1008892084880834588) (lf 121508719730837) (lf 121508719730837)) (node (lf 614467) (lf 1826879) (lf 614467) (lf 614467)) (node (lf 7986798631) (lf 990885382684278826) (lf 7986798631) (lf 7986798631)) (lf 3522875))) (node (node (node (lf 13745036271623) (lf 3506559) (lf 13745036271623) (lf 13745036271623)) (node (lf 101716168335497) (lf 837769590141796396) (lf 101716168335497) (lf 101716168335497)) (node (lf 53331750412361) (lf 891817741928415288) (lf 53331750412361) (lf 53331750412361)) (node (lf 112434676543674628493180980) (lf 115461069619256) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 13892706439) (lf 783705504295010320) (lf 13892706439) (lf 13892706439)) (node (lf 33538930286613) (lf 7822320302841473335342) (lf 33538930286613) (lf 33538930286613)) (node (lf 118211661586583) (lf 7674674271766769500168) (lf 118211661586583) (lf 118211661586583)) (lf 139105067245805)) (node (node (lf 12282159239) (lf 100059853537304) (lf 12282159239) (lf 12282159239)) (node (lf 9224227824150620029098) (lf 954873077803057216) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332555735073) (lf 8117504218126684389388) (lf 53332555735073) (lf 53332555735073)) (lf 3211529)) (node (node (lf 1564833) (lf 116558702215196) (lf 1564833) (lf 1564833)) (node (lf 1630279) (lf 1004410478170505224) (lf 1630279) (lf 1630279)) (node (lf 7181262891) (lf 8707800044979138199594) (lf 7181262891) (lf 7181262891)) (lf 3293511))) (node (node (node (lf 7379454313395251101828) (lf 113262784528428) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 33538124898317) (lf 1135009369000722476) (lf 33538124898317) (lf 33538124898317)) (node (lf 102158438020456222141603906) (lf 891820491177246788) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121147447) (lf 1062952873401057340) (lf 8121147447) (lf 8121147447))) (node (node (lf 114908697043081) (lf 109960827043856) (lf 114908697043081) (lf 114908697043081)) (node (lf 135802102669491) (lf 1135007169977434164) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003542139091) (lf 6272559594774731063308) (lf 138003542139091) (lf 138003542139091)) (lf 9335178535360133824700)) (node (node (lf 10537361555) (lf 14227767320) (lf 10537361555) (lf 10537361555)) (node (lf 35738221977629) (lf 116561655005256) (lf 35738221977629) (lf 35738221977629)) (node (lf 942187) (lf 1062930883168043028) (lf 942187) (lf 942187)) (lf 3424537)) (node (node (lf 6509830173) (lf 1116985074618040360) (lf 6509830173) (lf 6509830173)) (node (lf 8486466154191170060422) (lf 1004410478438940684) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13429788191944845590572) (lf 1062950674377408560) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3424599))))))
set_option maxRecDepth 524288 in
private def p26159 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xeec0438017002600342c6858b0b0e1f8c3f88431085e13b421f84010572126424e83cd0ea21f4a15cc4d50b62394c1dd858b18ce397c77b84a50902045c78e41a38776021c00b85990b1a162c41888350e8e1d3c3f187d508620f34276849d094a3c1207ec831109e207207bc0fd0b1a00bc00d85ab1cce16c472985af1cd216642c480f71a7e009c0d180e50f2a1f4c3a5821b0f4a092412e8daf1bf20a2415c828d051e09cc6e5479587763bec1ea8d89094a047c72f47778bba0a0c2fd41a38b62394c013810f077600bc2d78e690b32068c6c4811d023e390472f8635094a0f543e887d30e8e1d2c3f88829090213541f3858d0b0e100c203857787fe39620d1c5b11ca60eec01785af1cd2166477d87d30e9620a408d87950345046e017821a81ef03dc725811b106616ac73385af1cd21b543bb85769067392c2d58e67050e37e23bbc02f0b3220cc3a8c74b10520f9e0d1821a823703f401785b11ca6100c2088eff1cb903de07e858d005e006c08785b11ca60eec2d78e690b32318c6338f250236362401484b107ce06440bf8efb0fa61f5c3a5875110521ddc09f82dd04363904124825d024236bc0fa85bb01ee174c3cac40300f90f9e01780c28347092412e85d30b7636ba08dcf250376046407b80ba81fb1634005801501fa16ac733811b1c9616c47298027005234fc6c481bb017619e410d411b809a36bc08d824d1bf1046e2cc85af1cd200fc0268daf009e39642dc801501fa046c6e585b11ca6101c0d18747104e174a0d1c2810bba000410a858b0f2a1e743d4823104d6000c176834705a2390208dc0fd009a36bc0278e590096012400585af1cd216246318c670b6216ac7298e67080e009c0148d3f1b1209cc146811b0176068c0d781f481fb01346d7804f1cb2012c024800b0b5e39a42c48c6318ce16c472984070b56399c78f8dcb07ce34fc1398275051a3cbc72580fd03ea060c042811b81ca37e4126811a81fb002c07e80be9e5f012c024800b1e4a3cb61ab81f487cf3c7c6e5804d1b5e16c472985ab1cce013c72c84070b720ef401f80150b320f443e887470fba0f9c21f8f2d051237e2796c5ab1cce08542d78e690b1a162479585db0872396a795c59907a21f443a3881d0b56399c2c28f2b0c6a1b547208f111c953c7e2d88e530b56399c2ee804f1cb2101c1de85af1cd2166478f8e4b05021b54795c3d10bfe3ca63ea8f27908620d278fc04d1b5e16c472985ab1cce17740278e59080e08541de85991e463c9c69f808907a21f443a3879d1e3e09a2793c04d1b5e012c0248015001616346318c671e4a07d40d480bb0cf201c46fc824d13ed3c960da80fd01753c8e13e8df89e4316c47294f1f851e37e278ec2cd1c813c6e2dc85d29e133c243ce4f0188063c0278cc43f089239642dc804307cd3c5e73184fd1cbd3c4e15d82190b3216342c38c630c6a16142dc85bb1cb236bc02c84011e26091478ac69302c60c32789c25d19c237e4074828901653c462c58351059d3c361418f0a9e033c047868e5a9e0339947808f110fa21d1c3f183bb0b0e021c00c8013080e39641fe843f085e176c785c5ab1ccd3c0601380231a7e33847808f0a9e233c442d78e689e230eec2cc83d5093a3bec25584a51b12398c72f8f110032162c00b8499031a125c2c38013001a318c63383fd09be036c0fa81b302993c367868f119cb2101c7324f0f9cbe13f424c4f0d8b0e006400983fd08923c2e72e84111cc93c2642787d09e0f0064009843f08820ff472c4f058932397a781c013001a01f2780c013001a3bfe07f807c9dfb0eec77d8d89002e00341e683d10956009c7318d3f037a051a77dc5a5005212c41ea4ef98952044c09f4ef78d26058c2734ef583fe075c2b2878b10ba203a779c4ed09fa397c1e086330226120a778c8390eed3bbe01b83da90971e0440c884a9057184c31546018c2a0a8a0a7c6bf0a1905260a7800f0291021604b80ba8107021400580828bfb154c2b945f9878e17e22bbc6010aee17f2317c119028918a631487110c5d1e9e2ed85fe8bf317c405184388237166c14386d505721e943d3874b0e9e20cc41585f90af6174a08cc11b023207d2773cee70f29115e30f845685430ea415047018ab2187c22d46ff8dfe1c343804eed9da607d2775c55908ad1e6e2d78e988eaf1d5c3cd47df901a1f7a76dcedb0f393b7e42787e2800b1d1c3ee4003800a000c16d8ede9dd31f74773c84f104d3b661e18ed89dcb213c3ce47f58ea21fd2771c5b907cd3b863a588289dbf0d2431a82c08f571d443d54edd8b62088276dc84f10611e5e42887969db316b426383dc853b0ea414e4ed7909e1e5276ac8150ee720ec3b94ed382ba058400d4ed182be056c00d4ecf8d7e06142864ecd81920abc07a4dd980b20912429c7b910ba214a5a8c39d076d2d3608e82cc8cf301bc03a801a8ce719e42c5867295172a2c5a6832f0632257a5a6ca8b16720c5c4b84a8b86560c54194896494fb0a2413d8dd894f72a2c1be836914f629f428a8a7895172d345a88371151614545464b5196a614545a84b4d950e0dc45a64ecb823a190c1664ec983b6078c0e44cf3880e10546794ec785f60cfa762c591058a091a761c7150e1a060c1b04ec180a201540fa4ebf806e0f7275ec03302993aee14582870502344275cc20b0769) (q (ReplayFast.packedGroup 6 0x1aac78e4d959b2a12a42528d909b2b36542588e8c9e471afc29a86fa9e430ea406a86009e1700bc7858f1f8b0e087a78ec1fd06da05dc0cf4f198e66148c49481ff1036067c3c4c7cf0f112ce61058b388ad3152c2b44a178c22183c2cb495f9026211e42488469253152c0ff85230ac90c8e191895f12560c7c494495f866a0c9450b4323866e0c8c199895e8f5316c43d44f178e1e1c5c37b4971877600a409e87dd07a524c64b889309e27155c34783ef09d13c4660d8c9f094e322a717ce1b1b02129c7174f0f884a10a422484009673152c39b85650afa2d42510c3c70be2165a1b0c3a506c12866017804d00f525c64b88331063a28624b8ca2106422ce24b2c03d07b924c64b28931063625c2786c11f09313c2e02682449e1315542ab84929e0f17242e28728857f086415f4f058d820d8223fc73b08fd125e1e484968ec716e402185d500da1d5e4168637901a1d8a2dfc0c905250bce2df863705e61614118875710490d8e1d283629e030e9436083629dff060c0e44efd8be2028c13a4ef38e5a195c36d42a387520a8a6aac5af044134567798d1f1a2a09f46aa4d1f9d7609e468f4ef39a22348c1408d3094fb0a1453e4e5d8b3e175272dc29f0c3b187430c8596879f0eec1e7426b842e0224135457388de1d0c2b94e418852109422784009bb323fc4eb80ad152536be6d78e91081e3a1241ac283106936be20a84091d452c4620a859f07a503b60768ccd01d63482076c0ed01de32f257eca8b12a6257457b833515f9257618e83251621254e545895d12a60c7c4aa4c6580720512630c3a50c7e190c1b24899804e21462d183d4906b168c2ee83bb042e0224013826b1e120f523ecc80d0fb120ce2d786708ef320343bc4829806a086a40bc03504411f8e1dd81951df60f9c3eec7db0ef71f043bd47a9807a087a3d2c5cb1bb10ede397839d04160e141db479f8e620ed23cec3bb0b460f423cac0c50e721ca23c2c3c50ab2155c2004777812209a2086c84f0f51041e08681dd020d1da601c821e8ebf04a424d42f787420bda3adc0f70fa5141e1ce85068eb3008c1e84751878a014c0708400858f006c76882c706191d3e01a821e8e97026421b47478aae3b4c00d817f03e91b4e3e186cf90ba1e7a357c54b0ace0674355c8110d2f215c3c240c58d7a1aec2cb40c18182003406245b7813210e222bc55901c2115a2dac09908751606361848b0a1915fe2a5820b0a0e159c2bec7cb0aef206440b450784160ee2282c3a50d9211fe307872888a3154c29c8570887f19a437d43e98c9a04a416641cd8c7a165c34286748397072c0ec81cc81fb161407e85fe87cf0b742588111027d0d1e2e0804707d103de428875e800f001c732406980660512003c0f719c201a400342b98d821ca2059c6af0e1e1aaa003c5ab1cce319463085af1cd203dc67085b11ca6105405980071cb6176c1df859907a21f4c3a588290faa1d3c41a82b91cba16642e985d90bee16dc2da86970da6195c367870b10b61d6c4078561162a11bc59142b98b62166422e84290bb217dc32b8b148167008c7904007816616bc734858d0b12001c1dd83c11ca6397c2d48e67087613f42828e630da622640abc73b0ded001e0038f2081cf039405f4007816616342c48007087501a612b8df8807f1ff442e877c800f001c2d78e69068e02cc07b8ce1082a0ae43e887470fba0f2c2c685890b0e10e478c842916fe132426984770a0e12140958b8100d200fc021857680d30f2c07b85af1cd202cc670841505721f443a387dd1e3210a421f87d30e961d7c2c685871dc6396403483ff02aa016403682531b5d01a607b8ce10b1a161c6318c6718ca396426b83ff08a21ff402b80590eb607d46d7877d03ee094c0b5806c800f16bc7348347016603dc670841505721f4c3a5875f0fa21d1c3f887dd079616342c48c6118ca0f9c27684fd1de6397c319848308fe001c0ab811508723c6472e84290a262dfc29985310a56275c5c48b8503fe1cbc2b28ef51026039c3ac80690efe05aa1f3c0b30b1a162421d4347896212ac2528d891cc6397c08f83e6857316642c6858907a612ac2528f17087502ce07b8ce10b5e39a42cc85b11ca6105415c8f0b0faa1d3c3b487d10e8e20743ee879d01ee33842d88e53082a0eec04c8d3f003e028c6e58f0d042e021c00b85af1cd2177405983471cba390478c8f1283471b4c2ff40b3803e03ac05940f79e4203dc2be8d3f012e372c2d78e690b323c0415c87d10e8e1e742d585af1cd2068c31a8e410b0615fc07b8087002e399c79183478b160d1a2bec5af1cd2068c31a8e410b0616042bf857d01ee021c00b85990b163c042d582b91cce1f443a3879d0ea2372c141834784d60d1c1674751804e3cac788828b1c950f9e2c6858b093a129478741a39e1603dc2d78e690b3216c47298f0105721f443ea87470e9e068c41a8e5b014602646e587771a7d0ae61dd83cd093a3bf20d1c2b90bb603dc2d88e530776021c00b80130b5e39a42cc87e3103a10bc21f84d51cb216e420385850346085c1f38dcb1c961b5404b85ff051634fa26ac58d0b0e107c1fe43e7842e08646e58f111c810ae62ed80f70b62394c1dd80870b0e397420883e70e8e1f8c15c842f08463c1a1f3c0f7001a166441383e6857316bc73485990bb603dc2d88e530822) (ReplayFast.packedGroup 6 0x16bc10e4fe5843608740068fe38b1209ca7f0c02f1fbf16ac11043ed87da11620d0cb5103421e1c3e54fdd819603ca7edc6151fb31cec3164fd78e8618b27eac7430bf93f4e0ee85fc9fa31ff440785689ebb1cf47ae4fcf82fe060433c4fcd82fe060400d4fcb82a605ba182c30505993f263b880f49f8f060c7804fc58ad23d1e7a381709f871db441b4fc181c218027dfc6130c4d3ef634587289f7718342214fb98d8a0d84323c6470e513ede30682909f6b00e41104fb38d920d8a7d8c5250e5e10ba7d7c1770d6e0d3a7d6c5e704e13eae10587370ad13ea65a886dd1f4f208c3e24fa58e1e3d027d1c70f15fa3e86119830f03d618027cfc267069d3e763ff84da9f37018c07a4f998412018c7cbc5691e8e05ba30cc29d0546186413a4f9580ba042a3b8c77f0ee13e4e76a85689f2311cc3144f8f876a3e36771816e9f173b441874f89819e11127c3c6cb0a213e161f08f838d02056426d4f8196a23d840794f7f942e18b242cc0d302151e3634b878c8f131e2442c4f7d88ba18a2184c2c306113dee02682429ef316a41eb4f779ec22d427bac15502dd3dce10785fc9ee308442b94f6f8b5608727b6c1850a1d3dae2e583fe9ed3063c365850e9ecf1c7c2744f659eb63d8e3e585770ad13d863ba87ca9ebf03541504f5d8a763b327adc73716a13d66017821e8d571aac0d04f5781aa396a7aac73716a23d4e2be842e9e4b05dc0d04f0f873e1f4277ac2110ae13b8e3c087ca9d9b083c2b84eb98fce1dba72dc615054138be30f82a085271834149407f81aa01fa6e0cd951c5d347e411881096231f2c2bb8f2e80971f643c540498092012c0fa495d83ae207a498c61308b121062d2884090c30fac274485f819603d242ec6130c59216e65d8cdb0506331242bcd2f1c7a0a0c6e04085810a02ec06c829c90ab11c431448518c2a0a7a427c1290c9a0b3a424c3c71e1d0b1e1d382c69087152c77a42f3842a0bca41fc3a91cb51d8e20787628d5f07fc357483b850a347a2b2c7330ac9068e2d081a28aff0e742bf46bd80462c4223fc6bd08fd16fe1d185be90730c5c4ae4323864624c23cfc39d0f3d20961dd88508eb30eec3ac47e380521f8a3bbc5df0eed20661de8ee2901b00ac79243e780520f9a3f6c6850d4910fe39c843e87730e741dc429187460a42134c21704d1159e1038ecc885f152c2b342f987420be2118c215046108be10a822e85270e8c14942f5877e10ba160c3a105e90a561d182948433086416047cf873a3ae21dac39d07690ece1ce83b287630e741d843d187760f421e6c3bb07990f561dd83d489030f0424044438aa2110a3c1c7cf0f051f363e787cc8f7f1f3c3df47b58f9e1ed23d1c7cf0f45075e40c81d68f0f20643c347c190321fb23bac8190ee91e0640c878080131f04004476d8f821db23b2c7c10ec91d36406874c8fef20343fb47eb90761faa3fdc8490ff51eb642487ac8fff21243ff47e190921f82411c85710a91eee42b87ba903b217440e475390ba1d4a3fec85d0ff91f9e42e87e68f7321743dc47af90ba1eba410c839107d1ede41c87b682fb210c0be47e590861f923c8c84f0f210e7e427839e8fe3213c3f8470b90c21c2a40fc85f0e15207642d870a8b0b20842c24793903e16123c8c81d0b091e3e41285848f17208c2c241d78f22075a3c1c79303ad1d563c781d68ea71e2c0eb417d8f0605f2004c75500111d363a980088e931d3400447458e9200221cfc74500110d361cf834c869f0e7c1a744fb8a9a13ea26cc54f09b1135e2a784d689b7153c26d44478aa2111a222c551088910c61df843089070f042414f518a9615922b0c54b0ac1158e2a585629e730f0c79c4f358aaa3cd2797c20b1e5d3c2e12e8f0a829f15540a745738aa615ca50cc25d14313afe1e18ebe92cb0f0c4b24f05874a3c12786c3c91e19141e39b85068e970f1c3a5475f8c9a1d7a2dac3c70b693bee1dd8efa88a3083c22844d5809e13522dbc3c70b6d0d1e1de83469ddf0f0c77745818aaa1602300c3a90c013b3e29a8ece8f3716c43cd429f87520a7a22dc55908b50f6e1e183da8a13155428443d987860f621eec3c307b90f5e1e183d6887b0f1c21e4437878e10da21ac3c7086911562ac845488a7156422944598ab21162185c3a706150c3e1d3830e86230e9c18844938792124a1b2c3a506c90d7e1d2835e86bb0e941ae449b8792126a24ac3c909290ffe1e283fe89d7155c27544e98aae13a2273c55709cd0c261d38308861b0e9c1864401878a10021fec3c507f90fe61e283f887f70f141fd4439878e10e221dc3c7087512661e4849889c7155c27144e58aae13922b8c5530ae114462aa85108a1b1554286450b8aaa142a287c5550a1d15be2a9856e8adb154c2b64f33878a3cca7a7c5ab0e9d3c261e48f088ed316bc3b44ef78aae3bda78ac3a71e293b6601d8ed89e9b18543164f4b821601441214f4982d63d1e409877f90921dfa3c6c78d03ad3d1601483d29e87164433848039032200a3d8c8490f613d0630a86269e7f01846664f3d847e09040058f1e908319741e987d910813cee08889708ef31de442045c98b921a9a79cc5a907b93cde30186050b2d3cd60c6814e9e6701642e584009e63037406c801a87a70eec1e94f2f8a961cdc2b24f2b9afa381c0c98d2c9e3b1cdc29181311252))) (q (q (ReplayFast.packedGroup 6 0x2fdc833824904c22f0c6048bf300821af42dd828f0fa2307676b822e97df0e945f7906d07292fbe5f782e31f5a2fc44a983a917f22fcc14783ab15952ff65fe9073190d303660690731969304e2ee85fa97c3004c05f40bd801e005c05e4bdd874a0e9c8064bd78d3219720d1c5dd03452f4e20b8f1a979f01ac3ab85d282f70a9c0bd4bcb96660c945b14b0380460f4c3ad806a92a7254c5818c1c978f096401187db0fa61d94770806d064a3972581cca51606416c8448bcb0492096c5e38c5b18fe2f74021840f179e20b431b8bd3003a00e4036816718252f4e3938715044216ac3134bcfa11231fc82d8bdd081e16e41248b030ba52f1e5e5825b0492416c84483a707522f846168bc700462f4c5eb8c5f179e010c03580e5017e004c123858704412f5e844905b17c230b45e5825b178e2f4c5eb4beb864a0cd45304bd78e2a0e9c3918d5518d12f4e011908920b62f845e5825b04920e9c1d4800b006a091c2d98bcf19661a5472e90a110592f3e62f8c3317ee010c8514bcb874e0ea411f800b18a92f1e82d8bd7196216bc110905b179e2fac5e581f103be0ea401c8035178e2f0c0828c8904f62f4c16a8f3d918e3c7e51a82af14a132c682d8bd70e2a0e9c3918c698d4e2bf262ac3a707523c7c1204be1880e10545f04c2d8eca20bc8448c69185a092412d8c550eca20bc6584cb3874e2bf2658c3a719621a5457e4cb1985a09241d383a91cba16cc648c247190b002c1104c69a1121c541d387230752161c2d782410492096c3538afd18ab317c2dc90989897163c3034c2d874e0ea411f800b043d2fae1d283a7075209c4841826e9607312c64285a31962417c5818fad18592c0e6258c850b4632c42d28cb32112324482d8beb08120e946348c8918aa2c0c8318c7a989716641d383a90b36167c2ce8c871e7a416c12d8c5b21563eb46138c3903e2077c839822118962ff4082803904f6231c16a8c1296070b4c581505b84ba416a855cc39074e3c2c5ee80e920e62ff2854c9ed055e27d20a3c1bf028d429e425816a9e7712c479d50a58d322c92851c0e900d52c0e1d28349084a2c0a850c7d907a1427e2c98670815f03a41cf8767015d427600580150295426e021816700d932261d283a707520b2c1648591002a091a625c3a5074e322483a8c4aa133317c20385d2a12f1c9c38a8626a12b16e4207908ba1161f4a849c3a5075209de2f880a304ed207e401881ea10b17743c8495392a6307438a83a70e462f9c82d825f0d5a2bf46314953983a1c541d38723210a305c82f86ad18c6059c4a9505f84b6417a842c715074e1c8c76c86a5067e1c5439186a5074e318c8428987107320e45a05091874a0e9c83a508fa0d217520ebc551019e075a846c8a3063e229a845cee10ba542261d383a9210f172c02c8246a10b318c65686991949420e2c78013048d420602783fe9d7f16b42618ebea0ff0e941d381290c9a0b4283ec03107b541ee236810aa0f323ec1548ad8a0d70e941d4906a94df2a3c18e8a6e9f5b0e941d48faca0ef06ec1c950758c860b2a836d073074a077c0f386f520d941ce2d58816960f0db45835071811202d2837c017029509ae1a485dd04d53af60de8ebca0db07141c949c1936a26cc1b789c0a0d7025c13750698d2a0cfa833c3a5074e0b2c164858b001e087a832c03107b9418e3788394a0c31904786505f874e0cf282ec02f0b5e087a82dc3a70752013411f493188da24c282cc3810f3d415e82b8b0906de2c0a82bc37507022d1a82ac7af0f85414e39f86268c8f192c32350518d6e1b72827c5ad1ddd3bd63a18ef49fab08442398fd49f77033c7dd504d8e1e1c7c313504b8cfa055426d44438412032c2218568a093063c365850ca08f1ce433486a8a08b0344069801aa08714e4820c7411d993d867b083b8a07f1a44188503d8e6e40ea7eec20908c63f7281dc20908ca15a281cc68102b20be281bc38f04ce3eba81ac1550cfa13625d7c517175d1ed62b490330f6a206a355c1ff02f214643558f5082ff0c940bf5033864a054c33f82f89a13065c0cc8d08a063058c275502f840a05ba816c67d0d3929ae0a9815514d505fe0a99028824f05fc0e14123824e048c0fa502b9312149449050298e663e5e1028f96a04f002c00980c2a04b080c1c0873106520ed2801c3a5030607d21f6c0df0c260fb27adc18306c52ee6386862c9233018c7e547bb9772118c48c43059d8a0c1235cc61f01c211621a7c159200505ee133836b0d7205ec7ad834f0f761f12811c0972043179c139501f84e6026c04b81089f8f0e447e3501d83063c127c9c2091f2603d27e4c1fb025e018c7e48170a037121427350198b4e19c280bc04104614056031816ea02704bc0fc819e8f671ad436e47818f021eca808cbb30a4a279a221c443201f1fac40a50098a420814804500d823a0b22805c16309d140267a88d1f0db52bce06580c915e5401e79882a2a00b075407a50038d020bda800c01502893e767ce87e89fff143c0f28eea9ffb1c3c3888ff89ff71dfc3aa4ff984660a8c0f5830e9fef121477b4e2f81c238ba7fac5d51fe73b843e94ff180ba088c131456f841e15ba7c6c7311f1a0ee27f7c0371e713ee61d28fb880f7012403d4fed83ca042a7f5c5c707fd3d1e0ff81311e8e24a27aac20b1ea93fa608e814a9fcf) (ReplayFast.packedGroup 6 0x1a4c8054fd18a663f4284dc67f05ed419e297856ea09f025c04982a0885f10bc80784449fa312147a7c1850a193a7e0338321205d3a2e02b83fa9d0f078c0ed81c499f3170c1fe4cf580a607d2678ccf1122611845cb4cf188ca117c4854cef84720c3a223c0cf0c1a111a675c2af07621b4c2df4ce9841a034c0fa440d99d233ac67a840f081933ae6748cf119d6102c6774ce999f233a2741c261010533e667a8cf9081933a66788ce899f333d420b8e82881b10347454cf5882610542048e9e881b105c2068e8699e333d467c840719e133d6208840519e93d1632382ce9d7f080c0b54c2b878a172c0624bef8a323d4244dc1fd040e080c44d49b5936a2fbc586812f12d92fbe09b813112a926d648e89b5026a27425e9c611048d201e83986288c2f185c2cb457f8e6e15fa281c0a10a0610ea3fcc09704e91fde38887190ded160e39c86a48af307fc0cf44c78e6640b225fcc97087a30ba241c25b1edd0afe31a82be886f1ccc1028fd12069021e2038f44806f20141de81e103d215542ac8807097e00dc6038c9d219a009409584f3038a328c0ca80e70906325421e843720ce30ac0438cab042e0a0c05a89e313ba0f943b3448389de278a220c5570aaa14645d340e78aae278201bc807006e16b41ee88071d7e328c3c18c95097e327427780370b5a307c402849d098e3064089904f0882100c64c90c717d2008407385790b36120c65587f91e9e43d43b282492136319a073c8070b5a201475f8ca30f06325425f8c9d09de110464c90c717d2413c20180e7105a43546588c44888315542ac844081cf201c25f8c9d098e3064089849d1d7e328c3c18c9509de16b440285550ab21fdc5e98583209e100c0738c99088311045ca40e78c6e00dc1de90c717d23114021802104ae1d34035808701cd2f4e0898bee900f201c86648258c82126a403c80721d6307a403c80507be109464187f321b6167c01483d30fa63b843f9859f100a2fa4412880717a6326287bc6430ce143d62d7825b043d1aae39986aa92cb129c64e47f392ca1fcc64184b1195d1fce87a849d0fe543d64b284a7190525962d88964a1e7008484d4965893a2592878c3910df543be17190a4a1db129c1ea50eb84ba4172874c36507291f5600a82cc8bef17dc3ea50e79dae1d72872c5930b16181a871c09704e5438626090aca1bf1c94389862ca1bb16a477750db880e320a05ec0bd18c9421610b859b2109436619490d782d63c9e77183b48bef3c9c2fb50a1897642827f9cff31cb943562dd85b91009068e1dd84ab03463ca444c50d3802e0532868c7250e26189a867c5b112c943368668cab20da3062866c7130e4a17cc31350cb83221b342a150c1882a1d627d7c5bb0082094c1174f39837e154c2aa84c521812f1e20a8bc69db3179c13a4b11897a42b23bcc20b0e6e2c441dc4541880e0f4a279c5530aaa130c3bc854088fb32bc34c8c6687cb11f41f2839e8163018405844f189e613c44ae482584ae3112403c043080e167c2a9855908ea039458148058aae156460f8f33191d1fd60268080807700ec79c47f3a142327236bc6d705161e9a3f2c5af0f7f00bc11047838aaa15643a545419d7e154c0f081e90aaa3b642a047798de614fa31cc6330ef23be227dc95f0d3d0dee31a877b0b4a0eec16e83e70222197c32e81f902f218e410c82bf0a3e13ec1bd8153100a201c3d887bf0f0640cc0228fae8eab1ffc3aa40018bb61fcc3fa87e50fae10c400088248f0b013c3c244bf897e4282625c5871895432659189b90a322c82863c42120f943162c882cc83470a0c0d150c38aae15542ac8437086a005c2c9849a887b15542ac80a30be210f2860c6f30a8542fe32182cea17b07840f490bba0da41cc0e250b98b5e205a85bc5570aaa1d7a85ac519130542ce188833e8ef31de432f4fb7819e3eda5d5c5570aaa2e9c28b8baa8fbb00e46aa413b8fba04ea5c9c557121e155c2ac90b308c62e4a859c5530aae2ea2858c4030aae15646538be9082a103c6418c8f07f60fe4005858707b542be2c98606a15b155c2aa9098a157047463250a3893a12c42538c0f180642863208f088a83070c2a05099823e12523afc3c90ebd420e2d58f58a0db16ac7da50678aaa1564831c5e50869417e02783faa0b72a9c28b8aa4a06319f40aa8735066a0ee43e3877f0ffe211c0b784db081e1a7a7d4c6cb031e0d8a7b5c7310d6a3ea231cc6390d6e086265ac0591ed515962a585210caa15944af869c99671cfc35642b98e760ae2658c2570ba53226023822e990f1cfc352871f0c4931fe2778b9e98d3179c3034c5f8bca10e262dc5f10875315629f8549030a144217ac08b0bb60bd2619c2fb048930b62dd9016981b1e5c3a24c0b85f60b32604c6932061300600b80c297fb092419e4aff874a06fc57f4bf784521a725f9c017017d06860fe81a097e30e94831463b822e18ea57fc6f3072d18ee31d848295ef169c33b4af58bca181a568c28f188121361b78a508e2b1cd434e83b904531f3442640fd92a6085438e8715074e0ea432886d50df22b4407e822915fd023639a83b8808b08540468045001126c61d283a715ea2bdc1b689b097df13bc2414bc3978617cc84b4bc3a12230345fe8bc318160e941d382cb0b16205a5e1c3bb17ba41fc4a98fad20e630045f884a517de)) (q (ReplayFast.packedGroup 6 0x446c19a832b1269074600385b10c2646fc22e8a930c1216648db824906b62a0c8e08695067e161c0e8900b227a44142d78e7683a30fe46d781d0a38325044a3893522570e048a1435b8cae0d6c895800686b746fc30a91a91526184c1ad4ddf870e26a21adc3130cae1a5436685890e320cfc528919d126a295c8a28367070e21344cc8ddf030608347ad836104e6026c17e835a83a32a7c0e88aa2a37f46a423888550b5246dc8dec079085146ee32b865514b146e609590e3038546de30a8a83236b27e41558a3ea367117c54f51b194ae117c5294f4b9ef63d2a891c61515ad3e6633691228acb08142b286550e0a3e628d4d1a90c2a234444fc8f7054e238a3cdc89f054e229a0b8c135040a0cbc45f865902e2203c3f3879b088945a6388871f22d112de102872f0ad2204c3fd81350a42196c7e28409096d46be1548acaa35b1c4438f91a1149146a630a91a923570ad41548ad6a35318548d251a78a6a3db28d2ca83055e28fa8d1ca85055e2902854ca4b055e2a42853c933055e24ea7a3ca8d055e291a46fd0a70d3923161a882708f371024207879a917f1ccc2b448bd88c62a7a45dcf490ac51abe2918201065e1ccc35780e91e8d1abe097832f0e661abc89842ad855a22ec45e82b1054a237a45ec8cd0556231245dc2ad117622f415388be855b42a415982b7055a28ea854d0a9056a0aa45024fb182c60c420b8c45f02e115e6097838d1f62149440988110efe1a5c0b481d30af1468633386a4a233468488c8998a34304bc0988a58a22f054c3bf884702de095c88b519f840a15a44088697025e44c47e281d301d2066a36cc6d90e0a1a728ceca5b0cae2b1a644c3471911466e1a280069f3b076428648019f3a11123f5c15322f907461f084db233620040e887eb0889466e0aa84db233300fc0b751978a4a0e1c893415d82ba126226dc15509b51abe0e986aea32b054c84d40f780d603dc3a24f2583fe0ddc792519386fa44b27a9c7371ea61f3a8c8c7330f69463e7718ebe89b70f8433e84da8f6b08143da518d8a5a143a52fca4d06d2297a8c5ca4d06fe266a8c4c37f225933ce6d78cf2a30f18640fa518580861d5c78d5183823205921adc7270e4a1c7c188835b03e9460633f83250d3d45fe3988f8ea2fb1cdc7cb4f27840604bc1bf8f2702d945ee09281f4a2f30ca418e8a4ca2ef402c544517582de212c34e517382c60c3a68cccb91a32103c68e51719dca09a2752c01500f93a4e74984071d4945be6f28ccb082a3772644c5c1191145b60e087f6a1cf439c7d7516b82a213a28b4c66b0d49073e091849882e31ccc7e2416d82e2073c0b6516783a6067a8b2cf330ea20a728b1c3fd01ba0a728b0c97516ba0cd45c3515f830e19e2846cafd000d39ae39a8f8e91e723cc8468325065e239a479c8f3164a0c5c4574e5580aa0912664cdaf1991338e7358ce3082a39527c7c2031f1d02ee04a80baa2bb098408d515b831e0d928acc0590485455e05f913381b244ca8aac5bb1f5e3b9e77385d2a0ab1cd41019054a2a70ed4114869ea2471c643889122a2a3196409a8d9a9cef33f47598e951cee36d2679ccfb19e633b230cc1e50c320a728a7c2050cfe054c3998569102645363bf87b1108e426c0b582dd0d39452e09a865905d54526388871f0d59451e39686570d392576396867f02a625728a1c20b22854516101914388be44928a0c351062144fe39982050ad102ee0d480ba8fbf054c7cb43478f321f7c1a3513d889e01641fe513b812a06a40615055a06641541da5139863e24da30cc357013e186227dc73309f544de1019124a26b0cd419b89f4a267025c14e51319e9215a2897c3e109b544b61059124a257294419a8934a25307ac08251279e5e15f43e751258e6e3d8c3e747578eae01aa891c5370ded3ad634c8eb49573296455d8657157144860e080c0a23f048c24d511d8e221c7c35244fb89f615a288dca51065e24ea88cc1351349445e33f869e8eb7008c3ad5115831e14423adc06b0eb61d624afc95f0ad1429651a83811495379e1c089ee94ff379c17090a4909b2134539ca7307020da453f4a7394e60dd45485113951e2c941948948a2230354106810aa21f025c05f4ddf8b1616242c387191bbe0bec1668015030e091c14c8362a21b07640f28104a2170d8c7ad818b0185213652e884d149d4426011841500823ebc873806aa20f08340e15105809e0ff2881d08b07a139de2dd8e76a203288c1c78990a1ff083408250ed82220afa73bc415211643026efc71906be0d8414c8c33813e09ca168c58b0b0e0bec619801505a1374e6e9828704f2377a6e9ce7704fa374a31cc4a90c713f161028fc497731c645dc4f81840e3e02163c595058d2f5e2ce8bd699d7081c67546d78b461b5a804c02921d9159639685649963166c658444388c6110a182c05506093e6639790089233080448c4cef88ca3e625f7c1ff17dd021e2cf808685730e9415c47a7804e0f52140c5a30f4d075e1d181d684d70a041354269850609a20afc15f19dd30b61298c2c9f6307fc7d848998776226235ec3bb0d791dde10b87768f9f1cdc3e750fd82564332830c4c120c124c606b893087db11a41f64ecf8aaa3b3a87dc39521f30e640c18364a1eb004450b50c18b3e4302134c0890bba09a2875c4fd0875051e01c8146a017) (ReplayFast.packedGroup 6 0x4d432c843708861114544842b07be30248d3847714f612d27ddca3906d228ea357c205117e204c3d682f322962a1a00cc60f0e32060c7ad836104e60b1400c461b8c261ccc1028171025e1abc7dd837f10ea2a1450b8a2308c6186c544519f933e0abc4cb46af8e663eec1bf8a87150a118c3574ff18e663fc200cc019142d3eee0e8919e81ef091c131408f87461f9c0678f891f761d4c021808f01ed3bb605b8eeca3a31c64388853d2377199437b48bba37622ec52e51cb8a4a472a8e7c5eb21c547261c691c8a39b213c77b51cb83f23d4440988110efe1a5c8b3d16702d547262928657096712cc7a8461b82aa44c230bc61b0c2d471e39686550d3947065408a9d14c6054c8e051c58652435a8e0ca53065247028e1c38d133d3d3e2458f4ea37b056489750d78406435a1a7c847069e1944816487190e2165a8d6c1350cb2237a8c4c31523114686388871f157244628bcd179231644b286bc12f06fe435a17bc68102a61c6438f877d0efe1ebc3fe87c705ee136481282bb08ee2b1c330864ea33708cc19d826289c721d42cb416189ce138c0b083fc94df2fac537516b82c60c4489e8ef6a2d3205c083513d879219342cb4f6783b63d9a7f8c7b51fe205fa432c8650b2d21fe43f8596910b22142cb48819102165a040c02b01010d3e34081590e321c7c3ff87b1069d448e33286fa9e9308140988f4912513d1e2008057062110de0aa8437205a12a48984daf8c821a92565c3d71b5d2ae633186a4869f13641a784770576193a525c509031a10e2520c6f30ce5218e43185968d3f19f434f4a23890e3bda46dc8db055e2922467ca3d055e233a493cf4711b122f656582a911d1158632b87330ac122ee32c8ab88ac31584259c8131022211c411869d0e0a3bca0e8c8bd11a105c60e88171124e18540b8894e83a324fc0b8d1a90c261c643888a2303a21814314845d08e612cc52082a702e219b437b8b6f0a2608142b182050a9614f4298880f0fce2d741d186090e3e2d9c5b689cf019e3e240bc83df07c21d4c8b58b6a82e312cc52082a723520744302862908e62dbc0e886050e321c4452586290966448c2d786f70a26081452082a708ba184c304871f16ce2da406781710d4e2c2c189833b026a22ec0a98b3482e32da45b881711615448e2598a41054e288c5ae4a41a3520744302862908e618548918aeb03a2181438c87110c5216bc37b85130df20d9c22e82f3225a290426dc329164912ce8d481d10c0a18a4239845d1446184c30a87190e22136c54184b30cda1be437b851306ce2a9c1798a41155112ce3098a9f0c0a18a422e8a9309662a9a89ac3910df112ce10186090e6e15a4409880f10221dfc3fd87e70d2e3e247dd83e1085612ca520c7190e221c7c52044b387be080c38c871115422a8c89a91a71346148c78e813114ee063c2888477096a12cc32884090df205a41b39166a26b162c38f815c9483199c35386f906260d9c893415d89d2057427144db8b121c945238a3d1476290410287370ad2204c3ff91ad09b628d419a82f3148a453c1b4837f146e28e44cb81631f8e08347c8d0031cef026c1394a4b9496280c0e887110e3e468430a913d226a466a525c615144646a40e8892b0c0a184c30a8a3d13da28ec03383311f22290438c8711148e39dc39b91451f8a0d9c37c8a350cda04d452141d18c2a07445258aef054e2dca525c1d11555288e0e891a90c2a11c442a85a90c0a46f4507ca4b141e0a9c1528a22941f2b6c1588a0e9497292c50082ab152144de5db8659164d3a7e5c4845f17352ace563845f15653a767538e89080e3a7273bca4108be291a56ac1531d3d07468d48fd503a1200606781591001287e0aa8f8e941b196c5924a09870a44b2502c00b0026083406141d183a239da501c2a515a924ae56b82b114111b662d386a4896f211c41186d8852b249c4a741d1852a074425b8927854e25aa25bc2950c2a253a14ad1a908e211740e88615052a12dc2fac92715d512de30985f5054e0814397860916ce2d7458580cf0ad2204c40787fb0fce11141ef83e116d645a45b48521026a196c25b84b5062e11dc6048b348beb081439786150ad2206c3e68ad7204a2b3214ac29503a217d4493c2a716dd17d614a861515d50f8e1c282f3866a44da14ac2050e5e249c12491a908e211740e886130c2a1664304892b054e2dc45b3889116ba15a40678813101e20443d688470d9e1f9c411844507c62c2c1c5832f0cae1b6434e827d0bea0b9c179829492572b5c56e8aed15c60e1419a91448db3195c36c492783a21854501892705620a944a64927924e0a9c4954a0388ba074430a91c3140628341538a1e94070814397856910361f3456a8a05204a280a400c3e10d0220028e1c2b1054a2b5a505ca0b14230cbc19a8a109417282c56ac2a71439282e5028a0b141a0e148a24a07940e0ac41528ad4940f281c1538a1aa3832a5c5298135237f463c81241d1a3523f540e851b38702449a0e8d1b30c52169c388871f0d4a074455451b3a37e07443098615127e1c4438f8aa90d5a0c4c5498aa708ba1cbc102856910361f348d9902514a946ce39782050ad2203c3f38609150a28ec52880cf088a12dc8b48a86a27b27fc54782ab149107468d48fd503a1446e54991b3154d07460e88e778b5618a20e8c1d106b7)))) (q (q (ReplayFast.packedGroup 6 0x2b2c8be91b110fa2aca047c55b0c26446c39b839d040a1654072854b0492184c30787270e4a1824892856906ce204c407877f0fce023c3fd8ebf22fa04ac09a91a100ba295c51a820d019e3e243a983df02e610340e180f901723bb23fdc3670e321c940a8815314be45e41068f911eb5023e1028a95147a21e443b8a6302a6023a3f0c6110c26183c43287e110e621c41028153026a1fea43fc943155a2a5c5438a6914b2081422f8737224a46240a9836706d20e044d2913114f22aec1068fc7030646e2434c47100f221a4314487b8c2a0064388871f0d5e1e2410284e310f61a9c79e86610aca1cbc2908f5110361f348128a8290f746dc00c8615067621ec0a988c914c121ee30a8f3d026a0c4c102861303a21fee89887371505138e308860f02e21fec27147e99faa22123f0c87f08be21ec2cb44d78cc2181a20cc7c10f9504ce1f081551f121fa43bf87e10ffe05a420c84a709ad04b622f83e111be15a2047c54b0ad244c47cb880f025a04cc04748dfa01e3e2246bca8911ae0abc522440d820e3bbc20648dd950a233423088dc91a7234c8de88d691bb28ec5428a8910022982467c8cf1501236e0838fef08191246248864e919328dc15788c891030824231856890fb14848d9401980323f5430a8875a34a2342437c46f0c51218e097837f069f07e41a783b48ff71844307861502e2218c50b82af10dd1e265438a43055e23522b2d0a911b90d3e3e387cb0efe1e1c8b3419f833e1e247794019927e006455442eb88e2221a00cc019154d00fe01f903482db14c42c0401982da0bac1a7835b00322a0c39982050c2a1fec89688bf1026211c2b286510d3a19fc532456586ce183c10687190e221be43108875203e3f1a00cc34f02da2a0c309861502e20064179845d0ac900661b3801910eb29541b48a7690d3041c3dacfef085112d63a7821f005e041a0b6c733040a0bac1a781710e321c441ad84b5067e2a0c0b6886906ce462c0a987b50cca1bec2898f5110261dfc3d8911702d605bc819909b00ba088c16c826313dd1ed6308860f0f6921a617987fb88ba184c30a81710acb46d488d807922d105b639982050e321c4488c816d06ce462c0a9867f02d6237c3bf865110261bec2898f50896b0d6c175861502e22a0c25a85650ff6066e0cd899906da293a3fdc3670c22183c38c8a7b0f6b21c450b837f10d1159638c8711224e144c2b283930df619943da45658f9e1f1c3ff91270aca1ed643e8a168acb1c6438f8665058a193c23b848b090e40d455e8519134d12d630a835b02e22a0c308860f069e1c640a4911902da0d9c25a8a7b110219d443886591b3512d60cd8a5913323c74527419b86fe0da44ce416da232081417987cf08ba1f1c3e5877f0f5a1e1c0b5816d03a6017408380a7033626948a5899885d712d41758ac7151a296c81287c510461f1c4238381233a0cd439a87190aca10dc8168705157e3bcc7e8905a8acb2b1c5468a5b204a1f1c3d68381066a452c55b42eb951a1cd419a8203158e26a41c383b50f8e1eb452d919d025e0baa25ac35b069e21d425a85650c2a05c419f860f0f6a283c538889d1fe11ed654181710e321fec42687b48ff72a0c307820d0c2a05c438c818311b61ed689385130a2e1fec38c87b5142d236e1b38381214a0d8c52682ab203e27bc22e8ff08f6b449c3da85131e9d21d625a873310ea29c452e8a91135a054c86b48758e66081446d91971336266433f84368f6b416c89344b595560d3c2b287b50c1e18540b884b510ea213444e82f290eb183c1068719030600641b382f3224e11742898517203e1fec1b282c5142d12d6307871910ea294450b8a2314e6227425a4a238c1e083438c818300320b141b28367203e117425a47b58aca05c4308860f0e662fdc52e8a91135a1ed486b815514462b0a5fbc733040a236c8cb88691332285c21b867d1446269a53dc2c506be30cc1b048db8e6629448e4899e9177465c4cd45658aca29bc19f8673117639a22b2c34f0c2a05c41ad88db14f629742b283670032213253dc7190c1e236c10688bb0ce60d6c3088a7b06ce0e540c1856515221ed417982c508ba407c1b245658aca2a8253dc01914e639f246dc8bb0ce6052488c8d9a91971cbc09791ca918f07ac085489d88ba221e303862890e721cc50b488383d604223fdc3c9078e142444144b5840a22fc40988470cae12d42638fd115451ed64438596896b416c2b0434f869e234221bc335204a195c5fb434f8c2a186c35784b5124e0814156824902e2182430991a30196118c45f880f0fce111421b8a6f069e3fc41578a60886f0d6c30a84370d5f429c44e461b91b62a3a25ac615124e05c425a88cd067e184c46387b51162186c35747b58c260dfc357c1d105e5186e1b383690032232a25ac4b5067d0d3e10288bf10261dfc399886f146e285c3da834f1232322225ac3130c2a10de78f8615124e184c8d184630c36467c21b836705e62a0a21bc6150c26468c2318171003210dc157912d06d228e221bc4370c2a05c438c871110ea285c25a90a90a7a448a25ac1710c2a21d450b82050c26468c23188bf1026211c3998657205a288c54444378c2a184c8d1846302e21abc21b8367003110de30a86130e66081438c8609117e204c40787fb108e1f9c3578a731f760abc0648a87150a) (q (ReplayFast.packedGroup 6 0x8a6114914694070abc4b549d39a7a03a466f423188de109a023c0470461272e1b9837513a9237e39a88de936b032c0648af0833f0e340cf49a9865e2c2a4d3c46f0ad9152e2a58b72925314dc7cc8929142d267632b872d040e0cac82c899b845240b24b9c20303f222d245fc209117d25361f5900a91f704a424c48af929a22bc47d832f114d22be194832b115d253659288e9066a22824a1ccf111fd24e6015807c885f1cbc217492b823e1322494c7190e2246ea491d057171123962038f1a91bf1cb45bd48dd9cb239942038e5291b703fc31447278e4e1c94090917a91af062c8af48d384c2097418748cf84be42ca464cef7067d231e28c8b6c8f6b40445db448f891e1ed244ec621020d0b060a982c08c9f170c20040d38e6a454a02dc0d300b5123e38c871f091e193a449c20b03fe081448e488d9cf639b420a8ce4911733dc74484151d4d22262e183f8910f076c894488592aa24741c6897291070da41bf8381139521fe0ed88c690fb080c0fe820b124521ee4b781f913a521e619a832b12ad21de72085c30849165608e90450b2a0b32434c5e90871200e3218832812b025404981f48ff71c9c39282990536461a3f0c7270e4a103473b8f2c8d57359413d8de28a73002c00680e280a7014c1fe43e38bd609ca1e4c4a70d790a561678310833b185400c819d05290bae0ec8fec854b132c26986410ce106761528019033a0a9c5b842a5833a0bac1f182a50792280c00c43c982e20f2431091d102650a9629c8019033a0a9c1528a1d10d246a229cc019033a280c30982eb07c646a43de8019033a0a9c0b883d7041a183c30a86090e3e20443c382211f6a3f1c005807519f2443408281c3038a07ac52084e90d561ccc29c826719922d72355cb7522a22c3a1f1c6ab05d60f8c00c819d054e0a9450e86212352183c30a81710e321c4411088170016003403a90f5221a09cc33286f907261fec1b246ab8032067415382a5079228721f1c019033a280c3078019033a0a9c30a8171079218844da814904420f8c006827287c7366413e8d70879346a40b88221102e01d408342eb803206741538b7323521aac0b88019033a0a9c1e489cf041a183c30886150e320f8c17587e10c4220443c3880309ad20460b8881690070e540c18365100644f44088fb5038920460dd8eef09a1200e630867087c746a43558019033a0a9415383c9139e0f8c30986150fc211c44018a0b1435200e30781710c0e185440b87870032135c8d4861502e21c640d6839506ca0884005807521ea1fee7628263058a0cfa3f0c60f02e2221a355c019033a0a9c5b98019033a0a9c307861502e21e1c3558b688f0f09cc00682208d5719543f0453996a62d2c5a38b4f040a04b21e4d1a91faa00640ce82a716de00640ce82a716e61ccc0b880190c2a0674153853903f206443c385251ea2204441186ab0792232c58543c98e320f2450b860f065e1fea1e4c3c9078e224c88a888c8ff70e6457e8a7b160114e61c4838f16250f8e29c8ef4833b185457683e3235218540ce87fb135e1ef457547fb95ae0cd40ce87fb0c2600640b887190e2224ac5718889135e285c29e86650df60d9c8a1880315b91fee56b819d0c1e184c00c8719125626bc57287fb06fa2b323fdcae3066a0bcc893914308ba145456e8ae900f21fec8d347bd8a763bd20cecad7033a1ef234bc5371de9067639a833503f200641c183b50f9615dc0b88719033a449c5f785130d2d0f8e30a83e315d9214e0ed888287c7185457783e3235218543de43e38c1e185400c817115ae22741f147bd9faa2baa3c3c525206e214c3de82890f0e3c923cdc79b05520ad44a64853871e40dc429905090e7167c438c4150eb5219643288e5056a2b62432c2a9054e23ea327c6650c9d200e03c847122d1067e35a851f02f2067a3fdc5b7020d1fa628b8b208fc300640b886731bc609ec40b8d648967195c39984b28d57149439986ab05121eca34bcae50d2e285c1e483c70a12222a34bc6130c1e1c6457485810916292a206c5eb04e106761028523081a04c44948f49050a20440e986970339147640187ca869f0e0c098851d069d1abe0aa867d065e46b22b2c33f04c5152e28f8b6c89c7138c14382791b99138e6e4827d1c9d135e53e8d14881b3d240e981311e310bde19282050e66023c1be87c70f9d023e0a9867f229900660b88019011e1c4438f8ab9026743d4110408f82e200648db87110e3e023c09986ad127e184c43483130676103426b861107f2138c7ea8a6b151a296c5368abf040604d417b816a89c729ac5568a97156e2a1c55a8a6908e6080c340862911b646f402e919889af184430984d6881b184430787e88267023c0b88615003246dc30886130e22182438f86af0f12138c4938f3d026a103446784d711ae152c0aa86a70cc215940998329237d04ce51d8a85119a118410080630265152e46b8313067623745358203119205ac340877d0ffa44bc8d188d289af1c4438f8daf02c11036307846f223a135c314408f82e2185400c91b70e221c7c43d86ad06260cec30988690c1e21fc3f087190e22023c4a08937126a24f449d914308be462443e836906ce246c4a58939041a198437c8fc70c42407a047c3130676184c434860f10fe1f842ad86110e221c7c541808f07f229ac35286612382) (ReplayFast.packedGroup 6 0x5e428f81a09fdb0d141874eed900e041a581c41516050dd62c385910ced074e1ba81d2839f038432481ce95b31a24356463b8c762b62506ceed141a44da7e1cfc309b6261a7e1c32b066a256279ecd670d3235a275dc5e508753ade4b58b35062e2c2a4e3d18303e925264a489c69c77168c2cf85a51d6d31b61d487430c2a1ca261cc73f06761ab2613c689061930367e681c2942f285c313422f981a08ba5e7c2d9032626ca51cc025032602d251ad09718720e941d48c6d1f5a309c5e78279147628e41b48a3498db31b41d281df03ce41b41ca839320e637ba5f7c46d1dd52f3e4a9828f184d22b610182071159131e3e58577207a1f1c42387ff0efe0cd4399904b02aa1a7c2638e3b205e16740218eba9003183440045ff8bba17fa452cbef1a02065c69148a393be2e942928ba0908b3f0c838479f807a3cf235bc0e9179d19ae39287131dd2189a25bc73106561e7c3e384b70f89198e45188a5057a22820e9c319057a19fc35b81d3108a451a0e9c7af0f72074a0b5c135040a05aa296c66b0cc6165a0c6c73d0a5a15b20c4c18d03113f5e2c986769f77285c6684fa78d860f1c2874b519f4e2d42275c4eb08b13e662119065084d3e462d386249ea720c460945ad8b5a0f5a1e3c3c70b4e3d4a430c7110e1e218242ec45d10b93e2630984528313062400d4f87a0fa041a275c1eb09d51b1e0c78f868d871b0c36385969eef184c7754f65814210ea7b1c00d21a518ae39d862a9ea717942cb4f518c261cfc3124f4f8e7e39827a4c7411cc13cf62d883da9e6b1d0c2b64f2d8e8620aa793c01f00d52f1e2dd80410fa22f1c76b90169dbb00f476e4f2584163d4a4a1c943170a118c5be4f1f874e1a243944c67856a319a78ec61519a13c663a184730c59316e0518c5a9ddf11b406a86011d8301647774bf3801e2fca6aecec1048d35666ac8d5d080e358a777c5cb07f93b8e30a86011dc60a7a06cc01301b209143004a0d8caa2832324c6490c8a1ca2776cba5163a195c5d14ee98b520f6a771c0d904e93b360fc81fb115518fe47f8a2500c225d231ec63f0c7a1ca24cdc2070e6a266c1dc4ec58b5e19da75fc6c106c9319e1038b2d870a2d42595c14102863cc2149c0cf05252ca62ab85550ab22cac59684791651318e6338c6303e93aee3e387cb0ffe15dc82588811e363ba440c4ea78d0a1a0c2cb4e2d877207543e3877f1c5938ee1988e3a9d131cfc79b86830cc21a9a728c2071ca139f672f8e69094a394a730c6870d491fb639c86690fda11c488e85830c4a1a0c79b486187d621840f584589caf081c03082b71ca33d8407a4e4188d6184c7eb4e3b80c20adc8178ee30a0d38b610090149c4711743164e218cd2160a70ec43308b5385e39c86f69c1f0fac35c44f7866a141a26cc60d074615343e387cb0f861ffc0eb881d09ee1362705c20d220e37be37a81c49b9b184c2368fd89b8719842c14daf89be015c1ff416186523c9a0aec5870b1605840ae8499002a0ff26ccccd51c6610547094d8b8b8e1ca26c3ce3705b637ba444ccb50546187c444482589a620942654d85840e2d426bec2071eee03c258cc64109252af655e8e1294a72c245298a8107022a72584cd7d16120e1458c4d7d86fa0e2c5b24d718b22014a2e2c5c51c2a38ec2588d7c9a7b385471684a71af933de2f6843499cb1c64386862699bf473478a4cdb8e6a29361058a4c99b31c64386862a8f431f043d04cd3806e329a668c73f0c592f3e021859b04ae16e42078bce97df06540cc8d74878b0f145f7430582420c120bdc20b02f5237e39988de92e708044b94cc98d7e4632644c325232930ce3068f8898131afc8d34c018d2645ca43bc5cb22b113c61c8901c81fb168407e43e58a9a13c21dec3bd07c90f0e1e1887697ef37f46f984071be9113e2278cf897df170c2cb4a1194220cde19b8bef16e10cde199833712d52fbe198898696f717a421a4b75809e33e25a9c5a920f92d3e0b78ee307612b2e0268aca9697078c2864b4796d20e0c4ef45c58b8a36042558d768b8b12bc2568e1a848317141204b1393ea249419a89fe960332f420a8d3895e3080c8184ae59e6a317a561c28f158528464978a1114612b666c28d8b094a361a4b8c113094e25c2565c5c504852b0e12991088c7718ec25884a71cc118ee72b84a91ca10006000863a957b38dc2588d7a9573003c6004ab58c66197a559ce1f1c26102466a4a7d9c3e33542078e3294f7335471982531b5529e653c8cd31c4e10547084a7994f2104420b8cd094f333642098e16869f2dfc5c18b8713ae2a4c5ae89750e6a0d3a420c0290962210253ac0430082369a47dc64d11f529be70c8e230812336a1bbce1f1c26101c719436d86da27345408377168d295e5378a571c2e10147104a6f9c2238742038e2694d336e41418e0a90fb09fc75d8dc290f721f443d49c794de24ea1b6c9c707060db453a49c793420dac4e3494994de44e44a4487b912621ea52fc2671f6d296669786991a65295e20584111c1d29367b18506949737e4522ce330d3238da521c20b0e6e3d92520ce7d0d3239ea1e1c3c5078610924afc129099d1c9e38c81870e4e0d92225c73312be131a1a6c5e9089610d20e9d09b03a60d32511c5310ded14be2978ecc8a7f144429f4a03940622aa505cb0b055e2b32501ca03129d))) (q (q (ReplayFast.packedGroup 6 0xcac4cd46b18d661ac43c9469d8cfe0c7c34e4c8d8e2e1bea63bc153064a3fec48c47b38e5e0e147978d1f0f65314610291309883167c04385b9009530e629e84d098530b94179412d8c1a04b2199c333232d305e1118292980b1cc47284bef87c230ca3bbc6b50e621b6a1aec18306b916363bb8ee51ea500462c680110441220e73984071cf51d6674e840508223a8a19cc3a1073a0ce2001c00311051b1e2a286c7072d17ee3448c388b47168c3ac45c18b460a0c2fd8f290eb1011e2e0804697cf365474a8d9b094e3aaa5e7c7170df11e360a983a10f1a404a259c20509652f0e0f181db038d2f067548e8f094a3aba4d3c743134d2c1e070870095ff161c2c88a1695f711bc833416182c226b2568cac9232e26aa51cc2b3056223da4e5cfc11e4218a47a0874308e9000e1c380029107000c4418b068a4f149c4f246e98dd21b8439449c58b4e18724e0c649093126c64d8830e937b11b431449b18b8e1a4c840495d8dc6312a43ec0d708da0422438c61316e9020602780808bc317842f187289077054c192902e906f1484519483587de1a4c8b5483193962d2240fc9f9056a287230ec61d0b2e179c15047f58dbe1b8426947f18bc2179c7af47ab8b12427a3d3c7e718651dae10c876982523bda3b3c7411ee5026604c8f6c8daf190424c46d58cc2199c2cb46d19d6a3ac21e6c3cd0b76422a35bc5c70d0e100232fc02707a119766aa80b28c9f098482e45ff82e208822edc249023516f62a4854509fa133a1a5c5e7069516160f582a289eb413c05f44ed84ba087a240c02708f3167c2dd9102886318a40ce8fd90c0d0ade4fc8a83056e23421fac28514710ef6387839b8e3e18b21a5ced904e2026c151434982aa466482542f58c26193a177c7410d0e1ab216cc7170b050afe06a82a2850300bc03e427781ae184c5f7426b8d0e139a134c4711e3908be2968e60845b0d9c68a883b10f908ae00c862684331a4c7d841ed882a3fcc86041a39c7e34cc1418dc4828f00bc3fa413f803e1ada09ec28f045d045e11982a28223184c1fa8458816b16247eb4045863a3f2a000c0011dba28d2001c9c11106272c4e24001808a305c00180a7000232a41e581df03ce03f463b81c3016a064c628909120fe32b42678d9505ca26f205ac0011952000c053804501fa31dc7d68c29069202d207ec3a503be079c1c98def072902d60228c170006029c1d281df03ce31dc0e18bce808b00048368ca8800700046549073180900061d283a7000632b4000907518a100060018cad2172301401380011852000c65685a3008a064405a8c7703261f7460b40b58506254c1d283970d9a17fc6208831051e45c2022c28312a641c43b38ee515a209a2000c003195a168c4a981ed074a07c40ef81e7074e1c8c1d482771926176c0008c77022201140c8906b180a070c145808b016a1d9c3b687691dbe1f6c21883d5188213b407e906118c6139c64d82ef05a611e457d4111804e41ac6024045800231dc0018cad0b46254c0f681f103be079c022906b180a1da462080fd18c60bbc16989b081fb09244a9826117ce329402080e910e101160008c7707520e9413b8c93182e044416c906b0bb63014145808b032602d43b3876b0eda3b7c7788837086204fc14086d709da12743668547194100061d483a504ee324c0018cad0b460eec4a98215074e41ac60280270116000460b811101fa01143798ca1032a12b44d789c30f4e089c78740fd800632b41d483a504ee41ac00081df03ce071437983a5072901161d283968003324c0018cad0e3a079c57f850f1942418464d84ef093e0002001c003094a326c2588c17023e12ac650849d008a3af46024045800612c460b84ab1942129464d811f093a051c63b86d520fe31442d1828b008a324c8498c290bfe3b6c1354045800612c460b84ab1942129464d811f093a051c63b828b0be641fc62880450c6a0eec2ed80fc808b0b6c11540038b460eec1d283a70752000c61482771926176c8358c05004e226404587d10fb61f5c76f877b104210c417a8045182e045c16e82e518a231dc16585931189045e3f885db12a608545e0839b022e314483f8c9b0c66044c2408ab509ea0ef43c8865d027a19f482586d10b7a207a08bc10d042a18d40888791073e08b415f404592a608545ee8c510c6a1e442dd8ca4800701140018117193501162ee85a31782254c1cd8c1703462264022902518a1068e60b85dd0b460f2c5e0895307362f0c6288efb008b0b74088863500520eec10a87d10fb61f5c08687910ef6011441082bf043216f41f3813d0cba197c0bb834b03f22572001d07f18a218d42ee85a30776254c10a83a50346301465285bb210a16143e887ab07aa000c83b8c768347047c83f8c51034620d46508349097a08ae0a38c76822f4094628863508ee045c646822b1132205c602422b8bba168c1dd8953042a1f447728791102e301404482690456009c1cf50258bba168c1e583bb12a608545ee907f1786305c64d80270112226408986330fa20e7c7728791045609a2646cc9b0c6612940f6872309ce161c65285a30776254c2dd90850fa243041e68be70806101c8408c8c9f7b155c7de501f8c2a3c6280ec615202b1cec313501189a643ac267500f82c61a4c78a831104660d127f7c4f106c21b1433b41a18e62) (ReplayFast.packedGroup 6 0x418c639410b84062612073cb3f062a2c8a067c553019e2c8c8688553019e26142898553019e039c85e89e481cf04bc86640cf819e3cc42aa810b01ce3d2c0e3815503e6078439b8329238a268c8c9837d08ba118c7c78f951171071e46389ce821742d449040cf8aaa033c0858f8b1ea615541948fb08217033c18987210aaa034c08581c7208e3e9a0e3c31506520c9c4b185fb125d042e06983130e421554823810a81a73f0c5b889a912d5033e06785130e3615542ac80d31ea62c6c7d38b25087e0d9c585912d2286118c58a87ed11d9034e2aa855901a63cdc0e48517038e3a7c8c98fb0838f156406981c90a2e2e6c2aa8f371f16033c5d781c706ce2eac28981f303de07840f487210806329c6498c63006e3eec28b8baf040a0554124833b0bae2d0c7d888270d021cdc3e78f8f1dae13647d741c981a6155479b8f8b019e2ebc0e38bab0a2607840f48721176207240e283e5a172324a0e4c72f0aaa15645ca81f303c204ac0dd8c5108ba118c0848910838f2eac0aa851303c207a42aa85590392071c3a5812b07ca2ec43978f9e87cb1c8464990e107c9034e289871b0e2607840f480d30df61f740e343e5992a13bc64e40d3819e144c38d871306ce034c5db912d16e219a485e86f682f707cc0f781e103d2318a069c3670e4a1c4c2aa80d3021644b422e862482172db428a8b6881a7144c85e40cf8a261c6c389855703c207a42aa8559019e2e7c63f81c518321d2c64a84a3193a2c6483986f6819f3f347e7873303e615542ac80d3019e2eac7c58fb11ea619f40aa820506fa0bdc21b87cf16862ec45cd84d9022e2ba2069c5570e4a1c4c5518a8314aa24fc711820b0e663144614844a819f1b3424e85570e6606442aa8559019e2e9c5ca89830a522db4590867d02aa0814404880b06fa0bdc8c98e3f21b23b5c3b2914301a6118c0108c2d17c201aa067c69503e607bc0f081e9019e045c19f8c62819f144c38d871303c2042c067896b02f6259c7e383911dfe408c37e40cf8aae1ccc2ac8205019e2c7c58d8b0b0cfa055426c82a70a0d033e10283a30e6615644718a1f0cfa05545718b6711ee033c30683e508852b8e0aa867d040a1ccc1538507098e13644854a1f8aae2e4c8c98b6a91c7155c4718b6b02f60a9c1be8b5b072230da471c73302aa437c22e84711f2e464c5ae805d2161042e2ab873303e607842ac8ae715ae2b344a78ae306fa464c50f845d08c6017408588e29faf245c28b891095d32bbc28b8ae89f9f09247e6c69503e607bc0f081e9068a318a7e5c04110093eee0f081e9105243f40e24bb78e4a1c4c7114baf975e2eda7d8cb6d0a2e2dca7d3cb210a2a2c727cfc2050a2e0e2c86c8b6c975b2e7c5d68bb50a362e8263fd0ad0a261c6c38985550ab232743ee86f7195e418c2508c7f19292e7e5cf85210a2a2ec25cfcba50a2e2e7a628c15518a1147e7bf8bb5175a147c4f24f7f9efe27a428b89e298af315c16e8cb69f17262428b89829eff14642928bb09ea7154c2aa87e98fd22c9a7a5c5530aaa432279bcaa50a2e2aaa251c4ef09462e7a798c5530aaa15645ca8b970a322772797c04117c3010c402444180162f82073c44101cd187e065860d055e0a420e7c61f0ab20ea40e74a058e5e33ba121cf4b140a090a795c87720151fa63f48b228e0f0a443838f9e9e53184c777c4690c592d3e0a98b4e9dcb04bc68044cb82a605541a3448d891a05042654cf580ae33d22f8ce890389028e05185f104e53b7e3338661142d3b6e06f801a9dab02e48834ed3940e0ad406a88c09da31cfc83990b90c4e3af638f87110d4d0b4612d82d1043d362e295857103b6406a2ecc135065205548c783b0868f0d1c02345d78bb215d42eb45c38b86362a114c32b04524162008c0111f751876008861c938b00444e246d580221b5257fc01115fd3ad60089006845f0044117452d802214b2754c0111f4d1b0e00886c2942f004450b418980220622606c01118193a9e0088f7e965700445954e8980223f3273dc0111d1139ce0088ea69cd700447c547ed80221fb2494c0111251235e00888d69caf00447e746178022185a6e1c011208934ce0088f36907f004441f479580221e523a3c0110e8d073600881cc818b00440624cf180223b42636c0111da519e600886788037004400d45978022165a5e3c14f072d2d3e1018b4e94471a1c65949438e6234ca07ed07301f906861c381a0849f093c5e348cb8d7e288a456ccf112851fee2388eee8fc31fec3f0411181be044208bc615022d1a0e10588ac8af3154c63643d98d06370a01ec03d07b115360088f3086f715341bd434fa2c20d3a18cc321222d023e18c808e83ff07fc2bc47e18bd61f8221bc731086d218e1948862871b0e344654e3f866a39aa163c68d058d246619289189bdf0c7482a4dc59c5e45926cac32f229d20763a184508a9f153c33e881c98cf1cc46334d8d819639426c2c0cb0e1134ce1b78d849a3f0cc472b47098e6a3942359cc9301661a2419e444587c21f9c3fe84450e1244ba2fbc6b320790b6633482d881af035c83d457b8af617da656c6210c4618f209dc029022604ec1e948a5914a3caa418c831161532a66a58e75032a3632652c16719a932862d283d299371cfc7a04c938e7e1a92526c73714991e4e39f86a68d673b542b346598cb2)) (q (ReplayFast.packedGroup 6 0x11f46534021994e024486680af0116024486680af019e328c01084f318b9008604890cd015e00f409d80cf1946428401090cf1901008601b8253219a059c797802100da1d847788009019e328c2a98555022604e406681910b36150c3778caa807b100c01e8c82819b044c1e08167006e094c7978021042a435400480cf0aa601b43ae87610eca3b5c1cf8ef10f6e20bc6168faf019a04e419c85d505e20c7c0ba869b108625ba09dc091219a02bc067844b194502be01b80cf194642845f481f303de07840f48c63193a093c1e44091815e096c6538c1f21aa04f42cf8c45027e033c6518091214202bc12490cd04b6307c09e8c45194e167c01483bb042a43540f98725054600242ab855502762f942538b2916622cbc567847b051e2f3421e8be3085a012c1ea413b819e328c850859f0c4902460578249219a096c60f813d188a329c2cf8029079643540f98725054643f40e38be91e5e04ec25881c91e2216c478490a32186164c8718c97012230ba0e3c0af04b6307c09e8c45194e167c86a813f893a04ec5f4413d9dba04fa048c3bf042a024409e413f8e4a1c4c09f817ba0e6189a09fcc3b17be07cc00481e1020a2ffc07488ec815f3dbc3d48c83194e085c41480af194e033c65181ef0e261c8485090b70d4a0d041888c4504462fa46038cab027e2012057c7a9219a43f400485570ab202bc6698c1f0fe6133c7998425162d02be3d490cd07ea2fa2004c2d102f6071c00487130e42329c3528c1f100a096c241882906820bec05741c7988a071c76e824b21fa306400482590aae15546578c53190616943af8625194d071e0bd915d17d104ee126813a815f43f460c800904b22f5462b8bf5027e30c2004c17b0012033c65186f307a6329c86a8cd30c86168c17681c71e72428432788031d8a136434a849d07ea2f7c5e8859f049a02ba1facca704a61a021e9c25918a50bb60678ca308060bb4261803c85db05ec641864f194e085e20a8be8838f00240678ca31e723062057cff507a5022e0678ca30986320a004c259019e328c004808b214242dc62c408b801205ec12c80cf1946022c62c8c4f0c9e2f546538cd3015e13cc62640af84a6435487e825907ea3042045c71b03d2022c1b18009038e3b74866802505a2329c87e80af193e30bc5f68c8b1e220f04089821701123cbc78786bc85a345740bd41c78e3607a40458363001205ec2ac81c704c2193c0178f592106303c16885990b1232dc60f85b7086d071e38d81e901160d8c0048edd194e43540bd90fd015e327c6078c2f17da322c78883c1006a41cc35e82d1196e1f446108ed7210a094c80b863105da0b2a057c17b019e328c39287130c8616bc85f82cb001e087c19d88330dde189a045cc79001205ec87e81e103d2071c0e18ca7219a4354057864f0b5e0874124808b178a300c2d18bff07eb167c253813b882a422c35e408b83e605ec0f0864f038e041412490cd194e10f40678ca302762f945f18bd101160fd43b687db0896167c804444b89e62f7a09dccd3194e4354866843d1e5e112c09d8c3c889743340c9828501d222c209dc08b077e009410a8643187e044c3a28797202e0bb4058c2cd001e3552057c1c704ca05ec25f8c0f015e45745f640af832600940458c9f02260f040bd90fd1e5e02c412d8c21188e085414280ae81633cbc012808b193e044c1e087a919163c442cf86bd082a1f443ed813b073e1db405888668013433417285df17f6071c61282170011071e01a817b0e4a07cc11088290b12096c15190e2801315542ab90fd08961d7c86682e50bbe2fec63a81130c660f04653859d21aa071c3c784a917b60084797800901221e0c63944a98aaa155c0bd90fd08961d7c86682e518ea12a431983c1194e09843d48f5918de161c620878518e1177e2aa855702f643f4225875f219a0b9463a84a9022618cc1e08ca70b3a4354012874b184a085c04481c70f221e2c3e8874d1e5e2f6c13087a9210631bc44c8c7c838f15542ac85dd0bbe071c63e474ba19a0b943a58edd18dd1d2e2aa855702f643f4225875f219a0b9421e8c730116009463a8ca70b3a40243a5915d17b51d2e65384151e5e1f4c77087d10aaa155c0bd90fd08961d7c86682e518ea044c1e08ca70b3a43541cf8215183e0bec61b8257211d112e12c8c4905ca304212cc25903e607bc0f081e90896318a0bdc25902f5112e8ae90cd057607bc390844b19a6088c188833d219a033c65190a1194e09242d18be90d031a042cf8c828d03320c312d0d5082a422c4b286bc8b47033c2798ca28897329c16e82bb17da112c124825b1842311c2d18817181e16c476e8c8a8b6303a402088728b4743542cc85ab0b62315c64584150ba620b43ec85a28897329c86a82dd05761ea47b78c8b18ae105486087d31dc2112a2c6c00b2001096665390fd219a0b8c2c68cd3183e1fcc40281ef0e423b746458407010e1f6c3b282591e1613be469811a84b30c4c277825917d91636189872103de088c18787130d5a2a2a294c2dd1e75096612c802100da43cc7e544ef98d6306c0b38bec89b3136401480231791136660a802117bd128e18b8b36892b1254196832712d112564968329143500b60168144889732c4623444386760b3221bcc47192e30bc13e828f0b1907262ab8555021e044c24a8c9e838f) (ReplayFast.packedGroup 6 0x41cc23881068b87367413e8db08b4734341448db08afb177c6ea44a99b3a09ec6864299998e09ec65f40218b460084156802109520a647a0873f068a034c2e942999ede00862d180210c49059e75e9052804312a412d80210ba6135c1198299075500860b385ab04b6097425485a3004241b4110827b050a003481084f50b861e6a0b3c5ab04ba059c254822312a608dc159861d0c2a15f47ed873b018a141423486fb1f7a14f486785b68afb12a40b382370b560acc857861c856707940ee906d0385059e2d18167055a059c2d184a90c5e3d0439d857d0b620acc6a98cbf04ae1542159c2890566339c73f8257118518be0b38f6e85670ad415980ad1321059e0b385a30c49178639d862702e2067409986611d79059e254816709ae0a64119825b0756174a21ec28901d2339a1d5d05315f90b5614282870bc235a41708b2482cf168c16a86248043168c254906d0b560884006902104b613d41d58223004234140b3879a875709e414283ab087a33fa16ac5ab0442003c836825d0b46088c4a9823704661854317864705aa09ec31e8607015e23cc15a8649815a273a31ec5930bce178c16685c3198e0d7c6e380e90cc50b5630a8233046e41b42d584a90b46088c4a980211a0a059c16a863d0c0d0b568368d050b56088400785930bce178c166835f1a6a0b5433182b512a9191e12d8e4a8c6700840778d4a8c5f185411982370b560884006906d1dba097412d82490952088c4a98279050a18bc1d586330c0618f60578afc8c67181c2f38cff1972059c442462f850a18542d584a90446254c27a8d41197a34e414b85e71db2167c30e86070ab204e428284690d161914799863b1a76425435e45e1850e0a1479e45d38bc20a1c1428d4289eb174c13c82851a2512a641485a304b641cc27a88170b12438c2718ed110ca1e6c4578335095246ba27ac0350b4613d2312d1ab113d13d640884f48bc334dc1448e4e8bbf09ec6a745d58042059c68245d39a6e09ec6e445c3998e059c6b745b79e6610922d8c25d0235168e23885b080ab00d406a822312a61d3c2c3858902e2413c7af80c304ea168c02a81188b6318a42d584b500f2155683981068a8315542a045a3848a3a24678803e89e7168c27989cc8b470e141c189da8afb15f415882b30b450e3e1c78385070627aa2bac023008215d21c7cb79071e27422d1c8b5071e23f22bed10107060e144ca457580d61d6c3ae8575183915667ed86068aaf15547698a1a8aab0ac415988f48aa7169c23d86068aa3207c461447b8c0a1cec0fa86df08f5150e2d486068a83286c15a88c08a5316e427440af9ce602ba282c6e702e9140617f83f489ff161c2c78591002210c2279c38f16c913a62cf9102897f01042dd82570046167c25f44e18b3e422c32f44d985fa0b3225fd1550ba60aa43ab42a796ba0a9c56e44a986520cbc83c44a78e7e4524316449d819a091a241c095017d11fe39f86c10c0a39cc036847d8c2239ea23dc0cd0b2d11de65980b30b4e39ca225c5a70c0d10f616f88bc886f1b0c284442d82420592202c71d0a1d0fd609182cc87cf213c7b4875e84ab1a645eb8255107a3b842eb43d589c23faa1e9c31d066a2d021e7c13b204d0f2e52b8b7514f10f2631483c1a1ba16a47c343bf88ca29321cfd0f906bd0dee89f857d09ed0ce6106811885e30d4442742ed89ba13fc28082d180da002422741598aa20e840ac87551f090ae62ce84b10a8104a6094864d18150a3e25e909884b340fc0ad849a84a31ccc8c0884b1075093e20f84e88013002467a407b801201ea10bc0090b8507d60048cac83e700242f041ef801227020f4c0090dd1078600489c6839300247a24095801202520e3c0090c9105d6004863c827f00246ae413d80123c7a09dc00919d104e600482b88247002432341198012400a089c009024504360048fb88093002402440cf801211fa066c0091e0d02be004879481230024282408b801218ba043c009023101b60048728807f00240fa403d8012192488f4037801233d41fe40219a1a097465f4009a19a4344004824921060082004c037001200f401483cf1df6129c0678ca3195e428464e40378fa63b84004803d194e43542cf85d2801300f400480210aae1564201840520be323a004c5590aae0084004840320be00f41e58c8f21b6329a004c03d004200240f981ef03c207a40368c99083e323c65390d50b3e00dc64e90cd12e2129c04387d10fa63b5c770803f19a6193c63182511cba0c94023403f995e00f4252859f010e1f6c3eb877b104202ba01bc06d00423264653841f191e2efc01e805d0012033c65185530aae155423b90a1162242dc6578c1918a600a42588087006e18d43e887db0fae2104086877b10421a641bd90ed07ce05fc0a981f9177a00fc0b7406d80da022c0f081ef03d207cc8b08c628117433401e80290042017400485530aaa2efc048808b195e12c465087d10fb61f5c086877b104202bc64e90b7006e314c31a837b21da21040bf8b8c815f00f4258802902560f2c00480cf1946154c2aa84771df22ad426790ca812300f401085a50c9e32ba01bc03d019e328c85090b7195e00dc629406d8e261c8403686ad0117193c010406d8e261c84352403d9906437c0108031084219aa01bc5a50a510086010809100121c4c39086a9164a))))) (q (q (q (ReplayFast.packedGroup 6 0x155e2d58c688a8323a459288e71bde2282216c25b067e180421681eb0b563e941884503884a10a42348f32815f18541d48605015d14065998b6116c646444b444f5840a229a279c74308de18b2271c02f04ba17fc14f40b198c202c225fc6d51d7912a6364859689231b0c248427584ea0a2467144a5806a443a21ec1350cb6366a216d19b055a06742c2831087ab1bb403643d39a7e0a24733435787a60c9459a42d5896212bc74742bf9b9609ec69f42b3842e0ff2158c39307321bac1fa8ebe855b1a44346859685331b0c0c4850e850b14b488e427d8bda01b213cc6d50b0508d61d4826d06ae165c01f8fbd02c9087e35086a300d9061e1a5829e813f179c2cb4085802e059203fc357013e3b6202ac6e30dd601b2010c1870236008402a8187046a281c03f87a9050901fe02a8235030e1ea4010807f140e0214156407fa1c616243a74055846a061c3d48021043e01547e0807f0c023c842ab8cf300a6161c3a7827c80ab087c11a81870f5200840a380550c7a12a451282b116b901560c382350c2a18a401a904f017e040402a421f846a008413c89ca80ff00bc10f81711d6a0a8c00a807e84f3061c08d82351e821cec13c81870042150427980d521fe083402a4279846a061c3d4882904f10a1e2d587f10c0d09562d58606846b3dbc0c3c18704aa08d401782610442174c2d7816701a508d611a8255030e3b74142c27904fb12a431e4279850e0a146ad8cc1082a359a11ac23500420a9a12ac235030e16ac110800d204215f40c382350b560884006902104f20a1468d4235830e08d47a0873f04aa3e8c2e94255846a3d043a186290042096c7e08f2108e908d62d58221005e09f476e888d030e16ac110800d005e08d4131823707aa08cc111801d20da09f476e82490042095471784f50cd6193c14c8ec10b3e129415991850d2a03a42ea876284ab061c2d58221001a00bc11a8263046e0f5430a8233044641b413e83a91dba092401085e71db2165c3628255057e188c0368fbd1ce632d41598e491c9a337472380e900450afe78e843084ab18c430a83a91a0a34dc15f862303ea071c12a82e31aad0afe78e863311e509f61438187050a3b7415f8d5b04fa174c0108d671e82178439f8b0905aa10542d787bf19810afe2d58221005e09f41428279030e008413182bf085a38bc7608d18885b3b742d58221005e09d430a8263046608dc00683a90bce3b642cb86c5085a188c0368e7315f910b62d585e70ab10f5630a8f5f01aa041c8868ed90c3a188c08642bf8c2a09f42d58221005e098c1198237001e003483682850752061c76e80211612180c7ed873b08f639ec0628d3307ea1bec7de8cb5057e0f5415984f487ab0ea40e382971db204342818afd0e02340c6a2863b08ea0b9429b8b16857f3d7c8868f051db109f61428287030e3b7412d8261046a356c6b3862f082a330211ac25b075216ac110800f0c2a214430085e706960794303873b0a0204e20c3c81720e642e42c48171030e438c11a84e3057e414c1ea864710ca1a64740827d1bb50f5613c828714fe379215fc8170b12061c87190731dba00841538085857e191c21e8085082203fc6e942bf84f20a1c6f28ddd082210546e980ff199508d640b8589030e438c8398edd04b6098411a8647087a170c04284bf0ae908d613c828722de177a0c3c81702e200d482780bf102e05c482783a90b1241cc01a82bf1ebe035411982350ff2006c0c386290c4e2ae408087471d8610b401f405780ae0f52340c09b01c519e633c8dc3014919ae6a3827b1b9d193e6a9827b1bad12966a4827b1ba102162ba843d094a105404245a397b2308c5618c7a8047008c2cf918489af181c35d8596895312941448d53082a351a252ce7f082a39c2159c8f3056a2f2c4b442a99ce61a9a12acd371aa6355c6a38d4d094a095213acb011a81008601087a91052087408d85ab0b45021613e8dd68043021415484a90042098c0178079044216bc2d581670ba60b54327408585520214254802104c60acc01784d70ba608842c4817104ea0eaa154c0850952008440b9073217216240b8826300f219ac87185e10c4e059c271870d115e193c7ad82a88cd70084254826300f200d48ab4663a292414a327c64f01662192327ca411c9512a604280210806098476e864f0b4616ac110800d0566408425442b385661802327cedd04c2008401a881720e616240b886630c9e438a1bcc1f303d2181a154c2b505522b4c1bc8ada8cbf4434883464f857e443a254c64f09520a6432f827b1bae12fc6e745a38042100c317863d0b46197c1448e7f097e39c2331c0210806177c2e18575087a12fc323cdd704fa39fa2efc279050e367c6f28ccb097e37722bacce704fa331a21ecdcf04fa39c2042c0210bbe02140178261044216242d581710182135c2e983ab0c4a09d61518eb503d6026c1848274810b177c124802104c618943238edd0042100c14680850c5e168c31e8575087a197a31ecce7051232fa2bac63d0aea007c6a34085806a0212323c6470c49197e6a984bf1a8d193e13c82851a16347465c84bf1a2d191e0108851075216ac110800f001a00842f38ed90ab2181c31186210c0204e40f285018a023c1231ec0410aea01ac8738e6e8bbf177c42a462f850e0a146608d671a1e12fc6ad45df80f2) (q (ReplayFast.packedGroup 6 0xa9c11a454198963d5c0a242358aa207c411a81070c4616ac44e847120da1e7c2d9860703e6178c886807f0442003c2a045b380421bc437a85c509a636645bf45519fc208d2254c73b0c0a3a9a1e9cbcb063a0cd459e41d39312259c0e989628737088c4a9824712ba12721acc59f0b36386215ac02110b509de321873b142d08d603f80211b7a38d41418d2a834716cc2dd85b907fa369a09dc0210345030e03a806f1cae02943a3407f80fe41cc061407f818609dc03f82b5020e188c44e85e71f5a04ec73b806d21fe0cfc1cc8605055901fe06182770bce097c79088c500fe214c19f823507360c4203fc5e71f5a188c310810300fe0cfa13bc02104ee041c131845d08e211b4239879f1d8233cc4ba8b85170e0dec5ae42779fc2030e13b80c3056b035408b833e818709dc1ac88db012e035408b803501862bf415a435984ee035408b86151e423c2c87f85c286132e842bf8b6884ef09dc8718589102d09de8268277067e098412d826f110e450213bc62908e6028c13b885500421e7c18482631d820a221abcb5d149a2e12184c45d06ce00843f28df9148a2ecc5218b70857f0d5c41c42899bf22acc8b04171855a0c32068c2ad062101c6038885881770004036409186ca1b14254407b8ed23c52024c09106110086068811b06b20344010828900f6177c84b802b01763c0c024893880f701ec39d85df0c4e05c42e9819c84f739cc352407b8512034403d827b04c200bc6aa85c907a61544432427b81a200bc2e485ab1aaa0984144807b10ca31a4355827b057d0a260688289054f3f8446d428986b2177c3cf807b0bda0a2415345ed81a2177c3148075137a135411042899ab20a247498eb08bbf3f8406845d580ea1726130865c8afb395c0e245658b921a9c34482468aa31b44144857c827717bc09d4049901a012226cc12107e912ce365915a84f71a646f0827b1ac50f5600084d083eb169c0fa867686b30d6403d862486b30d6442a43ab812a030a1acc0d100f2420a181c175203109ce099860f0e3208741108263001600345e9827307550ac61ca8817073e162c26c42859dba109213ac60f05090216009808480ff01fc73b813b007e0c0c0364271801210020cfc12f033d04ee1ac8270824739cc19f40d180f6189403d82b1041a035c068862908e209d487f8edd024608742c380530ba9048e06886291dba11c403d812319e60a9a091c275221a034484b82b1110e04ec314847308e2117410680d700f600841b38ec10246113c1fe82630aa2414c2e383130a260f542fa8f2505ef2dcc585896b09662dc213ac0d1212e18a4158820d00f6008405b80b90352040440b882919e2161c0b8813f20a61592068c2b100f600848398107221a22740f890ff0c46034481085ab05ee09d410e82210c0e0de400785e30a8343a42a083f48bab33cc50341f183be07c4082404180822c0a158c0210562170c0b8819d0732174e1ec81328563174c886802100f6227483685ab01fa0884006800f20420e641c982b10c060ab409c45d3804241cc40885c38c4e1cec1cc45958b2a1092137c26f04e200342c4822082473ed40d281228b2b337c79945858ab20d64159457d9ac61a646b2414584c616ac648408b811605142c6801701c515d62ba82210016003c86283fc8aeb161c2c587d507f9156600580131fc608822a8c20d0389150618382ff04c5140601c859487ab1b941ea4101820203e401f44e38c061cec30286e309a30ab4036407b80f63d5c27143ab872a0b141cf414780a20912091c587006d01ee26883ab1e821cfc3878615024601ec28084d11432048c26883ab0c5211c40a3407b8c2a0ea40108f0b005e18641518f2103ba01ea280c2a303d63fb2268c4d109c7048c51c855089a313441d58f410e76008406a90ff07311346091882889470cf48a443ab8246155c1a8c605043901a655c8068829f033412241238042048c0a78f410e760e520a7c123029e396c010839507260bde37a827583ba079485d4123829e214411b8e5b03ca18541d482750e763afc7a081231a6509d60a784e306a2053c42882331cb607947a0870d06ca0fa43a1861520a6088c7ab83ab067e3b7425182f704e9128e7a0870f029e214411b8e5b03d6139c6e28424885b2c3c251896e86a3053c4288233046e396c0f285ab06a20d94110800f215e0b321a8c5e306131b142cb414f86121cec7a086050f7e053a1a7cfbd0d1e165a184c14f0c2a0084017825d04c20d4475a860103d60e54184802f0442098484642978a2e1eca136c46316cd08d6387873f119d053e010814f04d905660bc8158829f1cec7a085ab0bce18541d486e300da39cc15686f10dea01fc8368fdb1dba088419f800b001a003c1318ed9046e0a5c1c8861d046a071c7de814f09a20d3c279842c869f32d4679834e885b11c4109426d804209b41a8c6150752414c39f85ab0bce39cc0368359072909b62ac80210aae3d043a18edd07320e541a8826d085a098c7fe8223052e2bf415a84a504e90ad617b90fe84eb2bf413a82b485ef001c40b42b595fa00841b382f7056a03b428042f7920a22a42a088f5120e0bdc47745598c2a15642ab90528ab300841ca826d06a218542798367085a098c11182330aae18a442a845d0ab20ad459a896b16e246445b74559922a22ac47b8def11e1) (ReplayFast.packedGroup 6 0x175c52680670811035e00e86290c5a006406b40e597fa007418d80e481b309241d6862880e33f5400e80710b8609241a1831b094e036422e8245055604647908e6504ae3c2c67040d984920834253808100e200742e1831b22360914155811901aa444406c88db0211129e12480710686007418d847101c90f06238824910aa0eb62d584b481cb092400384b480e33f5439f8071003a0c6c12480e508ba11c412283ad055604647a080d99896036208cca47146e24cc51e80670fbd03661068f5701aa3c8406c8e5502323b62122c31b127e2934549820314da2b1c03381531f19039639f820d003a0c6c12484a3010200743168f4d0c52006427080d787820f2a040c87d1262020406b40719faa129c124801d063608342fa912d08ba17bc03885ff01ca3c8427f8244894f3f5400e831b094e1174238912d0c32110a253c249067a129a30cc94714da2b1c033815322fd17be00e831b0f9e1f1c3bf85ee86370cc418d89368bff09241a18df88beb00744a38ac514da37bc11182251e42291a2f7c93f15262b5453244a384921cfc23884a30c5917b63e085df87be30ca2ecc9ab070e2b22270ca99147a298c54a8507044a138213cc6c104f1175e2e485b3066229322eaca4d158916b62d6894688bf251c49e894108be29322e9c7190df91746102812c8b93377c56345c38e6a1cc456445b392960e1c48d456182aa15822d6c20b0e6e2514499893d025a25022b0c16f088a1df22a8c38106fe26b22a0c6090c5914065478ab122862b121d9c73507651386369829289ab294452e91971331134649e8a9d15320e344d040e5947e2a0c5548a6501ca24fa066c9530199110e540912d153110568938a8f14a22a44542845f0ac1103649d806713e9102e29685ac88132d3c53644059e5608621a4c2030bb1008e49f8a8315462aa41018348803b00740118f6e85330fbc1f8829887fb079c20243e383c6029467843d38b4e19ba1b5c36b070626ca029c5e518be014c042803e80a706247b2403780a600dc0d481048737169c5f8839a80231cfc1de80110b4e1a9a1c4c73f07110b3616690fa87370e6c10f4389877a1b64008436196d2290c5d042b9804237e215ace9d0eb23a142058e9085171a3c2e642898c2a2b2a00ec01d0c5109ce36a86f88347094c2dd8ee7185903961128dee80d70fc400d405b96461de4585401d80b60074344873f004608742d786a4803b008c414805b0d2a11c42368023004203943d482730512087410d85870b3216bc005801d007209141fe8f211fca04ec15a885714ea068c2e8882d0c6e1f6403582531b4a369c15c8d6a851309cc01187a907a509ce02d873f0046417488e8626847b0864760900a845b382466784151c05016e02d846d00461ea42388021043a086c2c3800b07fa0d14144418b845a00845348d1480b7046c011c05b20e6008c314405b8046041c7f086288047008c11e847100b603fc839879f00420a2a02dc05b0e7e11c42368023047a062c2d582731fc207c4110800b07fa0acc1fd8c4b0dbe3982139c023047a016c0c585ab0c421cfc238879f04e64434679838884e7008c11e805b1fc2062e39f8ce5045a189c7a083e3081a003400b818b06c2355411081670b16110a02dc05b0b56205c13943d380423662139c27308e21e7c0108d9900b616ac310862304e611c4011823d221a0e261c4822120da2c2476a8f0106d90e2688685ab047a008c83682210cbe00341b69021021a035479082370c390c1611d80b080b709cc238879f047a008c010805b060a0a2e6728d9905150c16238846d0ff608f4116855907fa161c2c7878680b709cc238879f047a008c02d8ce519e60a2e85c8b0904f31cec37c405b84e611c43cf846d047a09240108887071233cc13c828b04b6016c0d1830485171e7c145838980420e22145c021051632ec6908d2708124582145c021051637fc537916084e711b41398fe107a51276010837687a7097407f806f08e21e7c236823d049200841bb827903460c141c4cd2505163862182c021056313846954279804234bc1458e3c84e713543df423d80460084702423587a625ec4b0831f12d103f61be83890716275207cca4b164902c63018605018a1342011c3051dda0c14011873f047a0cec12d8f21016241b42d5862101fa0e6c110800d001e08d481083f521f502c60118305047a096c790833b08e21e7c236873f0d2a092484b8ce520a62bfc13983950732060c1068037016203e48e781010e4e0ac2058c02119e60e6410683950306039444390ff0fc20ad442b839f14ea0d642eb80b107d214044168dc10c6e2c0c7938d2484e7183c39f8aff209a09e211ec73f04c6088c4a982730b5618841cd806d027a39cc3f8823c87371b8c2f18606847b098c39f839b002608f48108e7b0a8109ce39f90531e822bfc0b3860f0b5e1b5413943058baa008a153c3cf093908d637881c18c0601fa0adc1f30aa501fe39f860504f5010636a911c804708d4403823520e601fc11a80352276425c080804119ca008c19f815b0561008e15384710f3e11b407282490042098c7608cf31c66335470980231c3d010611a803500fe0a9c89d9097020211c43cf90b901ca0924010873b0c4e205c3fb8599038201a4182825b157a36ac7198cd50082384a182cf5704c60e4c1828ebe854f))) (q (q (ReplayFast.packedGroup 6 0x1cec01e825f10aa01fc08382eb177218b47ed90231d8e00641b280b7072601a4541819b14aa24fc4d1812f1ae902de01b803d00fe3dc40808ec704be0bac42a81070446254c43f83cf0e7618b4254848f016d040601b803d04be21540838bb90be601fc763833f0466408c87d835f003a24fc0808a5b151a080c122410195522a0c102818914aa12dc555407f806e2ee412f887f05d6041c11189530e7e09a419d82a6807b00dc1a2873f04d218b431486111596090c44e40379e420c4c00e803d00fe0e9c080873b04a20cec7768edd08ba11b42388473006e21ec0d5822b03fe291c5628a8d155e2a6439a83b919e617b43e541ab8e760e9c31086050c0641cc0588221055a221c2c8800f02720a5201bceed08e611c4236845d1dba1cec00e828719ca41343138611006e33cc0f88a98806f083401b82d10dfa06ac8864287a0e641b48868e0a83e3007449e8a9b1502110c1bd836703e208aa128c071003a041422e847313fa27bc18989f5068a44b4526868906d2006409c89f2820b1cec31484a90c5a0d14330911c820300f4189801d02023bb422e8473010a2a9c1128160820301fc01e8f2106260074776845d08e62a9c0b08a8306ce07c46728eed08ba08341d38313003a2934115818903063d6c761855905fa0b0c08081050cbe00e46e1418994e629741b78a4e82c344b4541407f867e00f4790816103121cec03f825102c200f477681278e761884093407f9dda11c43cf847308da117439d8313003a0d9c1c9807f074a414c2218cf319f215d42c2800b050e3afa0c4c1610e7600f419f818903e2094684b8ce5209a2bfc067827283e341cc836865e83133bb4238879f08ba37343de820d0e760c4c00e8367088601fc84b8aff04a101fe3108603073601fa0b0c161007a06240f8833e850f07640f183ab221907c6238879f08e60c4c00e873f073207c41158323010a08b4112c55123862a420f8c3990e7e11c43cf847308da1174189801d0b5641cc303822103e244342f385e303e6002c1b186b719e60a1a0c4c16108e6089401e846d08e20cfc00e8ac7153208343cf873f151a062452d8381212e2bfc115822d04a300dc6794225807a058422e833f003a0c4c39f8189045607fe5268a828313439462585ab20e641b42cb82210cbe179c2f1800f059905863148555007b0c4c00e803d03ee076c1088103041a18a41de85f3031207fc18881610e76181430184a90c5a0d1421882c50c2601e488d83c907960a1a0b0c05d062600740428245044a05841554245951a2b1418d8ac682c3170c568831b02c10626314805d062600740c4873b0c0a18b419e80190c2601d403c911b07b60f2c19942259276252c8cb891a8313098431490e507120d0a095c25111be091403a806f00ba40a47e28151025600fc1128c0d11ae062404284d114e63dfc20a431b870212da128ca9b151e2c9456483810a01091649e8941127624d44a5912b128d00f601e8261068a07fe19d8320807b00f419f41e183c2054c5368a61117629c20f0c16f0efe1f1c0f0817f94c22a3c0bf8a8c83c3170c8be831b0769059649e8a9b20522a6201ec251007a1844307832100f211742398245003a01e44388019062601741bb8332807b3c84190807904a21174239873f01f603fc236905316a600f4093c6050c06030e00080b880a739cc710403d807a014a042c4d514b5014e00e805d127e2a9c52a8aab03fe268a01ec32100de414c03a8e890e7e312c8728001007e13640298085007a14cc25983951d9100f6831803c810b40842f3822f010900f603780751d12030c33c81e1007a049c1cd84ce80a701bc03a8e89007e1cfc57b86a51e9e1c5c029816503c2044c29f857c866724f45318a990fd62a02128c251067d0c8e4d08a9d1532465c5404251864201e41284321803a01c44fc431b8b922a32072ca99149a2a0206cc615048102e6739827b0dbe01b205bc0b70172006a038c3c100e20c6c06c407181ca176c0388249064241347f68829110d0c861248f6e863711b476080e500e200745548a930b9e402c7518a9f07c22a8a18cc35503910aae548838d133d0a1e1b68442820b041401f80b91d11094639f801d0c5a0f2400c861307962a4a122c40b223908961cc8339072904666798a9281cb01c434482491fce324a038c0e500e2007408c819d07823c64124893b14c22a045478a8d081a173c1284119849203941918071003a0f041248a8106862a3c2e78dfc81cb0394239847108ba01c4124801d127629845408a8d0642054c2068ad51f2e1df438187af05f2088c1128f211475039639f84a300e218b4309801d01ae2a02038c0e501b211c4239845d04920d0c038801d063604641a885e0823329346fe8ac50b9e2a62072cbfd01ca11cc238845d00e21cec00e82450556178408c86050c060ea4790855305510916072847308ba007418d8a4d154d046618d81190e6e291a084d11b1bed01c600e831b00e209142e1828708ba11b4238847310f60eb40848569225a204c2d985d906322992143cfd5048a01c400e83ad08120ccc143862886670aac1248a0f14920ccc4cb4409803a09141248343063637e21d6c24500e200742e485f4848b01c400e873f01ca1174236847108e6042400c8245050e189a122c2ab0636092450787310231042618d845f1526) (ReplayFast.packedGroup 6 0x28440f08df883e31cc46c641e180420ada0e9c6a103e614b20d5cab711aa118c556419f83b6070a0cdc19f033503f607e8224833f0df41b540af8c0602ba0c4c61104e905fe39a869c82eb14cc246416f804208aa039c07700e6006a0b3c021076d033611180cc82cb07e43c6415f8bca40420adc5dd0b8105460c18fee828b20d4805412d84a6455200cc021003104ae47b826d16dd049650e892f0652285208ccb7116e619545b441139d1e3a542578d908007000c418410988ca17da083cb1517122e1c4eb8975170607e40cf4105866e125450941039bc633f47598e951b6a2b0c71b410191be218a07fd12705ed03ee069800681cf0cbc5bb40b786560ca44c640b183a6261a047c0e7085901e6092803e80eb00040ba407198da139a037c20512d5010639d8aff0c4e183c02040378ab600da026c11303dd00de45185210a4627a200ec0fb003a00dc1ad9112806f013439d8037003a01bc190807108da11c403a822b1bf101d61d3873b0c0a180c31080b1055a030c1318c0120be1732038c037064201bc026873b003a18b431483bd095200640af855500f201d449f80b7058e3bd434b853b1ec644646b9406f81f6013401b8071003a023c081845d08e211cc080806f0ff603fa037c0fb009a023c081847308e200dc00e807108ba0404037908701fd0396302873b1a6603147de406f81f60134047810308e20074038803708e61174080846d0e76098c3cf805d00de04140728621020e080c0848119148e29b4557880102a62afc0b7828b0efa0f7c3d341198e6e3eac7cb87df101e29ac51b8a670fce177c1454109a20a03fa083c01d127d040e39d80371fb618b431486111fc20512047c0fb009a00dc038801d13ea24944ff89f10406054c33f808f08ba11b423884730202040c4fd89fd22fa088c27d913f081e3c8440787a713d9023e00e807113ea080c39a873b0c5a00644f783b9011e1f1a07dc01d00e200dc02689f901ab041c07d80d5007903ee39d909701f5041e39d862d08fa18a207dd04d15fe059c06786d481ab088c4a9873b0c0a180c23d82a8816f18b400c8613021101360268f2100e2007405b80d5129208cc58940d5809a3c84038801d01aa08cc4fc40d5816e0354026901f006e01c400e80fb08ba1fec07f8100820724944ff89fd232227c2080c9f7127a046454c40ff9cca396400388dd081e431c67040fb809a00dc31487f1020d035602688550fe2181c01b8006816f013439f8615006e189c3f88476810b04cc036404d816e007404280d508da11c42398ec101fe056c026879f01f605446798a8081f703540428471006e0074236879f1d822374549404d803a02dc06a845d08da11c423980851d8203fc0ad804d0446254c03888db020603ec4fc812d025503fe05b80d508e202142368ec108e6117401b8071003a27e407f879f02021e7c0b28cf3153105963cf8cf302332a6c7f88a62820333cc49e40ff803a01c406a845d08e602dc4fc80850446254c02e81050b860402026c0b701aa11c4042846d1d8211cc00e804d0f3e0462026cc4b1d82088c4a9804d1ef6091c07f815b025b05945468a81152228ec54282050e5e04b48bb41658b86080c19a900b02fd056e49d900b0b5903fe07d80ff0206117409540d58c52155406a825d0109054619a84da820f001c30340d58c52021406a81071896090a06ac629010a312c7bd4085816e00dc00e80d50c5226f442a904d08ba11cc1908263005e1e7c02e806f010a300418783fb02a235540ad822b0e5605940c4893b151a2a0451d8a850ba22a220c4c5ad075e0cd40bf416591ba05920bfca9b14922b14558812d1581056e1bb8a4b1535021606a8629006e11744de88550642098c037805d0f3e02dc2399097003a252404280e50e560404082412b82562a9a082c17f1275040602e845d129203ec081893f0406078472b803f02a23e5c55340e599ca425c11582b317ed035601b803d01a9035e8728ea681ab17cc05b8071003a27d44928a0113fe080c18d89ee816f00dc33180d5064202dc11189530e7e00dc62580d704721a240ad856481af091c026814481ab00dc31490e5002102de01b832104c63f843df85af02cd021649e8a81153a298c54c8731063a1f7a01ecfe104c500de05b803d08e2021439d80370642097c2368ec108e61174189801d045629f407240b7807a02dc04280370642188419f80c38e76088c4a9830481730d3c03640b7806e021439d822312a602dc826905315fe033c02040b7807a00dc042873b0446254c31086050c0602e2042c321010a035408b833f006e0c8430a825f007a11b42388ec1003a414c54987f10185021601b832104be00f423684711d8211cc22e8313003a02dc17d8a93154e05841b380d714fa08ac0428ec31099035e00e8321016e00f42368471152600dc180825f1d82088c4a9862303e6030e2a18cf2816f0cfc01b832104be00f423684711d82007439f8a93016e08ac53e40b7803a00f4238832115260cec01b8c4b048e00dc190803d08e2002c774825f08da3b046794085844a0212040c60500ff1cec06140698e7e2bfa01ec03704b600f4038801d00fe27f40348105140101fe00e807113ee08443a1808101ad01a600e8071007a27dc4fa89250626465c4c7820d010227ec6f39144807b00dc7b8801d0202)) (q (ReplayFast.packedGroup 6 0xacc340839f1d8e016e02d83e303da38cc2dd8daa840b0c4c02d83e30409120e234826104b10406001839b09a6144c23785330201016e02d88ec820303f407f8b2313ca2ecc5b7810113090ff6341805512dd0f66397856884b310943af850304b23d1a1cdd04d192501c600b848900e1079e010861a83bf0f6425441b78e7e14120a5c0c1036e120a001c003028b09847b740e984663f0202ac20909e9000e02a80030852188407480818c060202074c73f1e52312c87280e915ee3d3a029cbf30295000e00186030c0a014a001c1890e7e3ca462580e91cc208bc2d381d30736179c0f381df20da205c00140e9884a10042d58c8480ab134439d86030c0a3ca421484250c42125428e81450c0a08840068c5f001e002c40b906d0e7610042c885c702720d2c16783fd0cea125c115800100aa03a458e43fd8fea20941fe82168a3b109439d8c2b0a391256214862109a21cec3028603092914762128503211202e2253c2930b7e242a1fac4a707e91346214862308d210946258f6f0b56096c303822100161004268833e8a2b00843c44415818200cc20a45118d660d120a3ce5b028e0a7a286c5a721ca19c2282c2f50c5914064dd89bf08c622ca268c4d104310e5e44d891c86a70d4c1cb42a18e3e0a8227fc525122d052e019814a83eb033412341c3800207d2001c1c3000513ee77b8f4681e3081c7b080f089d33f5c48943cf85be2c920f6ccd51c6e38cc70983cf0cae07b202dc7e91416016a0c0c487030111ee301847a871b17e41c643198e1a0c620cbc19714e50bde39882f6853717ac14d40ff81a603fa008c0110c510f2e20183ca89c3169c75443198e320c62139c73904e512a6254862888770c745a7441188762da21c5c3a508210dc62db8262832f0df41b8838b16a9006e0a181410035064e0cb819289b724ec526894689b30f5c694429b853639da1b7cb2716160dbc582442d8e1e10b216fc2df09b10b966f88e0105b637a2171ce691c960b946c442df85c6360416f8e0c85c70b841718d7489b337c470082e51ae513562a589ce8303060405244d1874e0bfc0f940518f4a2c1c02844c388fe185c77544bf890e116a075ccc51a2203ac6dd4197832e32a225bc8831cd912d60078ea4896711fc22c44af8cfe054c8ba44a7874a0b22251c04f083e113a24ac6e1092907a60f4908687f700040f941e99c5e07a214ec88901ba03841fd41e9853a3b042c39162833300040f44197832e0664683449f9256134a24ac3d5067d05160a2833e8207000402a40e9820603a424a82e505ba390a24acd8305b6363a081cd871c0903a66b28cfd01d2040a249c4d30992047c632448f9ece17f2246ce2f18b62c1a12cc5910ebe0962245cd3d1c56127c709429d9c5e3b0441f8d7105390fe601c8fe88007000c4a98a35186a0fe42d140d18f56034419f448783ca07740e142418a9a0a8211fc27b067d000e1d2800280a321dc11f824100a2116a23fc0db1db50dce58589cf06e62d22145c617051511f63878c8c88e72b94831428b87e60a2a238c1b3034e00fa236c219085e3bda22fc00d20dd110e8068b4d0c963d6a21dcb6f0a2a2db220bc51d209508ae5e0822b0956105a115c22b1d2910de38787170e3e02e2217c8fb1f52213a216c7170e3e1c8c05c441789423a3220ac1af0905104e00e8407880e18a2208c60308fd103e3618510881b06fc78b43b79bfe0edc6f94409945e20dc51644079f7e11d21ebc3d7150615fc55343d7880e15fc1eb4407922602b44f24037806e149c5da43f997b230d40748bf88137002401f809b00350cae4c6896d0656256a1f1c02110e90abe47f8b5d055e2b721edc1390c1e184425f43d78c9223da1e7cb73149a2ed21e4c0211afe35b41418d008783098c0ff43b7999a34840ad8db6876b233452688d8875f10cc00d43ad83d60f8a1d5c1dd165607121c7c5050dbe085c699438d9eb63ea467b41d183a22a9a1c4c58b04410dae1e8857b09d10da64be8c33129d0d7e332866d0b2d0d6e0e3849286a712cc2a243518c2a3ad21a7c487099d0d0e0318108821b28840868efc85d716a41754339a29213ca19bc9df015a2432191cec10645015e02b845a8667007423a432d9bf232946bd40ed81da274c6fb4327855a0c3a191cc0107f23a2c2e3830e86431bc4303431b91160c6c67d841119d90c6e20b84131d210c1600e80c085330a6478643018042292a17bc021165907fe17b81fe85f7032c21742f79fce02ca175c4c307ad01e603c82ce85a32e245ae838713ad03f607e8b0b13720e1c59342c785fa0d4c01f42c3871e2aec543838713490ade37386df07a9067e0f1819e856706e40d6803e85571b0c28641a9836a06a401f42a98b0e3d0a090cd751c1a0b746f54079824201e2043c08702950a9e3a08ad8852b1a24352426984d20a52129c25308690a564ac833116150a1e129843a84fb19cc71b42758e721a9a097c977162e04bc4ec4269865a0c9c4b542538bd209f20a7c5c509fa3702012c0250052009c680413d827a053a08ec11d12bd09461d3868903e5074e35181d2832739d46af81931b2509166b081931b2d090e7178efd160d08e67068d750962380a115c49f1d5508962458436842338dc70984ab1c6108367568e8f080e3a82012cd25004a35da102ce051c6e0b946bd41ff803a) (ReplayFast.packedGroup 6 0x48c15780530a7a14dc0de90730e7600740dd862d0862184c16b88ad1bb234a20ddc0530dea181429b86e10dde06f439d801d049d048e18980530a7a14dc28981bd20e6007409186210c26006445684d88247014c29b86e10dea1bbc0de86050e760074127862c80a706ec0de907304920b741708053024641b40e541238e76181430186e30de20f5411f40538376014c1d383a50e3a0cfc1c9843e80a71cec1249073037a0b74170862d003a0b94302860300a6138c15b83e680a71cec1249073037a0b74170862d003a0b943028053071e0bf41f34053849241cc0de82dd05c218140dd86030246014a17ec6f109250b9639d824920e606f416e82e10c5a11740dd83130c0a180c23582fd05c9014e30286030e7604e41c985cd00a50bf67ae80211346007454988d1127e2a7c766806301961584551842d06d60f8a172c73b049241cc0de82dd05c200747ae82fd096a00b4172800109a60e3c1bb42fda0da3664172cdd9162a25d477289d685c30074310861300320f2c1708f3511590b867088d291c4e12046d442dd84b606ee30281bb1f6a1fd20ddc6030e7606ec1af80cd00790b5e316861307950abe7399046837b3b740de86050f7d06f639d8f29000610a421283c106e218842e5908901c906ee83684d2835f007400441938d16124205ec193134502560f281dd0389014e1af845680673ccc1854009894a3ed441487dd0012098405980fa80131f7483980bd037a06ec37f81af1f6a161c4148edd000200cc20a80bf05ae096c04a913306ba014c26482af001236ba16bcfb5000e1f7405980d2855f33cc2128923055e3812169cdeb1c1a0b5c6f8429d85ca0b4c1708e44853735ec2568e30832f065c1b741a7834e2c8a121cded1aee0b7470d419b840e0ec43e5877501e6032c5cd8b970a2e2e520c7c45305361152086c70f05fe0fd204ac095012e0bf4221409b83360dca045c3a90c061814310836b086e0a743118e2f1f82026c12c8243046e063c08683911a661bd4322808a856b0ad4882831a88af0cac37d86068657178c26b40eb96b22a5c4818adf04ce0084075407d809e107403e4287817204720f7c287002e07ba094c1290c4d039e3d08c32816f0cac22b80b701cd115e592833516191116164901480e304a480a406b80e201aa1ffc70f179d00a67348e531cbe00a46c443fd921a11945d043f180c6230a00ac00f002a2fcc2f843e9898e13da1f3c4750c26189c12786e10925093e23a86130df614c437c8603000208847da800f049e133a02bc1eb00ad0f5e1338b04846b08d424e894885e3110449c40298052169431c4125824a0bc21e1c01d00110e6e6fd8d731a4237cc6f487e31c010e363a1857087132074199436b87521cec0368139018a08dc77143538d123fe20eac72f140a07547c9416b82a60c5c0b5434f88d620aa118c05d07be08c218cc2030cfa0cd438a42f188ce0fac4308fd308b109a610080630e6a0cd47168e508417032c42f84450edd049623383eb0e22123a085c269024901be037810b16dd01be105806e85970c741948af885931c442e942b3803a230a150cef709ce0a8484342718a5612146c585710e2e3e7212cc457160e11a414e424f838e02e424d42458c42039210ccdd91a55085e48c87811911027e62590e5013e2142109c06309b506560ca8d09048906566c78d4f032a39e2102cb971f6e2baa0f6c5d5151d06ce5508aa50a362aaa0d8ca831e4a2a9a0d3cf551615069612d882882531c4438c86f8823b085c1ff410196be15fc5c540a185920b2c0078388813b028421c409b853a123204cce3b01323a642d08e968133166c2ce8e9a811741245e340558d06015202dc68307fa080447c40098006002439d810119ca1be437b84bd037e14dc001839b0a220cfc109858d1e520e9c77b8f410c4e022c03b83c28013000c28886290202026c5ee811d01320e6c826833f05fa0e640d281bf036200fc264800900e6093c04e83e6801302640018101013604741cc81bf03620e6c19f82fd17ba069401f851103da3b1c314846f08ba092418c8313084a002400d809d00b5026e00186290202026423784690252127c264800307360cfc1a281a70732050c0d281b104c2413467283a7084a096426f809b21f5069e0018ce50202026423784690252124c7b685f921f504a625e81bf06a617e436340998132000c31440998006144467281a7099202641f48129109e0924234846f08ba04041898261092607b41c6805b9eda016a04cc00307360cfc28881a708d204040018ce5209a1324130849304b600e410c831104b23b2404c8cf0834f0404102811d0a22069c39f911d052a0fd20d3c33f097a3bdc5ee846904c210947da90ab0b0e069c0d98270840b144408084bd08d2000c1cd904d067e09847da825b084a161c27d41ed9656045a0adccd71c723854696815b1b7d0406001862900060e6c26981010a7a030439d88cb0d9a144c267846f08ba0c4c201833f068a0e9c124904d02de189c0678483004a18441a7859707ae16646988d2506d634ba080c4cf09a604040f6800307360cfc1a283a7209a120c0b18035029507b6269846f02021514001839b099e11a419f834519ca413424181632016093c1f881ed0c2a403c1198117053e0bc424341ed868a092419f83a70a8a11741898205072a)))) (q (q (q (ReplayFast.packedGroup 6 0xc340b8868d0bca05620c3c0571bf10566604849a8097100c57e804a8253013c13140c58e7603148368626818b41b43fb40298c2a00a416a802900ae04a439d8159050e18b422e80d515fa3d74302860300a6061c1118237018a165c37d81b306ce3b3c72f8e631cd21044250912d0579056636090f0825300a402b82871ff208cc78b847d0722061a014c73b050e185429e853500ae04a4370819901aa181430180b9055a09340ac853d00ae1b340c8906d219e00a2094c12902b31bd480e413b82b21712075c73b01d5015e39d805720e603ae038916d0c4d015e075845d0e760a1c0e0805700e2189c80e836700321fdc29e831704de04ea02bc73b1dba00747ae800300a6188423a8057053e0cfa075c73b1dba0a1c13081c105c600747ae86290c5a3f6c16590730b56000c029861314f20884456800d1c5235e4708902109623f1c075413b8a263b7417183131eba069c18481b11b8204ec1e482fd0962090a0e0c1c100810c5e3609134862310341ff42e3a0da01c483681bf05ab1fdc80a428783fe0cf41a286890b0500a657e82e3005109c60118a55127e2a9c54183291499056617e8dc08227044c16a81591b2d064e1fe8b7e81f708fc2f28271000602cc07d860682db179430286f50de218b400c86130c2204cc21a8869013a11cc89e819302da0034009850507ba0f2c1ee8f9904222dfa138c5a70641094e301847680ff1cfc35083fb0b4e1984099807e846b0fec225418f84e21c3c386818e8203008c621408b804e1e7202bc3111ede180c302801d0c2602ec234808b039a02ec37d8f2300ae04047da819e820302ec02b80b9049a144c73983d51ef211741438449089a3aec1298f0317ce08d4679851502010a1e7ef800b00720a1c25f40578b6a00d402b814a8623181437090731f6a072a0b4c06301c61dc40b4430399b2055a17cc7430c4d0bb60118b7d16ba2e2447f8a9301961cc41c28f8085cf008c6cc41c3838609ea16dc73f1e510b2e0ce862c858f25fc160c32916390af64c58b451bde2eea0f7c7bb1775000600081ee80cf0004033428780020a1a122c00104890476000811c85470004163414b8002052a14fc00109c5094e0008470849b00041ad4079800201e20d4c001035108be0008252827b000409e404d80020132072c00101c9074e00081d28173000405c421780020c0a0f9c00108f5078600082ec839300041bc41c7800207220d9c001038d04fe000813e819f0004067403f800200fa0c7d01b090a2d2a0acc4ad069d038e1008f9a808b080c022408780024274071808680931c5c02440af92d6018450e406d803a22b2011c0010042063c5328023062600640f0824d003a23440ac8223046e2a0c10382170e7e326c057893f14aa17cc55581530e620e0482c87c70f8a1ec4411903905f20b04551867b0e0a0af40f9806d0dba29dc11786cb0365085e01082ca82b3008c0f0824d02b2085c39d8f4100a6433c0014217849a00840ac8019053e008c10b8aa91936179c2a1800282b3008400e88d11506081c0ac82a30597085c55442a3849a006414f85571935085e011818f20d105660008021152609347e08019053e17e415181e5018e2a7c0c78a650e763f6c10b8f4106661c5c2f386051eba332405c89a3154a0564551418f803209340f08233054607ac0c783110576008c010893f1506080c52a833b15520c4c10b8aab0702416432b87c70f5a0b9a10bc29f0e7604e41a58f40831f008c0f0824d003a0084468833b15522a0c39a893f04062954387869315461abc4ce8aa11556014c7a0402380320784126802306a6008c010893f03c209345328f1d1936117465986871546085c0c782230079085e010801d11a208041268e4101b62a0c54f8a93063a032c0318560831f008c12681e101aa32cc33d8021127e007446882011e3a11745558a6502a62a9c397856910261ec417c831714a9008e01081e1049a008c53280ef84663e841318fe12099008e0108aa9127e2a0c19a8735003a23440f0824d02a6085c5538ff119de11740e880ef152638bc0c78e0f07be008a10bc021127e054c554867f15060cd439a801d11a2080412680db1526018c10b8e3f22ea0b6c52a41fd83fa25aa13cc959062a258a12bc2cb1d6d02c6058895883c300740f0424d803a0f8a10ac20118ed03361898cb281330334131404b813237f46d08e011be634846f48dff1b6e08542dd83bb004e0f4431a85dd0095092e124811b14f6093412b824b1b65093667d8a7b049a330a13bc27704f10d768438ef71e65063e35c80a3031d0d3e2558d9a866f1e7c67942d3866e2a8214ec29d05a5087e7668973072d0196124806480cf19d41e2821e80cb18fc032806711550b5608982d5095a3aba185cda30b3e0f320f7c4fd069a07ba17fc2651f51074600e81d085fb14f429a88fa85cb167c47242258b220892170c743069d043638f810c85bb11a47a840578e3e015a06dc61509e5016e06d8e1c80ab016c2ad8054810b088c4a9873b0109034687b80d0844b162c11241938b22064a15bc6d51c2d0abe3348e168503339439d86f70cca285a127cb890a2e2e0a11fc5a915e9084e10983b482132a0c5498a3f02122a9a0dec28104c501f67ae8dd8806300c403e41bb8182348a091c915115623dc578890e80a706f43cf86030c0a) (ReplayFast.packedGroup 6 0x4dc2f1813d02ab096c06241378102334439f85ab0385049e30a873f1e8202042ab412583ca0eaa087d00b1dee078447d8405039e08f207bc845182503c637380ba81b71cfc31381470bce14b413d40d787320b44011801d1bb206ea040c081008102ae0b88137123d02a61bb916080673c5420085c70065029e3a1846f01ae21ba047c0d30017029c0058593062611da005c0a70626002c2c784768017029c1898029016616ac33b8313014e16ac65986890216023c7ef87bf001603da047c313014e00446598689208602cc047845d015241cc4e281e503ba121c0e283670a26008c7aa8eb681530c4c3ee80b2814f0c4c33140a582ee099c383407382aa080403181988093007447b40458046049c02289e1009201cc4c9801d1172248403082011eea1dfc3e3808d139d01ce4e78049024e01144f0867d00e6279444980230e2a293422e86510ef2144c00e88b9137208a432c89e913be014c1814073939e24840938735009201144f0802304062bc41dc89d70f8e1dfc3ff8f750462412a024c12712420cbc4dc4045824e273c02283351241011602289d7009227944e78023077e007445c40498e86007445c804513ae049c4e78921004609a4230885d13b901160938023003a22e402289e5139e24841bd846313ba25344e1801d117201144f289cf024e008c490837b08c627741f584f70f8e1dfc22e81651075011600e81270046273c44d873512420cd41dc87c70efe059c024900b008a270a024c01d117204944ee80cb139e049c490833500461cd40b380f1014e15cc0ee81d911360ee43e186cf0f961f043e6839d10d621b41ef804902f6036c4d789a30c1a16fc30f8447015202ac111826504ce10ac0528073021e1dac4e1867f02a6089c03880990e9213e40be417b823601262b981db1e2607644d3846f0e86008c4e7801d1136049c39a8921066a0ee43e186cf0f8e1ec409289dd009222e20b3c57303b63c4c0ec89a708de1d0c01189cf003a226c093873512420cd41dc87c30d9e1f1c3d8812513ba22e402e804981b610a44d789a30c1a16fc30f822304ca099c4e4816719b216a40244167824e0d941b182bb1912270c77b876b07320b1425c818d0931049e093801d1172279c01189cf02f627740b38313077e0b6c4eb416782ce05ec4ee861320a6279a0b3c127139e1cdc00e88b9033e275c81d881b0f9a008c2328a430136279c1c589e902ce268a0cfc17b13ba184c4e7812713ce008c16e84690be6268c12989e921ca312c1c2829719662ce44f187170a263ffc1e380b282f7273c4f3817b033e17ec4e183151371067e00e88b9024e118c4e7818b804629320bdc01d1172032c0938463139e1cdc4c98d1f1241049e4f389e5003a22e40bd89d71c822774230892100c6032c09389e9139e248401187311ca20c4c0c5419988c2082a093c199024e01020ccc17b13ae0664309860f0c22447420582b483330204315417b88de077c00e88b908de3c744d780c91346273c4d3892104021d0401189e905ee05ec3e185470d9e06642a082908333268c132826713920e647d4418b863a0a9c4e141879d722fba0bdc17b13c2008c00e857308de269c3a188b903ee144c29589cf13c60e74398838518ce1ad47b587c30f8a17cc41187770ca218b464386090a9e279a0bdc01d134e22e44e785130a56319c398838513c61f1435a88230db619447a789e71de626e209bc131026e255a0b8c131026a26da0b2c05d084d052e0b290b92239025e04b830482770a6c70940978836007404b844108d204ec25280352172069411080bf0786161c0498401067e058c0d4846c812f06bc234841b083e04ec00e83c11e6605c40068093012e0c1472d835d210e137c78a814b035200a440184d3085d05c600e8035017d059639f817a82b30624313413f8e7e104a09dc13b027e11a435b83e4827f1cfc09d844f02f504ee00e84408253007409481bc82031d0c295822e81f30e5402490fa81d7119412740d5917213fc48940c5804637e205cc06d1c49012e1be82e8805300a402586ef0de21f740ac40b782020852050c10102c90266080875280e30404385405784d22a32025d0150c26012c01480570cda0a0202bc04b05920d9c0148f5d1efa433c6aa800d00ae21a460440578032003c36b87dd09160d82025c04b1eba3df401486f304e218540c585af04de09dc278404ba17200a60148057050e007404c85350a7a012c0df80a10042006428a873b01aa01c430286030dc200ec05c83d5051e252473e40a18142026402581bf0a7a015c1fc829c8143012c02b906d062209d407c404b80ae0a1c06a873b013214f429a8029003a3d7486780b700e203ac18b8627209a178420381ad037209bc308861316f6031409f80a10095031606283c1061e00bc1d640c584ba165205bc0990a7a0a1c867805701aa1cec01486f50dc216ac30190731fbe3f840cf800b04c607d41ea8171033a04ec16f8b1c81330b5401480b700ae0a1c06286eb0dc63f7c7f0800b0132091c1e040c5818a05662d58817039502de062802900ae0a1c16a85ab1dba056405b80190186180c14f8bc3064d05667e383912046072a05bc0c50b8a0b542d5802900ae41cc7ef81cb1d0e002c00786eb02b230e40cc82cf0b260c9c2b280b7030d06662e28c27016e0e6a0acc84f1e2a)) (q (ReplayFast.packedGroup 6 0x30455e82d31a5502f60e580bc823b026c08d801d0046063a079c6211c4901fe027811c80f32c74079845d00fe2dfc03c809b0c5101e65b48079001503ce0a58aa101e62da403f8b7f00463894014846f174a28245d040f3803a24340a58aa100fe2dfc011804505a607ec5b48b4707621f2c3ba80f301962e442348e2482970b1c5b4407f803a2434201807f032611847208b9080ff2da400582c1003a24345b4800b004609a45d180630806052c7208b91019601cc6028b9d174a0bbc7a7807f0081052e0118ba1149a00543bc4147820a031205cc7430171025e04b8428827300846df8d2d04fe381a090c203082e023205fcb39002a290a056d0052051024e19284ae80f30ca40624035819e1b0409c861104e500260cb8e04800f00740608023006a00740a380090052088485c90730b1633945f9910f017e090404980ad036a43ec1668079011e001a056d10b032e0b3c6dc81210159051e76e90b90e32051c30a91cf060a3d6c0148019006a0074004814b0436065c1248d8f1c123834701823921de37c48ae81a5045a0c2a0a3d073003a00643888305029644840da81470c5200742b88097080d051e00490b9224217148ae8a4b09a62e8a0a1c01d1405050634286ac824707e40fe411180460d5a075c46503a902d6011820481670a8427240b18042249a02dc587051500ae1fa83070169006e52c8d20802b0074058855b00da144c22e80150036064c291816680371afc3098fff00361994254401b8e761bdc0b686fa802b156c03680b10aba157c289845d01d611945c485250a4201145bf8111016600ac00a83df0626008c5ae83b90f8e1dfc3ff8f8316760c4c011800b07d23dd45c3833b00c9005622e806d030a184c22c805b03ba037c00d8014805711740368111030a184c0a0802b024611640ee8015802a071401a84b2805711740368111028206142c086130b0e00ac22c81dd01be071400a8035028500ae2c381111dba050465a83f7078205d402e81850b02008c0a1802b1d0e072c4d8836700162cec21d8b5c82870ebc26141418c2605040a1847f09663ddc09183f70866006a00ac1dd0029048e8408cb5078104460c28613022212147e8850b0e2e1c3421984eb00360fcc3618f91099903ae2ad845d00da035405889170a42243447f8613004633445dc8fd1024502c62ad80b101d6034e00e84e881630074069846501622442069cb83016314640b340ad959a0f5c52a409b9dba000a005c00b01a6042c2fd8176801725ac05689850e6e007445580230a0e1f2c2bb8a4d110211744be86131fb202b44c2896b0046141c3e58577003a22ac39b888112fa1de428987c7108e002c4c4902b1f1614840c2897f0b02051c328809b05ba261c058902d1301051e00580ad130a25ac0118779131214844bf8edd07860312058c5131f163fdc24290490161026e62584e0801702b44c2896b003a22ac0118975077e0c4c0a3801d115602b44c2897508ca25ac011903d1486206c3e6809b001626240cf83da80170e1c0058044828f007445580ad130a25d4232896b0046261c0698cda813725ac01189670136250c0148988815b02b4720897c815b3b7400e88ab019625ac0c389870e6a008c0d3897508de24fc0a38045015a0e0c6be805d0851051e237801d1156081c011881d15f63d742b7897f1306262428983850caa051a0d3c01d11561184065896b030e261c39a802305ce01740698e50830f06a43cf801d1156069c235897d08ba06a44ba818712d625640d6805d05cd06b606582070046217c602877313121f247ae83b106fe01120d3c1a703530204437418786260ce40c3819f8d1205da0c3c1a912ea0c4c17789810e8625ac3c9819f030e185464d80f10469061e4be83e1003a22ac2308023129e0da40c387ef00ba1e8c60b83c0833f25d476e8743033d06a623581a6830f0074455845d08d6159c0c3897c834f25d476e873f033f008c16b4109821205920ccc023094d00de01b88a2832b0654022418f80ca33520c6c8a5039601120bec02114bd05ee0118e3282ef3adc12b827882e3007439f8e41080d04de07e8399026d059e014804482cb007446841478e622d443bb413d80463892078c6df01e104de0118e04825f031412980d2824f02ac09740e181a6031206ec02f09d9025e04b842481b714ac0c740658c7e01941f8892e80f30a8c03c40b581760d540e340b3921e2e042328ba8814f00a40a440818102000c2d489a7014e14dc8674081810216ac0534081934e15cc107808109e6006452580b30dea14dc0a483ce8103169c053846f0e7a1bbc2b640759e6613741ae403b8e7e18547a08081007604dc2c785e704a221440a3825b016900ee06e803b0c2a0204668873f1e82036c0598cb300ea271434381dd0ea2038407e8399024e035c19984b705d60e32093c73f1e82007423b85e710a2286414240db81ba185439f8f410b56074c14a827b01b6179c12d885081bb1cfc7a086150102312a01dc61501ba1cfc7a085ab010209ec01d8c4b0a59037630a873f1e82163c2f3825110a2051c047815480771cfc7a090730c2a020409b858f0b12164c2f382510c3a049c01d800301b900ee01d83dd090e003c1fa80f8824f1cfc7a08615026e020405ac0b501650376047873f1e82185466881271cb6214471780dd0712) (ReplayFast.packedGroup 6 0xe6417f401580124132008c00919362b72002c009003a004439f84070012004464d873f000a080c17b87c30d9e1f2c01182e120862dfc59d8add16fa0c740a98fb703ae05f4132817316ae410c10182f70f8e1eb41c286cd00462c541a481350cb62e0402586871e920aec297815d06ea0242008c00522c2080c17b87c7108e0e145c38b3b0cfe471c5bf881d00320442002c203000a0bdc3e186cf070a1b3400480110e860b847a08b7d02fa2b72002c5fb22c20e143668009003a008c44a889711fe2d5c5c3800503062e040b18b1500221d0c170820f103a3d0401f8b7f0ce614e4007843c8023008c5c2801500210016101808d0f8e211c3ff877f0f9a3dd40308004809b002480a402f80462ecc0178912807b002433140319f8202aa017c9b50e11006e5fb801a804f00c4004801d209a3c0c01780270b6239ac25a835100ba002c08482bf057100c6013802d801204fa013c021004e11bc3cf402788de1d0c0048027209a189c65984a3033a02a2013c46f08d611743a18009003a41343138cb3094623740118df51be637fc6fe802704920b9441687d901160bc469040278046007402e8289049628c45138a1b1b0a2302010c0090c510066011809c8007000c796400f88be021a004c003001211740078edd0845000e004845d001e007400180210c263e24316873b047e008c05880c100310086010800908ba0ef43a183fb00060074097854300463dcc060800f003100860368008803734846f98027017900661bb82188013000c09780088023008c5c28b5d14a6290a004c0110c26003c004845b01be2c1c09e8623000600c465981410d12091c01e81fe801304f431180030bca007423b80110c26085c00d846900322d4c004846b001e023c78184b5005a16f40af80370419006e008813d08d2008c2f2800308ee188c309821714962e1a00cc0110bca04f40018477001211a4007879f013500467f0800f0022100c19b40119dba008c09e8003000e0f0400e801900220cca00cc00f08490046549801105da376404782b8802311bc00e800300fa094c0f9801b170d003e00780030042312c0088f3300321002008c011001e11a41f681b70063000c07040218022008439d8eef00421cec007801100063ccc316841f0781008600780030c260bd47998019809e0f02007c0110102003c00e800314460fbc1f580190c0a180c0728245086203cc01481d1025638141be83830a0100660018a2321ca00641e980210022020401b8549003a0304872800f0b56433c30385e50062044c115803900e100c600e82d305863542010c00301610066836801100420204007801d003203042a28194803316ac00c811b002231a400c8077000e00440078019083e0fac010906303020ef403540198b56013400c801107d60fbc2d5832b21ca04cc76e80030022003c21483c1012e188c24380bb1cb601d200cc00f000600442d5804d07d6008451180810a8a147c00c841b0549006600e80c102720062010c01107de000c511801d090a00842d5804d0c0e179420781e303ca02cc1e04021806214342674011800607fc00180210646184c0088c010d26014c06180f8802332d400840538006008419180e90146003c02d8ef71e2a01ec32685ab0b2e17947bb81e51f660b3a010c0110b9632d476081e90c2603942ab4011800600f2007cf6f001e000c03f80dd01021074008873b04a61bc437a8053059600747948e25042202e2008c0ed000600446008a2315fa0022008c0dd1896003c07d807f009e100412c8f7703d6439400e8003002200841cc808f1bf103b612e807e81bb01fc2d580dd01fd01fe03f800f003a000c1de85ab19663ed4003879f0636008c196897b115225a443c80ec80ff003c76e8428801f000c0078f6f00fe098c65a841b0a0501fe311841f2102257403f400f8c461884007810301e103fe0018128801f000c31087170d1e091412a85e7001e43ea07cc62301e30fec12a40bd9bea37f42948df2817307bc18081aa8163023c062409f91ea230419888a8813b2e1400ac0151671026e6799160812b1eac1548435013a0aaa038c11f0532125a015c3b30f8e211c0bf40218042050c0f383bd018a13bc5f5400f9fbe003c7f0862300560f02026c00318d2014c0ff404389f60cfa00cc1d10179002600180c4800b04847ba80430e620e7434f904b063219f42ce8f1b0b72194c4138ee1000a1e4435888190c1601c2001c0190052155c00c802921ca312c2d5906d000e08841958133001e025431180030176072c08680f880070254311845d0b56088400780190052439462581330656027c0e4810d000639040268623003200a407c839f00110136014801d062600841cf80b1032e0582001c0950c46006401485ab1dba000c8728c4b013604cc110906d013e007429c8333041e14bc228804d17ce01e204acedd0006001c00c802921ca16ac0998095017218b204fc019005204742d5825b013d02e601180b881570ccc036813c812b05142d58edd20da184c6688e41003200a430385e51eee121c04a83670a260c6c07f8b848147179c0518e771eed026e80c81d315ed0066011801d026e1814301811d00a6026c7bc873b003218840788149029500660a4801d018218b43098019079637645bf80ab1a0103c60e680f080b7164411d805a8297))) (q (q (ReplayFast.packedGroup 6 0xc4c008801f00160d9c0c6802b008e06242fd911d02923b2c0cb85af02a100ae00e80231b32001401980110626007c01583c300c200d400a84c105520d744018042805701e43398210803f3664004817b06b200aa005c02108ba00740118d99000a0184004817b06b200cc1898011000601bc1d887c30d9e002c0ad857f04ca02d2005c06f00421174001800b00c201fc0178065003e147c02d87b50a1212144cd837b1751007e1d887c30d9e1f2c3ba800b03223db4069807d009203d400f8077016a0bcc5d7402f809600da015c02108ba00140018a4d00ae2bac02686110c120054067806100fe05ec00482b7011601ac0178bb30ca20d9c01581a319d5012e7b68bac806700740198edd006900ce00a8cb3004211740258061003a098c111802300fe0f7c843805906ba00cc32680531496200c2d7808480a72e6457680e70525012e00e8023008b00143cf8d98807b1cec004809111950076010801d0842012a00ec02102f6092400e8403083e008c70f85b90562384a00ec023004e0c4c002803d0022008422e801d008a002c0018a0900ba014a01ec2610079006e124801a804b36ac709802508f100460d48005009e18447208743010e00440d4879e8093032c0648af3136a0dec4a840458006002c024805f017e0e0c022802900aa0d0c577405f8006015c5da804100bb09a45d94053800605945048056809328fc553834302c900d6212802d99e60012008c377220a3662001c003006a2d72001c049080600445b580190046002c039800316cd004601a8b5d005a0114091801102c61a4c00c80490046002c0318743000602045b38ad70196118442f860d0ede1b3c02e8223061e0c4c7e48b0a806b06a400c402d8022058c00c820f005a1d0482190410ece09ac29788fb184e0cec2b9810e805b00647ae8023005a046413e402d903a0062008c0190022083c016857316b900b659a80190022002c0a98049006a2b5c0648023005a410c3b3807908ba01ec09a8b0a805b012400c80110016018c1008f5d16e62cd45b8872d0126207408c4011809200d456b80c9166a0064008802108de2d740298019004211bc5ae8045009200d456b80c9166a036c5b68179005a01045b88071001500b600c80db008a2db40bc84d5009200d456b80c90059014e022802300f2002c0a9813100f500d604a8018805b2cd458580fd0142002a00cc06d16de00b400588130efe00645b885fb166a2c2c0b5806500f10066024801900c22d9c0118b6f0132082401688150ee6217c005805f1fba007c40787e70d9e09240658403111e22440298fb71866022401a8d951615014e0058049003201845b3802316de0264104802d102a1dcc42f840300122b5c71a8e330b3604b48c88dab04662cd2016c04916de006404c88bf00a50066016804916de2d745b88465117e20543b982090046002c03680630032038c15f80c70192045c56b406d801601245b78209004601d404b8b5d00da11945b88a110031025e03a800b00922dbc1048023013201845b3885f0ee6205489f805396e201245b78099041200241ec856316e6144c029808b012e1afc208406d801601245b7802316ba01045b9810b00d90266030826c812f0b6415740958e860202048c0cf06bd014e33086670012014a001c46b0005023e004901c811700240ab4087801205ba041c0090c4d02060048f4080ff00246724069801201a203ec19b01a501ee100816880ef0a0c07b40678b5e019a03ac0af009101c61d080b680db018c075406b80121112032c73f00120562015c31f0055018623480208073003c0028340803b007401c402f803a00ba02ec01d0331016e00e80d480af00744894055803a245a029c73f142d013e00482f8809700747418026808f002482940418012010201fc009082500e602a81ed076a136c109801900ad00d61d186cf0ffa0a4c1a38047099640d43cc8099022a1d3200cd13f102a1dcc056400f96ba003c5c2801906260014010846b007e013c01f802108d60074025821f00320c4c002802300a61a2401a83b10f961dd40328023007100d60048367006a0db2029c005068a006201fc02108d61d0c00e804b043e006445b89010626008c475837f07621f0c367803e80970014007804b14520074482897900c200641898023068a00a45c78c05019200ec570404b800a0064189802108d63d74025804f804600740328b7d03e22e22025c01d1eba242439880190626008c454820307721f0c367802108d624043a1803f800a230401180091e82092c60b88e08073217c5be40198032001434a81468033001400e8019013e031200cc005004600740418019146200e44bd4019803232ca01cc3311e7d00660028689028d003e0028023001e0414526400f8d1203340c54005807e00140078673001e00643a180090b5e285c320803f05c2413400284510072040404a4039820e14ac112400f80321d0c0078451007e035a007c009003200843cf904d19ca15e4170801d00462dfc55e8211007215ac007403f8032002417c89290052008c0a481271af50066010845d000a458408840058012007439f8005080d004622e8020800b002439f80051dbe0704002c00905c2004400e802311fe2e245ae8a9300162df40648c67070a001430687c31bb2011436787b9014a06841488b571706) (ReplayFast.packedGroup 4 0xc76e8001001200142018061001617e4428825b076e00040028061001617e4428823300762bf2005c0010076002c1198afd02aa002e00080950032000c047807f00421174131860106260794005857f0a2600bc28781250a3d002e000860103d6031c001826306263b7404a800900320014201817b06b20204395803b011e0a34010845d00ae2ed45d98b231ca2195c0968dad0b5e0342002c04500073b74000803b0042000c20f826101de008c57e801a8007000404a802704be00c2000cedd003a00cc0118003001600440558001000a21a421c80470b121eac7da83c30025001600e800300160044055800d04421624002843480272af403c400b80420184224802c800b00340018033004608842d783c308be053c03c40018052000c026861310d2003400a861100420d3401e8033002e053400980110e7600fc011801d0082212403c813b00022322001c0330046007400a8d99000a000c3288c93078601e455e80a71419000e01180090006002c71a40038042117400e80231b320014030803507be00cc18980110a26007c0128029000621ec2bf8aeb172e2ecc619841901190096008801d006600d40118d99000a007c030817b049209f41e184bb098a0d74012401f80fe011c0c4911d0082183c62a864100cd002e00e80230066)) (q (ReplayFast.packedGroup 2 0x117400286090c26183c29681a9084a0f7c43b824b056628ac51784091466082417d4005804211740048001144a003c12580d900a2002a001c0050005002e02780aa80130084001845d000200243d4915d043a086c2c4800d087201842248cf302e200e2003c001023500160008344800707fc000c0070046) (ReplayFast.packedGroup 0 0x380010f52000c01d80690e7e00040118021002a366404186a50082))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26159 : (runProg 6 (evenMask 217) (s26159,get4 s26159 0) p26159).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h44 h76 h82 h86 h88 h90 h96 h102 h108 h116 h120
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s26159 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3721,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z763 15),(R Z5207 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1817,Z6078,Z1817,Z1817⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z7511 u88 88),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R Z191 u76 76),(R Z4288 u86 86),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1085,(R (R Z5363 u86 86) u96 96),Z1085,Z1085⟩,⟨Z2107,Z6548,Z2107,Z2107⟩,⟨(R u63 Z3037 63),Z7732,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z394,Z4860,Z394,Z394⟩,⟨Z1376,(R (R Z5521 u90 90) u96 96),Z1376,Z1376⟩,⟨Z2328,(R Z6887 u88 88),Z2328,Z2328⟩,Z3229⟩,⟨⟨(R u79 Z646 79),(R (R (R Z5023 u38 38) u76 76) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1513,(R (R Z5755 u38 38) u102 102),Z1513,Z1513⟩,⟨(R u49 Z2521 49),(R Z7094 u88 88),(R u49 Z2521 49),(R u49 Z2521 49)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3771,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R Z5266 u96 96),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90)⟩,⟨Z1857,Z6292,Z1857,Z1857⟩,⟨(R u120 Z2888 120),(R (R Z7536 u88 88) u116 116),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4737 u76 76) u90 90),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1179 u88 88),(R (R (R Z5383 u38 38) u86 86) u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2142,(R (R Z6674 u44 44) u108 108),Z2142,Z2142⟩,⟨Z3101,(R (R Z7787 u44 44) u108 108),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4912 u38 38) u76 76) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1402,(R (R (R Z5554 u38 38) u90 90) u102 102),Z1402,Z1402⟩,⟨Z2360,(R Z6947 u88 88),Z2360,Z2360⟩,(R u127 Z3258 127)⟩,⟨⟨Z695,(R Z5078 u86 86),Z695,Z695⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5798 u38 38) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2546 49),(R Z7308 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3848,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z965 u81 81),(R Z5319 u86 86),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z1978,(R (R (R Z6382 u44 44) u88 88) u108 108),Z1978,Z1978⟩,⟨(R u113 Z2946 113),(R (R Z7573 u44 44) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4774,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1260,(R Z5406 u86 86),Z1260,Z1260⟩,⟨Z2172,Z6729,Z2172,Z2172⟩,(R u127 Z3154 127)⟩,⟨⟨Z492,(R (R Z4944 u76 76) u86 86),Z492,Z492⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z5623 u38 38) u102 102),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R Z2396 u102 102),(R Z6979 u116 116),(R Z2396 u102 102),(R Z2396 u102 102)⟩,(R u127 Z3296 127)⟩,⟨⟨Z717,(R Z5114 u90 90),Z717,Z717⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5935 u44 44) u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2610 49),(R (R Z7408 u88 88) u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3613⟩⟩,⟨⟨⟨Z158,Z3886,Z158,Z158⟩,⟨(R u82 Z1010 82),(R (R Z5341 u86 86) u96 96),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2037,(R (R Z6473 u44 44) u108 108),Z2037,Z2037⟩,⟨Z2992,Z7677,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z346 79),Z4803,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1301,Z5469,Z1301,Z1301⟩,⟨Z2235,(R (R Z6824 u44 44) u108 108),Z2235,Z2235⟩,Z3211⟩,⟨⟨(R u79 Z556 79),(R Z4981 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1496,(R Z5713 u96 96),Z1496,Z1496⟩,⟨(R Z2475 u44 44),(R (R Z7027 u44 44) u108 108),(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3355⟩,⟨⟨(R u79 Z746 79),(R (R Z5159 u38 38) u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1770,Z5994,Z1770,Z1770⟩,⟨(R u113 Z2727 113),(R (R (R Z7480 u44 44) u108 108) u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3742,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z767 15),(R (R Z5213 u38 38) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1822,(R Z6090 u116 116),Z1822,Z1822⟩,⟨Z2806,(R (R Z7519 u88 88) u116 116),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4336 u38 38) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1092,(R (R Z5367 u86 86) u96 96),Z1092,Z1092⟩,⟨Z2113,Z6566,Z2113,Z2113⟩,⟨(R u127 Z3051 127),(R (R Z7749 u44 44) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z403 u88 88),Z4867,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1388,(R (R Z5532 u90 90) u96 96),Z1388,Z1388⟩,⟨Z2342,(R (R Z6896 u44 44) u108 108),Z2342,Z2342⟩,(R u63 Z3241 63)⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5028 u38 38) u76 76) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1517,(R (R Z5760 u38 38) u102 102),Z1517,Z1517⟩,⟨(R u113 Z2526 113),(R (R Z7113 u44 44) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3794,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z935,Z5273,Z935,Z935⟩,⟨(R (R Z1870 u108 108) u116 116),(R (R Z6330 u44 44) u108 108),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u120 (R (R Z2908 u88 88) u116 116) 120),(R Z7551 u88 88),(R u120 (R (R Z2908 u88 88) u116 116) 120),(R u120 (R (R Z2908 u88 88) u116 116) 120)⟩⟩,⟨⟨Z250,(R Z4741 u76 76),Z250,Z250⟩,⟨Z1185,(R (R (R Z5388 u38 38) u86 86) u102 102),Z1185,Z1185⟩,⟨Z2146,(R (R Z6682 u44 44) u108 108),Z2146,Z2146⟩,⟨(R Z3120 u108 108),(R (R Z7833 u44 44) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4924 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1406,(R Z5559 u90 90),Z1406,Z1406⟩,⟨(R Z2373 u38 38),(R Z6952 u88 88),(R Z2373 u38 38),(R Z2373 u38 38)⟩,(R u127 Z3263 127)⟩,⟨⟨Z705,(R Z5084 u86 86),Z705,Z705⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5803 u38 38) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2573 113),(R Z7313 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3861,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z970,(R Z5325 u86 86),Z970,Z970⟩,⟨Z2004,Z6408,Z2004,Z2004⟩,⟨(R u113 Z2955 113),Z7634,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4786 u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z5417 u86 86),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R Z2183 u108 108),(R (R Z6788 u44 44) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u127 Z3165 127)⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4950 u76 76) u86 86),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1452,(R (R (R Z5654 u38 38) u96 96) u102 102),Z1452,Z1452⟩,⟨(R Z2400 u102 102),Z6983,(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3319⟩,⟨⟨Z721,(R (R Z5129 u38 38) u102 102),Z721,Z721⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5960,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2635 113),Z7423,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3617⟩⟩,⟨⟨⟨Z163,(R Z4128 u86 86),Z163,Z163⟩,⟨Z1046,(R Z5345 u86 86),Z1046,Z1046⟩,⟨(R u120 Z2062 120),(R Z6482 u116 116),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3003,(R (R Z7681 u44 44) u108 108),Z3003,Z3003⟩⟩,⟨⟨Z365,(R (R Z4815 u90 90) u96 96),Z365,Z365⟩,⟨Z1311,(R (R Z5476 u38 38) u102 102),Z1311,Z1311⟩,⟨(R Z2240 u108 108),Z6839,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3217⟩,⟨⟨(R Z587 u44 44),(R (R Z5002 u76 76) u96 96),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1501,(R (R (R Z5718 u38 38) u96 96) u102 102),Z1501,Z1501⟩,⟨(R Z2479 u44 44),Z7036,(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3375⟩,⟨⟨(R u79 Z750 79),(R (R Z5164 u38 38) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1789,(R (R Z6012 u44 44) u108 108),Z1789,Z1789⟩,⟨(R u113 Z2738 113),(R Z7489 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3759,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z793 79),(R (R Z5224 u90 90) u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1830,Z6120,Z1830,Z1830⟩,⟨(R u127 (R u120 Z2837 120) 127),(R Z7524 u88 88),(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩⟩,⟨⟨(R u1 Z213 1),(R (R (R Z4519 u38 38) u96 96) u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1153,(R (R Z5372 u86 86) u96 96),Z1153,Z1153⟩,⟨Z2121,(R Z6590 u116 116),Z2121,Z2121⟩,⟨(R u127 Z3062 127),(R (R (R Z7760 u44 44) u108 108) u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4871 u38 38) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1393,(R (R Z5540 u90 90) u96 96),Z1393,Z1393⟩,⟨Z2347,(R Z6932 u88 88),Z2347,Z2347⟩,(R u127 Z3250 127)⟩,⟨⟨Z671,(R Z5062 u96 96),Z671,Z671⟩,⟨Z1536,(R (R Z5789 u38 38) u102 102),Z1536,Z1536⟩,⟨(R u113 Z2531 113),(R (R Z7132 u44 44) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3810,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z941,(R (R Z5283 u38 38) u102 102),Z941,Z941⟩,⟨(R Z1896 u38 38),(R Z6352 u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2912,(R (R (R Z7557 u44 44) u88 88) u108 108),Z2912,Z2912⟩⟩,⟨⟨(R Z269 u38 38),(R Z4752 u86 86),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1193,(R Z5395 u86 86),Z1193,Z1193⟩,⟨Z2156,(R Z6702 u116 116),Z2156,Z2156⟩,⟨(R u63 Z3125 63),(R (R (R Z7846 u44 44) u108 108) u116 116),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z472,(R Z4935 u76 76),Z472,Z472⟩,⟨Z1411,(R Z5567 u90 90),Z1411,Z1411⟩,⟨Z2380,(R Z6957 u88 88),Z2380,Z2380⟩,(R u63 Z3268 63)⟩,⟨⟨Z709,(R Z5102 u90 90),Z709,Z709⟩,⟨Z1627,(R (R Z5810 u38 38) u102 102),Z1627,Z1627⟩,⟨(R u113 (R u82 Z2577 82) 113),Z7351,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3868,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z979,(R (R (R Z5329 u86 86) u90 90) u96 96),Z979,Z979⟩,⟨Z2016,(R (R Z6430 u44 44) u108 108),Z2016,Z2016⟩,⟨Z2965,Z7646,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z328 79),(R (R (R Z4790 u38 38) u86 86) u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1287 u81 81),(R Z5430 u90 90),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2187,(R Z6796 u88 88),Z2187,Z2187⟩,Z3188⟩,⟨⟨Z512,(R Z4958 u76 76),Z512,Z512⟩,⟨Z1478,(R Z5658 u96 96),Z1478,Z1478⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6988,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3324⟩,⟨⟨(R u15 Z728 15),(R Z5141 u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1735 u38 38),(R Z5976 u88 88),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2668 u56 56),Z7435,(R Z2668 u56 56),(R Z2668 u56 56)⟩,Z3632⟩⟩,⟨⟨⟨Z174,(R (R Z4260 u86 86) u90 90),Z174,Z174⟩,⟨(R (R Z1071 u81 81) u86 86),(R Z5351 u86 86),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u120 Z2075 120),Z6500,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R Z3013 u90 90),Z7695,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z374,(R (R Z4829 u38 38) u102 102),Z374,Z374⟩,⟨Z1349,Z5484,Z1349,Z1349⟩,⟨Z2303,Z6849,Z2303,Z2303⟩,Z3221⟩,⟨⟨(R Z591 u44 44),(R (R Z5010 u76 76) u96 96),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1505,(R (R (R Z5723 u38 38) u96 96) u102 102),Z1505,Z1505⟩,⟨(R Z2503 u108 108),(R (R Z7077 u44 44) u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3394⟩,⟨⟨(R u79 Z754 79),(R Z5195 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1800,Z6042,Z1800,Z1800⟩,⟨(R u113 Z2745 113),(R Z7501 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3763,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5245,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1840 u44 44),(R (R Z6152 u44 44) u108 108),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u127 Z2847 127),(R Z7529 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4619 u38 38) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1168,(R Z5378 u86 86),Z1168,Z1168⟩,⟨Z2134,(R (R Z6636 u44 44) u108 108),Z2134,Z2134⟩,⟨Z3086,(R Z7767 u116 116),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z434 65),Z4887,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1398,(R Z5550 u90 90),Z1398,Z1398⟩,⟨Z2352,Z6937,Z2352,Z2352⟩,(R u127 Z3254 127)⟩,⟨⟨Z691,(R (R Z5074 u86 86) u90 90),Z691,Z691⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R Z5794 u38 38) u102 102),(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,⟨Z2541,(R (R Z7165 u44 44) u108 108),Z2541,Z2541⟩,Z3505⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3823,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z951,(R Z5315 u86 86),Z951,Z951⟩,⟨(R Z1920 u102 102),(R Z6362 u88 88),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2930 49),(R Z7562 u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z284,(R (R Z4759 u38 38) u102 102),Z284,Z284⟩,⟨(R Z1205 u56 56),(R Z5401 u86 86),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2167,Z6716,Z2167,Z2167⟩,(R u63 Z3140 63)⟩,⟨⟨Z480,(R (R Z4940 u76 76) u86 86),Z480,Z480⟩,⟨Z1415,(R Z5606 u96 96),Z1415,Z1415⟩,⟨Z2387,Z6972,Z2387,Z2387⟩,(R u127 Z3291 127)⟩,⟨⟨Z713,(R (R (R Z5106 u38 38) u90 90) u102 102),Z713,Z713⟩,⟨Z1631,Z5821,Z1631,Z1631⟩,⟨(R u49 Z2597 49),(R Z7400 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3879,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z990,(R (R Z5333 u86 86) u90 90),Z990,Z990⟩,⟨Z2028,Z6448,Z2028,Z2028⟩,⟨Z2981,(R (R Z7655 u44 44) u108 108),Z2981,Z2981⟩⟩,⟨⟨(R u79 Z340 79),(R Z4795 u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1294,(R Z5462 u96 96),Z1294,Z1294⟩,⟨(R Z2212 u44 44),(R (R Z6803 u88 88) u116 116),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3199⟩,⟨⟨(R u15 Z531 15),(R (R (R (R Z4970 u38 38) u76 76) u90 90) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1482,Z5665,Z1482,Z1482⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6996 u44 44) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3333⟩,⟨⟨(R u79 Z742 79),Z5150,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1760 u102 102),Z5986,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2673 u56 56),Z7442,(R Z2673 u56 56),(R Z2673 u56 56)⟩,Z3639⟩⟩,⟨⟨⟨Z186,(R Z4275 u86 86),Z186,Z186⟩,⟨Z1078,(R Z5356 u86 86),Z1078,Z1078⟩,⟨Z2084,(R (R Z6516 u44 44) u108 108),Z2084,Z2084⟩,⟨(R Z3017 u90 90),(R (R Z7723 u44 44) u108 108),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z383,(R Z4855 u96 96),Z383,Z383⟩,⟨Z1366,(R (R (R Z5512 u38 38) u90 90) u102 102),Z1366,Z1366⟩,⟨Z2315,(R Z6866 u116 116),Z2315,Z2315⟩,Z3225⟩,⟨⟨(R u15 Z622 15),(R Z5017 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1509,(R Z5737 u96 96),Z1509,Z1509⟩,⟨(R u49 Z2511 49),(R Z7088 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3418⟩,⟨⟨(R u15 Z759 15),(R (R (R Z5199 u38 38) u86 86) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1812,Z6058,Z1812,Z1812⟩,⟨(R Z2775 u56 56),(R (R (R Z7507 u44 44) u88 88) u108 108),(R Z2775 u56 56),(R Z2775 u56 56)⟩,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3722,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z764 15),(R Z5208 u90 90),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1818,Z6080,Z1818,Z1818⟩,⟨(R u120 Z2781 120),(R Z7512 u88 88),(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R Z192 u76 76),(R Z4296 u86 86),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1086,(R (R (R (R Z5364 u38 38) u86 86) u96 96) u102 102),Z1086,Z1086⟩,⟨Z2108,(R (R Z6552 u44 44) u108 108),Z2108,Z2108⟩,⟨(R u127 Z3045 127),Z7734,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z397,Z4861,Z397,Z397⟩,⟨Z1377,(R Z5522 u90 90),Z1377,Z1377⟩,⟨Z2330,Z6889,Z2330,Z2330⟩,(R u63 Z3233 63)⟩,⟨⟨(R u79 Z647 79),(R (R (R Z5024 u38 38) u76 76) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1514,(R (R Z5756 u38 38) u102 102),Z1514,Z1514⟩,⟨(R u49 Z2522 49),(R (R Z7102 u44 44) u108 108),(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3773,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z917,(R Z5267 u96 96),Z917,Z917⟩,⟨(R (R Z1865 u108 108) u116 116),Z6306,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u120 Z2899 120),(R Z7537 u88 88),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4738 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1180 u88 88),(R (R (R Z5384 u38 38) u86 86) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2143,(R (R Z6676 u44 44) u108 108),Z2143,Z2143⟩,⟨Z3110,(R (R (R Z7788 u44 44) u108 108) u116 116),Z3110,Z3110⟩⟩,⟨⟨(R u65 Z447 65),(R Z4917 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1403,(R (R (R Z5555 u38 38) u90 90) u102 102),Z1403,Z1403⟩,⟨Z2361,(R Z6948 u88 88),Z2361,Z2361⟩,(R u127 Z3259 127)⟩,⟨⟨Z702,(R (R (R Z5079 u38 38) u86 86) u102 102),Z702,Z702⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5800 u38 38) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2547 49),(R Z7309 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3854,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z966 u81 81),(R Z5320 u86 86),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2001,(R (R (R Z6383 u44 44) u88 88) u108 108),Z2001,Z2001⟩,⟨(R u113 Z2947 113),(R (R Z7583 u44 44) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z4775 u38 38) u102 102),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1273,(R Z5407 u86 86),Z1273,Z1273⟩,⟨Z2179,(R (R Z6774 u44 44) u108 108),Z2179,Z2179⟩,(R u127 Z3162 127)⟩,⟨⟨Z503,(R (R Z4945 u76 76) u86 86),Z503,Z503⟩,⟨(R (R Z1445 u76 76) u96 96),(R (R Z5624 u38 38) u102 102),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z2397,Z6980,Z2397,Z2397⟩,(R u127 (R u120 Z3298 120) 127)⟩,⟨⟨Z718,(R (R Z5118 u38 38) u102 102),Z718,Z718⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5954,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2632 113),(R Z7409 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3614⟩⟩,⟨⟨⟨Z159,(R Z3988 u86 86),Z159,Z159⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z5342 u86 86),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2039,(R (R Z6474 u44 44) u108 108),Z2039,Z2039⟩,⟨Z2994,(R (R Z7678 u44 44) u108 108),Z2994,Z2994⟩⟩,⟨⟨Z349,(R (R Z4804 u38 38) u102 102),Z349,Z349⟩,⟨Z1304,(R (R Z5473 u38 38) u102 102),Z1304,Z1304⟩,⟨(R Z2236 u108 108),Z6827,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3212⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4982 u38 38) u76 76) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1497,(R Z5715 u96 96),Z1497,Z1497⟩,⟨(R Z2476 u44 44),(R (R (R Z7028 u44 44) u108 108) u116 116),(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3357⟩,⟨⟨(R u79 Z747 79),(R (R Z5160 u38 38) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1772,Z6000,Z1772,Z1772⟩,⟨(R u113 Z2731 113),(R (R Z7482 u44 44) u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3749,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z768 15),Z5214,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1824,Z6094,Z1824,Z1824⟩,⟨(R u63 Z2820 63),(R Z7520 u88 88),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u1 Z201 1),Z4352,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1096,(R (R Z5368 u86 86) u96 96),Z1096,Z1096⟩,⟨Z2115,Z6568,Z2115,Z2115⟩,⟨(R u127 Z3056 127),(R Z7751 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4868 u38 38) u102 102),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1389,(R (R (R (R Z5533 u38 38) u90 90) u96 96) u102 102),Z1389,Z1389⟩,⟨Z2343,Z6917,Z2343,Z2343⟩,(R u63 Z3247 63)⟩,⟨⟨(R u79 Z658 79),(R Z5038 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1518,Z5770,Z1518,Z1518⟩,⟨(R u113 Z2527 113),Z7117,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3795,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z936,(R (R Z5277 u38 38) u102 102),Z936,Z936⟩,⟨Z1871,(R (R Z6332 u44 44) u108 108),Z1871,Z1871⟩,⟨(R u120 (R Z2909 u88 88) 120),(R (R (R Z7552 u44 44) u88 88) u108 108),(R u120 (R Z2909 u88 88) 120),(R u120 (R Z2909 u88 88) 120)⟩⟩,⟨⟨Z259,(R (R (R Z4742 u38 38) u76 76) u102 102),Z259,Z259⟩,⟨Z1187,(R (R (R Z5389 u38 38) u86 86) u102 102),Z1187,Z1187⟩,⟨Z2153,(R (R Z6684 u44 44) u108 108),Z2153,Z2153⟩,⟨(R (R Z3121 u108 108) u116 116),(R (R Z7836 u44 44) u108 108),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z459,(R (R Z4926 u76 76) u96 96),Z459,Z459⟩,⟨Z1407,(R Z5560 u90 90),Z1407,Z1407⟩,⟨Z2375,(R (R (R Z6954 u44 44) u88 88) u108 108),Z2375,Z2375⟩,Z3264⟩,⟨⟨Z706,(R Z5086 u86 86),Z706,Z706⟩,⟨Z1617,(R (R Z5806 u38 38) u102 102),Z1617,Z1617⟩,⟨(R u113 (R u82 Z2574 82) 113),(R (R (R Z7315 u44 44) u88 88) u108 108),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3863,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z976,(R Z5326 u86 86),Z976,Z976⟩,⟨Z2006,Z6410,Z2006,Z2006⟩,⟨(R u113 Z2956 113),(R (R Z7638 u44 44) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4787 u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z5420 u90 90) u96 96),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R Z2184 u108 108),Z6791,(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u127 Z3166 127)⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4951 u76 76) u86 86),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1465,(R Z5655 u96 96),Z1465,Z1465⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6985,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3320⟩,⟨⟨Z722,Z5137,Z722,Z722⟩,⟨Z1712,Z5970,Z1712,Z1712⟩,⟨(R u113 Z2636 113),(R (R Z7429 u44 44) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3618⟩⟩,⟨⟨⟨Z164,(R (R Z4153 u38 38) u102 102),Z164,Z164⟩,⟨Z1048,(R Z5346 u86 86),Z1048,Z1048⟩,⟨(R u120 Z2064 120),Z6492,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3005,(R Z7685 u116 116),Z3005,Z3005⟩⟩,⟨⟨Z366,(R Z4816 u90 90),Z366,Z366⟩,⟨(R Z1314 u18 18),(R (R Z5477 u38 38) u102 102),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2241,Z6841,Z2241,Z2241⟩,Z3218⟩,⟨⟨(R Z588 u44 44),(R (R (R (R Z5003 u38 38) u76 76) u96 96) u102 102),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1502,(R (R (R Z5719 u38 38) u96 96) u102 102),Z1502,Z1502⟩,⟨Z2495,(R Z7054 u88 88),Z2495,Z2495⟩,Z3376⟩,⟨⟨(R u79 Z751 79),Z5177,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1796,(R Z6018 u116 116),Z1796,Z1796⟩,⟨(R u113 Z2739 113),(R Z7490 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3760,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z810 u76 76) u96 96),(R Z5225 u90 90),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1831,Z6130,Z1831,Z1831⟩,⟨(R u127 (R u120 Z2840 120) 127),(R (R (R Z7526 u44 44) u88 88) u108 108),(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4536 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1154,(R (R (R Z5373 u38 38) u86 86) u102 102),Z1154,Z1154⟩,⟨Z2130,(R (R Z6610 u44 44) u108 108),Z2130,Z2130⟩,⟨(R u127 Z3063 127),(R (R Z7761 u44 44) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4872 u38 38) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1394,(R (R Z5541 u90 90) u96 96),Z1394,Z1394⟩,⟨Z2348,Z6934,Z2348,Z2348⟩,(R u127 Z3251 127)⟩,⟨⟨Z688,(R (R Z5064 u38 38) u102 102),Z688,Z688⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R Z5790 u38 38) u102 102),(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2534 113),Z7154,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3811,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z948,(R (R Z5284 u38 38) u102 102),Z948,Z948⟩,⟨Z1912,(R Z6354 u88 88),Z1912,Z1912⟩,⟨(R u49 Z2920 49),(R (R (R (R Z7558 u44 44) u88 88) u108 108) u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4754 u90 90),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1194,(R Z5396 u86 86),Z1194,Z1194⟩,⟨(R Z2158 u44 44),(R Z6706 u116 116),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u63 Z3126 63),(R (R (R Z7847 u44 44) u108 108) u116 116),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z474,(R (R Z4937 u76 76) u86 86),Z474,Z474⟩,⟨Z1412,(R Z5598 u96 96),Z1412,Z1412⟩,⟨Z2381,(R Z6958 u88 88),Z2381,Z2381⟩,(R u63 Z3270 63)⟩,⟨⟨Z710,(R Z5103 u90 90),Z710,Z710⟩,⟨Z1628,(R (R Z5812 u38 38) u102 102),Z1628,Z1628⟩,⟨Z2594,(R (R (R Z7389 u44 44) u108 108) u116 116),Z2594,Z2594⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3873,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z980,(R (R Z5330 u86 86) u90 90),Z980,Z980⟩,⟨Z2024,(R (R Z6432 u44 44) u108 108),Z2024,Z2024⟩,⟨Z2966,(R (R Z7647 u44 44) u108 108),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z331 79),(R Z4791 u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1289,(R Z5443 u96 96),Z1289,Z1289⟩,⟨(R Z2188 u108 108),(R Z6799 u88 88),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3194⟩,⟨⟨(R u15 Z518 15),(R (R Z4966 u76 76) u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1479,(R Z5659 u96 96),Z1479,Z1479⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6989 u116 116),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3325⟩,⟨⟨(R u15 Z731 15),(R Z5144 u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1736,Z5978,Z1736,Z1736⟩,⟨(R Z2670 u56 56),Z7437,(R Z2670 u56 56),(R Z2670 u56 56)⟩,Z3633⟩⟩,⟨⟨⟨Z177,(R Z4264 u86 86),Z177,Z177⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R Z5352 u86 86) u96 96),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u120 Z2076 120),Z6504,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R Z3014 u90 90),(R (R Z7700 u44 44) u108 108),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z377,Z4836,Z377,Z377⟩,⟨Z1356,Z5486,Z1356,Z1356⟩,⟨Z2304,(R (R Z6851 u44 44) u108 108),Z2304,Z2304⟩,Z3222⟩,⟨⟨Z618,(R (R Z5011 u76 76) u96 96),Z618,Z618⟩,⟨Z1506,(R (R (R Z5724 u38 38) u96 96) u102 102),Z1506,Z1506⟩,⟨(R Z2505 u108 108),(R Z7083 u88 88),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3395⟩,⟨⟨(R u79 Z755 79),(R Z5196 u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1808,(R Z6046 u88 88),Z1808,Z1808⟩,⟨Z2753,(R Z7502 u88 88),Z2753,Z2753⟩,Z3701⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3764,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R Z5258 u96 96),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90)⟩,⟨Z1845,Z6168,Z1845,Z1845⟩,⟨(R u127 Z2849 127),(R Z7530 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4733 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1171,(R Z5380 u86 86),Z1171,Z1171⟩,⟨Z2135,(R (R Z6654 u44 44) u108 108),Z2135,Z2135⟩,⟨Z3089,Z7768,Z3089,Z3089⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4905 u76 76) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1399,(R (R (R Z5551 u38 38) u90 90) u102 102),Z1399,Z1399⟩,⟨Z2354,(R (R Z6941 u44 44) u108 108),Z2354,Z2354⟩,(R u127 Z3255 127)⟩,⟨⟨Z692,(R Z5075 u86 86),Z692,Z692⟩,⟨Z1553,(R (R Z5795 u38 38) u102 102),Z1553,Z1553⟩,⟨(R u49 Z2542 49),(R (R Z7166 u44 44) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z952,(R (R Z5316 u86 86) u96 96),Z952,Z952⟩,⟨(R Z1922 u102 102),(R Z6364 u88 88),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2932 49),(R Z7563 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4768 u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1235,(R Z5402 u86 86),Z1235,Z1235⟩,⟨Z2168,(R Z6717 u88 88),Z2168,Z2168⟩,(R u127 Z3151 127)⟩,⟨⟨Z481,(R (R (R Z4941 u76 76) u86 86) u96 96),Z481,Z481⟩,⟨Z1429,(R (R Z5608 u38 38) u102 102),Z1429,Z1429⟩,⟨Z2390,Z6973,Z2390,Z2390⟩,(R u127 (R u120 Z3292 120) 127)⟩,⟨⟨Z714,(R Z5107 u90 90),Z714,Z714⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5848,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2598 49),(R Z7404 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3591⟩⟩,⟨⟨⟨Z139,Z3880,Z139,Z139⟩,⟨(R u82 Z998 82),(R (R Z5336 u86 86) u90 90),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2029,Z6454,Z2029,Z2029⟩,⟨Z2984,(R (R Z7662 u44 44) u108 108),Z2984,Z2984⟩⟩,⟨⟨(R u79 Z341 79),(R Z4797 u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1295,(R Z5463 u96 96),Z1295,Z1295⟩,⟨(R Z2214 u44 44),(R Z6804 u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3200⟩,⟨⟨(R u79 Z550 79),(R (R Z4972 u76 76) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1490,(R (R Z5674 u38 38) u102 102),Z1490,Z1490⟩,⟨Z2454,Z6999,Z2454,Z2454⟩,Z3341⟩,⟨⟨(R u79 Z743 79),Z5156,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1761 u102 102),Z5988,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2706 49),Z7443,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3641⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4276 u86 86),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1079,(R Z5358 u86 86),Z1079,Z1079⟩,⟨Z2095,(R Z6522 u116 116),Z2095,Z2095⟩,⟨Z3018,(R (R (R Z7724 u44 44) u108 108) u116 116),Z3018,Z3018⟩⟩,⟨⟨Z386,(R Z4857 u96 96),Z386,Z386⟩,⟨Z1369,(R Z5515 u90 90),Z1369,Z1369⟩,⟨Z2318,(R (R (R Z6875 u44 44) u108 108) u116 116),Z2318,Z2318⟩,Z3226⟩,⟨⟨(R u15 Z634 15),(R Z5019 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1510,(R Z5749 u96 96),Z1510,Z1510⟩,⟨(R u49 Z2514 49),(R (R (R Z7090 u44 44) u88 88) u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3420⟩,⟨⟨(R u15 Z760 15),(R Z5200 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1813,Z6060,Z1813,Z1813⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z7508 u88 88),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3737,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u15 Z765 15),(R Z5211 u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1819,(R (R Z6082 u44 44) u108 108),Z1819,Z1819⟩,⟨(R u120 Z2790 120),(R (R (R Z7517 u44 44) u88 88) u108 108),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R Z193 u76 76),(R Z4300 u86 86),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1090,(R (R Z5365 u86 86) u96 96),Z1090,Z1090⟩,⟨Z2110,(R Z6558 u116 116),Z2110,Z2110⟩,⟨(R u127 Z3049 127),(R (R Z7736 u44 44) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z400 u88 88),Z4864,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1381,(R (R (R Z5523 u38 38) u90 90) u102 102),Z1381,Z1381⟩,⟨Z2338,Z6890,Z2338,Z2338⟩,(R u63 Z3237 63)⟩,⟨⟨(R u79 Z648 79),(R (R (R Z5025 u38 38) u76 76) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1515,(R (R Z5757 u38 38) u102 102),Z1515,Z1515⟩,⟨(R u49 Z2524 49),Z7108,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3774,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z922,(R (R Z5268 u38 38) u102 102),Z922,Z922⟩,⟨(R (R Z1868 u108 108) u116 116),Z6308,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u120 (R Z2906 u116 116) 120),(R (R (R Z7547 u44 44) u88 88) u108 108),(R u120 (R Z2906 u116 116) 120),(R u120 (R Z2906 u116 116) 120)⟩⟩,⟨⟨Z244,(R Z4739 u76 76),Z244,Z244⟩,⟨Z1183,(R (R (R Z5385 u38 38) u86 86) u102 102),Z1183,Z1183⟩,⟨Z2144,(R (R (R Z6678 u44 44) u108 108) u116 116),Z2144,Z2144⟩,⟨(R (R Z3118 u108 108) u116 116),(R (R Z7789 u44 44) u108 108),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4921 u76 76) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1404,(R (R (R Z5557 u38 38) u90 90) u102 102),Z1404,Z1404⟩,⟨Z2364,(R Z6949 u88 88),Z2364,Z2364⟩,(R u127 Z3260 127)⟩,⟨⟨Z703,(R Z5081 u86 86),Z703,Z703⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5801 u38 38) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2549 49),(R Z7310 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3858,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z967 u81 81),(R Z5321 u86 86),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2002,(R (R (R Z6384 u44 44) u88 88) u108 108),Z2002,Z2002⟩,⟨(R u113 Z2952 113),(R (R Z7626 u44 44) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4784 u86 86),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1274,(R Z5413 u86 86),Z1274,Z1274⟩,⟨Z2181,(R Z6779 u88 88),Z2181,Z2181⟩,(R u127 Z3163 127)⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4946 u76 76) u86 86),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z5634,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R Z2398 u102 102),Z6981,(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3317⟩,⟨⟨Z719,(R Z5127 u96 96),Z719,Z719⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5956,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2633 113),(R Z7410 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3615⟩⟩,⟨⟨⟨Z160,(R (R Z4060 u76 76) u86 86),Z160,Z160⟩,⟨Z1023,(R (R (R Z5343 u38 38) u86 86) u102 102),Z1023,Z1023⟩,⟨Z2048,(R (R Z6475 u44 44) u108 108),Z2048,Z2048⟩,⟨Z2997,(R (R (R Z7679 u44 44) u108 108) u116 116),Z2997,Z2997⟩⟩,⟨⟨Z353,Z4811,Z353,Z353⟩,⟨Z1307,(R (R Z5474 u38 38) u102 102),Z1307,Z1307⟩,⟨(R Z2237 u108 108),(R (R Z6834 u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3213⟩,⟨⟨(R Z562 u76 76),(R Z4989 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1499,(R Z5716 u96 96),Z1499,Z1499⟩,⟨(R Z2477 u44 44),(R (R Z7030 u44 44) u108 108),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3359⟩,⟨⟨(R u79 Z748 79),(R (R Z5161 u38 38) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1783,Z6008,Z1783,Z1783⟩,⟨(R u113 Z2732 113),(R Z7486 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z786 79),Z5218,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1825,Z6098,Z1825,Z1825⟩,⟨(R u63 Z2826 63),(R Z7521 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4472 u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1129,(R (R Z5369 u86 86) u96 96),Z1129,Z1129⟩,⟨Z2116,(R (R Z6582 u44 44) u108 108),Z2116,Z2116⟩,⟨(R u127 Z3057 127),(R (R Z7754 u44 44) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z4869 u38 38) u102 102),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1390,(R (R Z5535 u90 90) u96 96),Z1390,Z1390⟩,⟨Z2344,Z6921,Z2344,Z2344⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z659 79),(R Z5040 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1519,Z5779,Z1519,Z1519⟩,⟨(R u113 Z2528 113),Z7121,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3799,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z937,(R (R Z5278 u38 38) u102 102),Z937,Z937⟩,⟨Z1885,(R Z6338 u116 116),Z1885,Z1885⟩,⟨(R u120 (R (R Z2910 u88 88) u116 116) 120),(R Z7553 u88 88),(R u120 (R (R Z2910 u88 88) u116 116) 120),(R u120 (R (R Z2910 u88 88) u116 116) 120)⟩⟩,⟨⟨Z261,(R Z4747 u76 76),Z261,Z261⟩,⟨Z1188,(R Z5390 u86 86),Z1188,Z1188⟩,⟨Z2154,(R (R Z6686 u44 44) u108 108),Z2154,Z2154⟩,⟨(R (R Z3122 u108 108) u116 116),(R (R (R Z7843 u44 44) u108 108) u116 116),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z463,(R Z4927 u76 76),Z463,Z463⟩,⟨Z1408,(R Z5561 u90 90),Z1408,Z1408⟩,⟨Z2377,(R Z6955 u88 88),Z2377,Z2377⟩,(R u63 Z3265 63)⟩,⟨⟨Z707,(R Z5087 u86 86),Z707,Z707⟩,⟨Z1621,(R (R Z5807 u38 38) u102 102),Z1621,Z1621⟩,⟨(R u113 Z2575 113),(R Z7319 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3864,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z977,(R (R Z5327 u86 86) u90 90),Z977,Z977⟩,⟨Z2007,Z6412,Z2007,Z2007⟩,⟨(R u113 Z2958 113),(R Z7640 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4788 u86 86) u96 96),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R (R Z5422 u38 38) u90 90) u102 102),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R Z2185 u108 108),(R Z6794 u88 88),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3177⟩,⟨⟨(R Z510 u90 90),(R (R Z4955 u76 76) u96 96),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1470,(R Z5656 u96 96),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6986,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3321⟩,⟨⟨Z723,(R Z5138 u96 96),Z723,Z723⟩,⟨(R Z1733 u38 38),Z5972,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R Z2645 u116 116),Z7432,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3619⟩⟩,⟨⟨⟨Z165,(R (R Z4155 u38 38) u102 102),Z165,Z165⟩,⟨Z1064,(R Z5348 u86 86),Z1064,Z1064⟩,⟨(R u120 Z2066 120),Z6494,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨Z3008,(R (R Z7692 u44 44) u108 108),Z3008,Z3008⟩⟩,⟨⟨Z369,(R (R (R Z4817 u38 38) u90 90) u102 102),Z369,Z369⟩,⟨Z1341,(R (R Z5479 u38 38) u102 102),Z1341,Z1341⟩,⟨Z2295,(R (R Z6843 u44 44) u108 108),Z2295,Z2295⟩,Z3219⟩,⟨⟨(R Z589 u44 44),(R (R Z5005 u76 76) u96 96),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1503,(R (R (R Z5720 u38 38) u96 96) u102 102),Z1503,Z1503⟩,⟨(R Z2501 u108 108),(R Z7068 u88 88),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3380⟩,⟨⟨(R u79 Z752 79),(R Z5193 u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1798,Z6028,Z1798,Z1798⟩,⟨(R u113 Z2743 113),(R Z7491 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3761,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5226 u38 38) u90 90) u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1834,Z6132,Z1834,Z1834⟩,⟨(R u127 (R u120 Z2841 120) 127),(R Z7527 u88 88),(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4553 u38 38) u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1155,(R Z5374 u86 86),Z1155,Z1155⟩,⟨Z2131,(R (R Z6612 u44 44) u108 108),Z2131,Z2131⟩,⟨Z3071,(R (R Z7762 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4874 u38 38) u102 102),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1395,(R (R (R Z5542 u38 38) u90 90) u102 102),Z1395,Z1395⟩,⟨Z2349,Z6935,Z2349,Z2349⟩,(R u127 Z3252 127)⟩,⟨⟨Z689,Z5072,Z689,Z689⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R Z5791 u38 38) u102 102),(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2537 113),(R (R Z7158 u44 44) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3813,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z949,(R (R Z5313 u86 86) u90 90),Z949,Z949⟩,⟨(R Z1918 u102 102),(R Z6358 u88 88),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2921 49),(R (R (R Z7559 u44 44) u88 88) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4757 u96 96),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1196,(R Z5397 u86 86),Z1196,Z1196⟩,⟨(R Z2159 u44 44),Z6710,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 Z3127 63),(R (R Z7848 u44 44) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z475,(R (R (R Z4938 u76 76) u86 86) u90 90),Z475,Z475⟩,⟨Z1413,(R (R (R Z5599 u38 38) u96 96) u102 102),Z1413,Z1413⟩,⟨Z2384,Z6960,Z2384,Z2384⟩,(R u63 Z3271 63)⟩,⟨⟨Z711,(R (R Z5104 u90 90) u96 96),Z711,Z711⟩,⟨Z1629,(R (R Z5813 u38 38) u102 102),Z1629,Z1629⟩,⟨(R u49 Z2595 49),(R (R Z7391 u44 44) u108 108),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3874,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z988,(R (R (R (R Z5331 u38 38) u86 86) u90 90) u102 102),Z988,Z988⟩,⟨Z2025,(R Z6438 u116 116),Z2025,Z2025⟩,⟨Z2977,Z7650,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z334 79),(R Z4792 u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1291,(R Z5454 u96 96),Z1291,Z1291⟩,⟨Z2189,(R (R (R Z6801 u44 44) u88 88) u108 108),Z2189,Z2189⟩,Z3195⟩,⟨⟨(R u15 Z519 15),(R (R (R Z4968 u76 76) u90 90) u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1480,(R Z5662 u96 96),Z1480,Z1480⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6990,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3327⟩,⟨⟨(R u15 Z735 15),(R Z5147 u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1737 u38 38),Z5980,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2671,(R (R Z7439 u44 44) u108 108),Z2671,Z2671⟩,Z3635⟩⟩,⟨⟨⟨Z179,(R (R Z4272 u86 86) u96 96),Z179,Z179⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z5353 u86 86),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R Z2078 u102 102),Z6512,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R Z3015 u90 90),Z7714,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z378,(R Z4849 u96 96),Z378,Z378⟩,⟨Z1362,(R Z5509 u90 90),Z1362,Z1362⟩,⟨Z2312,(R Z6853 u116 116),Z2312,Z2312⟩,Z3223⟩,⟨⟨(R u15 Z620 15),(R (R (R Z5012 u38 38) u76 76) u102 102),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1507,(R Z5734 u96 96),Z1507,Z1507⟩,⟨(R u49 Z2509 49),(R Z7084 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3397⟩,⟨⟨(R u79 Z757 79),(R (R Z5197 u86 86) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1809,Z6052,Z1809,Z1809⟩,⟨Z2762,(R Z7503 u88 88),Z2762,Z2762⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨Z35,Z3765,Z35,Z35⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R (R (R Z5259 u38 38) u96 96) u102 102),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90)⟩,⟨Z1848,(R (R Z6274 u44 44) u108 108),Z1848,Z1848⟩,⟨(R u127 Z2850 127),(R Z7532 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4735 u76 76) u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1176 u88 88),(R Z5381 u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2136,(R (R Z6656 u44 44) u108 108),Z2136,Z2136⟩,⟨(R Z3094 u44 44),(R (R Z7777 u44 44) u108 108),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4910 u76 76) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1400,(R (R (R Z5552 u38 38) u90 90) u102 102),Z1400,Z1400⟩,⟨Z2355,(R Z6943 u116 116),Z2355,Z2355⟩,(R u127 Z3256 127)⟩,⟨⟨Z693,(R Z5076 u86 86),Z693,Z693⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5796 u38 38) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2543 49),Z7296,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3517⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3843,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z953,(R Z5317 u86 86),Z953,Z953⟩,⟨Z1923,(R Z6372 u88 88),Z1923,Z1923⟩,⟨(R u113 Z2940 113),(R (R Z7564 u88 88) u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z295 u102 102),Z4769,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1236,(R Z5403 u86 86),Z1236,Z1236⟩,⟨Z2169,Z6719,Z2169,Z2169⟩,(R u127 Z3152 127)⟩,⟨⟨Z483,(R (R Z4942 u76 76) u86 86),Z483,Z483⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z5615,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2393,Z6975,Z2393,Z2393⟩,(R u127 Z3293 127)⟩,⟨⟨Z715,(R Z5108 u90 90),Z715,Z715⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5853,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2607 49),(R (R (R Z7406 u44 44) u88 88) u108 108),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3595⟩⟩,⟨⟨⟨Z141,Z3881,Z141,Z141⟩,⟨(R u82 Z999 82),(R (R Z5339 u86 86) u90 90),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2030,Z6456,Z2030,Z2030⟩,⟨Z2989,(R (R Z7668 u44 44) u108 108),Z2989,Z2989⟩⟩,⟨⟨(R u79 Z343 79),(R Z4798 u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1298,(R (R Z5464 u38 38) u102 102),Z1298,Z1298⟩,⟨Z2229,Z6818,Z2229,Z2229⟩,Z3201⟩,⟨⟨(R u79 Z551 79),(R (R Z4977 u76 76) u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1494,(R (R (R Z5708 u38 38) u96 96) u102 102),Z1494,Z1494⟩,⟨Z2468,(R (R Z7004 u44 44) u108 108),Z2468,Z2468⟩,Z3351⟩,⟨⟨(R u79 Z744 79),(R (R Z5157 u38 38) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1763 u102 102),Z5990,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2707 49),Z7451,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3642⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R (R Z4280 u38 38) u86 86) u102 102),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1080,(R Z5359 u86 86),Z1080,Z1080⟩,⟨Z2096,Z6528,Z2096,Z2096⟩,⟨(R u63 Z3024 63),(R (R Z7726 u44 44) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z390,(R Z4858 u96 96),Z390,Z390⟩,⟨Z1370,(R Z5519 u90 90),Z1370,Z1370⟩,⟨Z2326,(R (R Z6877 u44 44) u108 108),Z2326,Z2326⟩,Z3227⟩,⟨⟨Z643,(R (R (R Z5021 u38 38) u76 76) u102 102),Z643,Z643⟩,⟨Z1511,(R (R Z5753 u38 38) u102 102),Z1511,Z1511⟩,⟨(R u49 Z2515 49),(R Z7091 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3432⟩,⟨⟨(R u15 Z761 15),(R Z5204 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1814,Z6062,Z1814,Z1814⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z7509 u88 88) u116 116),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3741,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z766 15),Z5212,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1821,(R (R Z6084 u44 44) u108 108),Z1821,Z1821⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z7518 u88 88),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z194,(R Z4312 u86 86),Z194,Z194⟩,⟨Z1091,(R (R Z5366 u86 86) u96 96),Z1091,Z1091⟩,⟨Z2112,Z6562,Z2112,Z2112⟩,⟨(R u127 Z3050 127),(R Z7738 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z402 u88 88),Z4866,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1382,(R Z5531 u90 90),Z1382,Z1382⟩,⟨Z2339,Z6894,Z2339,Z2339⟩,(R u63 Z3238 63)⟩,⟨⟨(R u79 Z656 79),(R (R (R Z5027 u38 38) u76 76) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1516,(R (R Z5759 u38 38) u102 102),Z1516,Z1516⟩,⟨(R u113 Z2525 113),Z7112,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3793,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z934,Z5269,Z934,Z934⟩,⟨(R (R Z1869 u108 108) u116 116),Z6310,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u120 (R (R Z2907 u88 88) u116 116) 120),(R (R Z7549 u88 88) u116 116),(R u120 (R (R Z2907 u88 88) u116 116) 120),(R u120 (R (R Z2907 u88 88) u116 116) 120)⟩⟩,⟨⟨Z247,(R (R Z4740 u76 76) u96 96),Z247,Z247⟩,⟨Z1184,(R (R (R Z5386 u38 38) u86 86) u102 102),Z1184,Z1184⟩,⟨Z2145,(R (R (R Z6680 u44 44) u108 108) u116 116),Z2145,Z2145⟩,⟨(R Z3119 u116 116),(R (R (R Z7824 u44 44) u108 108) u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4922 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1405,(R (R (R Z5558 u38 38) u90 90) u102 102),Z1405,Z1405⟩,⟨Z2367,(R Z6950 u88 88),Z2367,Z2367⟩,(R u127 Z3261 127)⟩,⟨⟨Z704,(R Z5082 u86 86),Z704,Z704⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5802 u38 38) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2572 113),(R Z7311 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3860,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z969 u81 81),(R Z5323 u86 86),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2003,(R Z6400 u88 88),Z2003,Z2003⟩,⟨(R u113 Z2953 113),Z7633,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z300,(R (R Z4785 u86 86) u90 90),Z300,Z300⟩,⟨Z1277,(R Z5414 u86 86),Z1277,Z1277⟩,⟨Z2182,Z6782,Z2182,Z2182⟩,(R u127 Z3164 127)⟩,⟨⟨(R Z507 u76 76),(R (R Z4948 u76 76) u86 86),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1447,(R Z5653 u96 96),Z1447,Z1447⟩,⟨(R Z2399 u102 102),Z6982,(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3318⟩,⟨⟨Z720,Z5128,Z720,Z720⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5958,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2634 113),Z7412,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3616⟩⟩,⟨⟨⟨Z161,Z4121,Z161,Z161⟩,⟨Z1025,(R Z5344 u86 86),Z1025,Z1025⟩,⟨Z2061,(R (R Z6476 u44 44) u108 108),Z2061,Z2061⟩,⟨Z3002,(R (R Z7680 u44 44) u108 108),Z3002,Z3002⟩⟩,⟨⟨Z360,(R Z4813 u90 90),Z360,Z360⟩,⟨(R Z1310 u18 18),(R (R Z5475 u38 38) u102 102),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R Z2238 u108 108),Z6837,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3214⟩,⟨⟨Z579,(R (R (R Z4993 u38 38) u76 76) u102 102),Z579,Z579⟩,⟨Z1500,(R (R (R Z5717 u38 38) u96 96) u102 102),Z1500,Z1500⟩,⟨Z2478,(R Z7034 u116 116),Z2478,Z2478⟩,Z3372⟩,⟨⟨(R u79 Z749 79),(R (R Z5163 u38 38) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1788,(R (R Z6010 u44 44) u108 108),Z1788,Z1788⟩,⟨(R u113 Z2733 113),Z7488,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3758,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z788 79),Z5221,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1828,Z6100,Z1828,Z1828⟩,⟨(R u127 (R u120 Z2834 120) 127),(R Z7522 u88 88),(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩⟩,⟨⟨(R u1 Z212 1),(R (R (R Z4517 u38 38) u96 96) u102 102),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1130,(R (R Z5371 u86 86) u96 96),Z1130,Z1130⟩,⟨Z2119,(R (R Z6584 u44 44) u108 108),Z2119,Z2119⟩,⟨(R u127 Z3061 127),(R (R Z7759 u44 44) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z406,(R (R Z4870 u38 38) u102 102),Z406,Z406⟩,⟨Z1392,(R (R Z5538 u90 90) u96 96),Z1392,Z1392⟩,⟨Z2345,Z6930,Z2345,Z2345⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z660 79),(R Z5057 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1520,Z5785,Z1520,Z1520⟩,⟨(R u113 Z2530 113),(R (R Z7123 u44 44) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3800,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z940,(R (R Z5281 u38 38) u102 102),Z940,Z940⟩,⟨(R Z1894 u38 38),Z6348,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u120 (R (R Z2911 u88 88) u116 116) 120),(R Z7556 u88 88),(R u120 (R (R Z2911 u88 88) u116 116) 120),(R u120 (R (R Z2911 u88 88) u116 116) 120)⟩⟩,⟨⟨Z268,(R Z4749 u76 76),Z268,Z268⟩,⟨Z1190,(R Z5393 u86 86),Z1190,Z1190⟩,⟨Z2155,(R (R Z6688 u44 44) u108 108),Z2155,Z2155⟩,⟨(R (R Z3123 u108 108) u116 116),(R (R Z7845 u44 44) u108 108),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z471,(R (R (R Z4928 u38 38) u76 76) u102 102),Z471,Z471⟩,⟨Z1410,(R Z5566 u90 90),Z1410,Z1410⟩,⟨Z2378,(R (R Z6956 u88 88) u116 116),Z2378,Z2378⟩,(R u63 Z3267 63)⟩,⟨⟨Z708,(R (R Z5093 u38 38) u102 102),Z708,Z708⟩,⟨Z1623,(R (R Z5809 u38 38) u102 102),Z1623,Z1623⟩,⟨(R u113 (R u82 Z2576 82) 113),(R (R Z7338 u44 44) u108 108),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3866,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z978,(R (R Z5328 u86 86) u90 90),Z978,Z978⟩,⟨Z2009,Z6428,Z2009,Z2009⟩,⟨Z2961,Z7641,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z320 15),(R Z4789 u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z5424 u90 90),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R Z2186 u108 108),(R Z6795 u88 88),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3182⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R (R Z4957 u38 38) u76 76) u102 102),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1471,(R Z5657 u96 96),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6987 u44 44) u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3322⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5139 u38 38) u96 96) u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1734 u38 38),(R Z5974 u88 88),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2667,Z7434,Z2667,Z2667⟩,Z3620⟩⟩,⟨⟨⟨Z173,(R Z4256 u86 86),Z173,Z173⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z5350 u86 86),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u120 Z2073 120),Z6496,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z3012,(R Z7694 u116 116),Z3012,Z3012⟩⟩,⟨⟨Z372,Z4828,Z372,Z372⟩,⟨Z1343,(R (R Z5480 u38 38) u102 102),Z1343,Z1343⟩,⟨Z2300,(R Z6845 u116 116),Z2300,Z2300⟩,Z3220⟩,⟨⟨(R Z590 u44 44),(R (R Z5008 u76 76) u96 96),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1504,(R (R (R Z5721 u38 38) u96 96) u102 102),Z1504,Z1504⟩,⟨(R Z2502 u108 108),Z7071,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3392⟩,⟨⟨(R u79 Z753 79),(R (R Z5194 u86 86) u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1799,Z6030,Z1799,Z1799⟩,⟨(R u113 Z2744 113),(R (R (R Z7496 u44 44) u88 88) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3762,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5236 u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1837,(R (R Z6150 u44 44) u108 108),Z1837,Z1837⟩,⟨(R u127 Z2846 127),(R (R Z7528 u88 88) u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4555 u38 38) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1167,(R Z5375 u86 86),Z1167,Z1167⟩,⟨Z2133,Z6628,Z2133,Z2133⟩,⟨Z3082,(R Z7766 u116 116),Z3082,Z3082⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4875 u38 38) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1397,(R Z5544 u90 90),Z1397,Z1397⟩,⟨Z2351,Z6936,Z2351,Z2351⟩,(R u127 Z3253 127)⟩,⟨⟨Z690,(R Z5073 u86 86),Z690,Z690⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z5792 u38 38) u102 102),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z7163 u44 44) u108 108),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3817,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z950,(R Z5314 u86 86),Z950,Z950⟩,⟨(R Z1919 u102 102),(R Z6360 u88 88),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2927 49),(R (R (R Z7560 u44 44) u88 88) u108 108),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z275,Z4758,Z275,Z275⟩,⟨Z1199,(R Z5399 u86 86),Z1199,Z1199⟩,⟨(R Z2162 u44 44),Z6712,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u63 Z3128 63),(R Z7852 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z478,(R (R Z4939 u76 76) u86 86),Z478,Z478⟩,⟨Z1414,(R Z5604 u96 96),Z1414,Z1414⟩,⟨Z2386,Z6971,Z2386,Z2386⟩,(R u63 Z3274 63)⟩,⟨⟨Z712,(R Z5105 u90 90),Z712,Z712⟩,⟨Z1630,(R (R Z5816 u38 38) u102 102),Z1630,Z1630⟩,⟨(R u49 Z2596 49),(R Z7399 u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3875,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z989,(R (R Z5332 u86 86) u90 90),Z989,Z989⟩,⟨Z2027,Z6444,Z2027,Z2027⟩,⟨Z2978,Z7651,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z335 79),(R Z4793 u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1292,(R (R (R Z5455 u38 38) u96 96) u102 102),Z1292,Z1292⟩,⟨(R Z2211 u44 44),(R Z6802 u88 88),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3197⟩,⟨⟨(R u15 Z525 15),(R (R Z4969 u76 76) u90 90),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1481,(R (R Z5663 u38 38) u102 102),Z1481,Z1481⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6991,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3328⟩,⟨⟨(R u15 Z741 15),(R (R Z5148 u38 38) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1759 u102 102),Z5982,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2672 u56 56),(R Z7441 u116 116),(R Z2672 u56 56),(R Z2672 u56 56)⟩,Z3637⟩⟩,⟨⟨⟨Z183,(R Z4273 u86 86),Z183,Z183⟩,⟨(R Z1075 u81 81),(R (R (R Z5354 u38 38) u86 86) u102 102),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2083,(R (R Z6514 u44 44) u108 108),Z2083,Z2083⟩,⟨(R Z3016 u90 90),Z7716,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z380,(R (R (R Z4850 u38 38) u96 96) u102 102),Z380,Z380⟩,⟨Z1364,(R (R Z5510 u90 90) u96 96),Z1364,Z1364⟩,⟨Z2314,(R (R Z6864 u44 44) u108 108),Z2314,Z2314⟩,Z3224⟩,⟨⟨(R u15 Z621 15),(R Z5014 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1508,(R Z5736 u96 96),Z1508,Z1508⟩,⟨(R u49 Z2510 49),(R Z7085 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3417⟩,⟨⟨Z758,(R Z5198 u86 86),Z758,Z758⟩,⟨Z1810,Z6054,Z1810,Z1810⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z7505 u88 88),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3767,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R Z5264 u96 96),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨Z1851,(R (R Z6276 u44 44) u108 108),Z1851,Z1851⟩,⟨(R u127 Z2852 127),(R (R (R Z7534 u44 44) u88 88) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4736 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1177 u88 88),(R (R (R Z5382 u38 38) u86 86) u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2141,Z6672,Z2141,Z2141⟩,⟨(R Z3096 u44 44),(R Z7779 u116 116),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4911 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1401,(R (R (R Z5553 u38 38) u90 90) u102 102),Z1401,Z1401⟩,⟨Z2358,Z6944,Z2358,Z2358⟩,(R u127 Z3257 127)⟩,⟨⟨Z694,(R (R Z5077 u86 86) u96 96),Z694,Z694⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5797 u38 38) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2544 49),Z7305,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3536⟩⟩,⟨⟨⟨Z88,Z3847,Z88,Z88⟩,⟨(R Z964 u81 81),(R (R (R Z5318 u38 38) u86 86) u102 102),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z1977,(R Z6380 u88 88),Z1977,Z1977⟩,⟨(R u113 Z2943 113),(R Z7566 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4773 u96 96),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1259,(R Z5404 u86 86),Z1259,Z1259⟩,⟨Z2170,Z6720,Z2170,Z2170⟩,(R u127 Z3153 127)⟩,⟨⟨Z484,(R (R (R (R Z4943 u38 38) u76 76) u86 86) u102 102),Z484,Z484⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R Z5621 u38 38) u102 102),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R Z2395 u102 102),(R (R Z6977 u44 44) u108 108),(R Z2395 u102 102),(R Z2395 u102 102)⟩,(R u127 (R u120 Z3295 120) 127)⟩,⟨⟨Z716,(R Z5111 u90 90),Z716,Z716⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5934 u44 44) u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2609 49),(R Z7407 u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3596⟩⟩,⟨⟨⟨Z146,Z3885,Z146,Z146⟩,⟨Z1004,(R Z5340 u86 86),Z1004,Z1004⟩,⟨Z2035,Z6458,Z2035,Z2035⟩,⟨Z2990,(R (R Z7673 u44 44) u108 108),Z2990,Z2990⟩⟩,⟨⟨(R u79 Z344 79),(R Z4802 u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1300,Z5466,Z1300,Z1300⟩,⟨Z2230,Z6822,Z2230,Z2230⟩,Z3208⟩,⟨⟨(R u79 Z555 79),(R (R Z4980 u76 76) u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1495,(R Z5710 u96 96),Z1495,Z1495⟩,⟨Z2469,Z7018,Z2469,Z2469⟩,Z3352⟩,⟨⟨(R u79 Z745 79),(R (R Z5158 u38 38) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1765,Z5992,Z1765,Z1765⟩,⟨(R u49 Z2719 49),Z7472,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3649⟩⟩,⟨⟨⟨Z190,(R Z4284 u86 86),Z190,Z190⟩,⟨Z1084,(R Z5362 u86 86),Z1084,Z1084⟩,⟨Z2104,Z6534,Z2104,Z2104⟩,⟨(R u63 Z3025 63),(R Z7730 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z392,(R (R Z4859 u38 38) u102 102),Z392,Z392⟩,⟨Z1371,(R Z5520 u90 90),Z1371,Z1371⟩,⟨Z2327,Z6886,Z2327,Z2327⟩,Z3228⟩,⟨⟨(R u79 Z645 79),(R (R (R Z5022 u38 38) u76 76) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1512,(R (R Z5754 u38 38) u102 102),Z1512,Z1512⟩,⟨(R u49 Z2518 49),(R Z7093 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3434⟩,⟨⟨(R u15 Z762 15),(R Z5206 u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1815,Z6064,Z1815,Z1815⟩,⟨(R Z2778 u38 38),(R Z7510 u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3719⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26159 ok26159)
