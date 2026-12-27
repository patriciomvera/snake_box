import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1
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
private def s40379 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139104664527069) (lf 127556167467056) (lf 57349)) (node (lf 516123) (lf 1080943082922598416) (lf 8117450179329202356244) (lf 516123)) (node (lf 1564859) (lf 783709901133545496) (lf 1564859) (lf 1564859)) (node (lf 1925351) (lf 1116998268757999680) (lf 1925351) (lf 1925351))) (node (node (lf 9739988966106397196292) (lf 3293453) (lf 1004423676470984774) (lf 9739988966106397196292)) (node (lf 12282355879) (lf 131952334995500) (lf 8707691956389057855526) (lf 12282355879)) (node (lf 1053962173196812426) (lf 85768349777948) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16712016101) (lf 74773166424072) (lf 16712016101) (lf 16712016101))) (node (node (lf 1187857) (lf 3391803) (lf 7748299118475156291592) (lf 1187857)) (node (lf 855780147877691534) (lf 1080977173353726030) (lf 7453367409167124955186) (lf 855780147877691534)) (node (lf 120410953375891) (lf 864793387331960876) (lf 120410953375891) (lf 120410953375891)) (node (lf 7584161841) (lf 1099000914021089292) (lf 7584161841) (lf 7584161841))) (node (node (lf 18143619751945) (lf 3211631) (lf 1062926485121531916) (lf 18143619751945)) (node (lf 93696104730988573316399126) (lf 1116971880478507024) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 104576584825608357357961290) (lf 9150666020136072118318) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16577880279) (lf 1062954526426628132) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1335435) (lf 115457138689183988937637950) (lf 1062954527366152242) (lf 1335435)) (node (lf 1237135) (lf 927848735823216664) (lf 6272640672762163413028) (lf 1237135)) (node (lf 1614019) (lf 8855220865286147522584) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 9298239990318203011150) (lf 7315693637) (lf 7315693637))) (node (node (lf 5033271307) (lf 3473693) (lf 1062960575552520266) (lf 5033271307)) (node (lf 101166211170440) (lf 981891932828155950) (lf 8707691958588081111082) (lf 101166211170440)) (node (lf 761869) (lf 9297978754052024352796) (lf 761869) (lf 761869)) (node (lf 16040943787) (lf 990896930509520904) (lf 16040943787) (lf 16040943787))) (node (node (lf 3422724115) (lf 3342661) (lf 1044909887320358920) (lf 3422724115)) (node (lf 11216124835161333678124) (lf 1080983770423492698) (lf 8707746009480191049784) (lf 11216124835161333678124)) (node (lf 64327672045589) (lf 116554675683372) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577896691) (lf 1004410478975811604) (lf 16577896691) (lf 16577896691))) (node (node (lf 1269787) (lf 3539321) (lf 8707754992490189996044) (lf 1269787)) (node (lf 1405189058262908952) (lf 9297978747454954586128) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 53332555816989) (lf 9150512902146787754038) (lf 53332555816989) (lf 53332555816989)) (node (lf 13872528070710259417144) (lf 891817740720455718) (lf 13872528070710259417144) (lf 13872528070710259417144)))) (node (node (node (lf 9463472261) (lf 8658067577) (lf 1098983324787834936) (lf 9463472261)) (node (lf 6510092321) (lf 837759151358033948) (lf 1044925280483147812) (lf 6510092321)) (node (lf 12027736550504384708614) (lf 8043645190834743672856) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1892455) (lf 1117012562409160794) (lf 1892455) (lf 1892455))) (node (node (lf 1946296333) (lf 3211559) (lf 1099000918718709842) (lf 1946296333)) (node (lf 1053937981793255562) (lf 107214598307894) (lf 909828284765110320) (lf 1053937981793255562)) (node (lf 1071978770998050958) (lf 9150539909450900865052) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1135039063399416036) (lf 860278797688422412) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 46731190542357) (lf 3277139) (lf 7231790286609372577804) (lf 46731190542357)) (node (lf 133602945163411) (lf 6420151563962208682000) (lf 9002956971651933814852) (lf 133602945163411)) (node (lf 16443416773) (lf 7084369475098456277038) (lf 16443416773) (lf 16443416773)) (node (lf 66528306045013) (lf 1062930883168428052) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1286173) (lf 107214597963811) (lf 8117306064141126238228) (lf 1286173)) (node (lf 12953526425) (lf 8043708236831480463376) (lf 12953526425) (lf 12953526425)) (node (lf 8389369885) (lf 864793389479493690) (lf 8389369885) (lf 8389369885)) (node (lf 2056315) (lf 860288695306485802) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2617368583) (lf 1157563659344281792) (lf 1044942872669577284) (lf 2617368583)) (node (lf 1466531) (lf 100066497314860) (lf 8707773020082839044132) (lf 1466531)) (node (lf 127556637982856) (lf 8855401009271242670104) (lf 127556637982856) (lf 127556637982856)) (node (lf 1908841) (lf 122610311200831) (lf 1908841) (lf 1908841))) (node (node (lf 5301739535) (lf 3211569) (lf 1099008059235991647) (lf 5301739535)) (node (lf 11068532857727317475340) (lf 954868679756505152) (lf 1098987168514752560) (lf 11068532857727317475340)) (node (lf 63227757764691) (lf 954858784151683116) (lf 63227757764691) (lf 63227757764691)) (node (lf 16175194319) (lf 1004411577950584844) (lf 16175194319) (lf 16175194319))) (node (node (lf 1677910035) (lf 3408225) (lf 765688905688498188) (lf 1677910035)) (node (lf 12416491669) (lf 7600761199080276983824) (lf 9003074078436385194076) (lf 12416491669)) (node (lf 14430036119) (lf 9298023799943902789678) (lf 14430036119) (lf 14430036119)) (node (lf 139104664461525) (lf 882795693293994020) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10805813397) (lf 878301992559493136) (lf 990873288056373268) (lf 10805813397)) (node (lf 12953542813) (lf 1116971880478933008) (lf 12953542813) (lf 12953542813)) (node (lf 1827035) (lf 8855365002464456196160) (lf 1827035) (lf 1827035)) (node (lf 68727732084845) (lf 1098983323848310826) (lf 68727732084845) (lf 68727732084845))))) (node (node (node (node (lf 155655) (lf 9445872513900345131228) (lf 134153237332016) (lf 155655)) (node (lf 778263) (lf 1116982327450206224) (lf 9002902902068126203924) (lf 778263)) (node (lf 11806208975238511067168) (lf 927825091356885016) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1990891) (lf 9298276011418640646208) (lf 1990891) (lf 1990891))) (node (node (lf 1188963496839159812) (lf 3178773) (lf 1062958370959122502) (lf 1188963496839159812)) (node (lf 15503646887) (lf 138549404860460) (lf 828755793683021866) (lf 15503646887)) (node (lf 893003) (lf 7084333436405832597532) (lf 893003) (lf 893003)) (node (lf 1974505) (lf 860288693024784392) (lf 1974505) (lf 1974505))) (node (node (lf 3288473609) (lf 3350935) (lf 8707601867903835865096) (lf 3288473609)) (node (lf 8781505959233624260750) (lf 116559172075604) (lf 9002893911361545863218) (lf 8781505959233624260750)) (node (lf 8929188018558074372242) (lf 954868679756480556) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1153054011731837160) (lf 860278798225293332) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10330320810210796666888) (lf 3482023) (lf 9002812825677532119052) (lf 10330320810210796666888)) (node (lf 135801968418983) (lf 7084333429808762830864) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003542139083) (lf 8043618185729653817398) (lf 138003542139083) (lf 138003542139083)) (node (lf 16577650871) (lf 1098968476817285156) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 7158066364012550996100) (lf 2105567) (lf 882810542673657912) (lf 7158066364012550996100)) (node (lf 1826959) (lf 89620398997528) (lf 6789167521225479897124) (lf 1826959)) (node (lf 1613893) (lf 7822239225953552613400) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 9150566961834990714964) (lf 6778560549) (lf 6778560549))) (node (node (lf 9597722763) (lf 3408159) (lf 1098989367538212938) (lf 9597722763)) (node (lf 127555698213000) (lf 1080971124630487086) (lf 9003001993354556440618) (lf 127555698213000)) (node (lf 7315431437) (lf 7822284264148849655836) (lf 7315431437) (lf 7315431437)) (node (lf 9224444023324234301610) (lf 1062954524547579912) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10134659219) (lf 3260743) (lf 9002812823478508863496) (lf 10134659219)) (node (lf 32439284424723) (lf 131952334995552) (lf 9002956965054864048184) (lf 32439284424723)) (node (lf 14295916741) (lf 981902372551442476) (lf 14295916741) (lf 14295916741)) (node (lf 16577880275) (lf 909832138022010900) (lf 16577880275) (lf 16577880275))) (node (node (lf 3959644179) (lf 3391869) (lf 8560235083095773691916) (lf 3959644179)) (node (lf 12416639129) (lf 8855274904083629555728) (lf 12416639129) (lf 12416639129)) (node (lf 8389369947) (lf 9150539923744552026166) (lf 8389369947) (lf 8389369947)) (node (lf 136905775554745) (lf 945860936248999974) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 10000375941) (lf 8658034801) (lf 1004411581708681284) (lf 10000375941)) (node (lf 10805780625) (lf 954870333855924252) (lf 9002812838871671652388) (lf 10805780625)) (node (lf 127008023109831) (lf 7822347312344609701912) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047274535) (lf 1117024657037197408) (lf 7047274535) (lf 7047274535))) (node (node (lf 80999653353768227677749252) (lf 3195179) (lf 1062970471157170268) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 1135007172595253302) (lf 1062950674377408560) (lf 26941055131661)) (node (lf 925775) (lf 8855419025868775440412) (lf 925775) (lf 925775)) (node (lf 138554371817700) (lf 1004396184787566604) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 10182981046450943836164) (lf 3359063) (lf 8707529812508821061644) (lf 10182981046450943836164)) (node (lf 12416606373) (lf 7600743184681767469072) (lf 9003056050843736145988) (lf 12416606373)) (node (lf 121510330671253) (lf 9150404811357684154414) (lf 121510330671253) (lf 121510330671253)) (node (lf 13724918087124272316500) (lf 1099000914557960212) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 51129237020685) (lf 10939531331) (lf 9002758786880050085908) (lf 51129237020685)) (node (lf 32439015923739) (lf 9298086833846011674640) (lf 32439015923739) (lf 32439015923739)) (node (lf 139103053717661) (lf 927843784262795322) (lf 139103053717661) (lf 139103053717661)) (node (lf 8389615675) (lf 1004410480452206634) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 4765048839) (lf 3219847) (lf 1062972120760156228) (lf 4765048839)) (node (lf 10773348923200854310916) (lf 105557613084716) (lf 9003056033251550101540) (lf 10773348923200854310916)) (node (lf 5302214667) (lf 9150566928849641881624) (lf 5302214667) (lf 5302214667)) (node (lf 1621361843598311524) (lf 630578720997998600) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 5301723143) (lf 3162419) (lf 6272523563778688778248) (lf 5301723143)) (node (lf 26941189316623) (lf 1080971125838446656) (lf 1062960569982206000) (lf 26941189316623)) (node (lf 102158438020456222141603906) (lf 1080959575597105196) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16040911055) (lf 945832893937762316) (lf 16040911055) (lf 16040911055))) (node (node (lf 5838921751) (lf 3539297) (lf 7305676342096147333132) (lf 5838921751)) (node (lf 2007205) (lf 8855139796094808195088) (lf 2007205) (lf 2007205)) (node (lf 14430150809) (lf 8855364992568851546158) (lf 14430150809) (lf 14430150809)) (node (lf 2023543) (lf 1004411579561197604) (lf 2023543) (lf 2023543))) (node (node (lf 14832378013) (lf 878304191582781456) (lf 7231925398996240449556) (lf 14832378013)) (node (lf 16980074653) (lf 9298275985030361579536) (lf 16980074653) (lf 16980074653)) (node (lf 843877) (lf 954868680561950784) (lf 843877) (lf 843877)) (node (lf 14020102025499227619436) (lf 107764957872176) (lf 14020102025499227619436) (lf 14020102025499227619436))))) (node (node (node (node (lf 1138821) (lf 1056863) (lf 1004410480989077554) (lf 1138821)) (node (lf 1319063) (lf 878287699444989976) (lf 8707809040083765051412) (lf 1319063)) (node (lf 96718788228421268019740704) (lf 1116976278525018136) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1990819) (lf 8855392031758801862734) (lf 1990819) (lf 1990819))) (node (node (lf 10268778629) (lf 3326229) (lf 1099000917913403462) (lf 10268778629)) (node (lf 15637733541) (lf 837765199141748782) (lf 1044928579018031146) (lf 15637733541)) (node (lf 5033730061) (lf 8855220867485170778140) (lf 5033730061) (lf 5033730061)) (node (lf 7315742795) (lf 1004410478170505224) (lf 7315742795) (lf 7315742795))) (node (node (lf 720655664502898824) (lf 3473729) (lf 8117333079141820743688) (lf 720655664502898824)) (node (lf 35737416622097) (lf 981902379597906006) (lf 9003001997752602951730) (lf 35737416622097)) (node (lf 51132995625029) (lf 1080969471201902636) (lf 51132995625029) (lf 51132995625029)) (node (lf 140753663541480) (lf 105013292957716) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10268893321) (lf 3277173) (lf 8560117989505461846028) (lf 10268893321)) (node (lf 9076653869361651826838) (lf 9150368766067990708240) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191345281055680184474) (lf 8043645207327418089526) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 66528440393785) (lf 105014500917286) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 2483101701) (lf 2056383) (lf 1004411580903374904) (lf 2483101701)) (node (lf 2214830097) (lf 1116999920173121560) (lf 8707628904894762926116) (lf 2214830097)) (node (lf 15369674949) (lf 9150404799263056248856) (lf 15369674949) (lf 15369674949)) (node (lf 15638241445) (lf 1135023662652194900) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476787339) (lf 3522847) (lf 1004423677276291154) (lf 11476787339)) (node (lf 58827831894059) (lf 1135014320159031342) (lf 882803388063301680) (lf 58827831894059)) (node (lf 7449731143) (lf 9150449837458353291292) (lf 7449731143) (lf 7449731143)) (node (lf 8389501035) (lf 1098953083654496264) (lf 8389501035) (lf 8389501035))) (node (node (lf 12013723795) (lf 3195211) (lf 7748515291257270468616) (lf 12013723795)) (node (lf 11289920813158002606098) (lf 138549404860512) (lf 9003074058645175894072) (lf 11289920813158002606098)) (node (lf 134705007206611) (lf 1080983764853276716) (lf 134705007206611) (lf 134705007206611)) (node (lf 16309182643) (lf 945837291984273428) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537361555) (lf 3539325) (lf 8707908114877520871436) (lf 10537361555)) (node (lf 136902151184567) (lf 7896071233846752313360) (lf 136902151184567) (lf 136902151184567)) (node (lf 68725987057749) (lf 981884780768084022) (lf 68725987057749) (lf 68725987057749)) (node (lf 17249018101) (lf 1044940128051331110) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 13221666949) (lf 8657969217) (lf 1004413780731969604) (lf 13221666949)) (node (lf 1335331) (lf 107212853477404) (lf 7453367401470543560740) (lf 1335331)) (node (lf 13356277897) (lf 8855364980474223640600) (lf 13356277897) (lf 13356277897)) (node (lf 16577798375) (lf 105012756471820) (lf 16577798375) (lf 16577798375))) (node (node (lf 702640716170477700) (lf 3440941) (lf 1098999263142862940) (lf 702640716170477700)) (node (lf 59926403964941) (lf 954870335869190202) (lf 945863679390810160) (lf 59926403964941)) (node (lf 7583948817) (lf 1116978477548699676) (lf 7583948817) (lf 7583948817)) (node (lf 7584210991) (lf 1004400582834143244) (lf 7584210991) (lf 7584210991))) (node (node (lf 10537345173) (lf 3539287) (lf 6789140486433576091660) (lf 10537345173)) (node (lf 1466517) (lf 8855121781696298680336) (lf 8560280153176907939914) (lf 1466517)) (node (lf 1761367) (lf 837765194645454894) (lf 1761367) (lf 1761367)) (node (lf 139104664576213) (lf 105014366699556) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10478164982626875817996) (lf 878285499884830736) (lf 8707628896098669903892) (lf 10478164982626875817996)) (node (lf 11585104751532957843482) (lf 9298113855443775946768) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 138553297944732) (lf 8855419042361449857082) (lf 138553297944732) (lf 138553297944732)) (node (lf 16980599019) (lf 1004413778987139114) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 13355786375) (lf 3318163) (lf 909835989198389318) (lf 13355786375)) (node (lf 1876133) (lf 116561319460908) (lf 8707628905994274553894) (lf 1876133)) (node (lf 58829979607051) (lf 1134990677303361560) (lf 58829979607051) (lf 58829979607051)) (node (lf 16175145191) (lf 1004384089891045384) (lf 16175145191) (lf 16175145191))) (node (node (lf 11745239183) (lf 3326259) (lf 8117197971152999383048) (lf 11745239183)) (node (lf 91276186993368266130636814) (lf 1135012667535679552) (lf 1044956066809086000) (lf 91276186993368266130636814)) (node (lf 102158438020456222074355730) (lf 864791188308672556) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1974385) (lf 1004423672578670604) (lf 1974385) (lf 1974385))) (node (node (lf 12282159251) (lf 3309923) (lf 9002776796880513089548) (lf 12282159251)) (node (lf 1499191) (lf 837748699420786704) (lf 1499191) (lf 1499191)) (node (lf 1745049) (lf 8855392014166615818286) (lf 1745049) (lf 1745049)) (node (lf 8121147447) (lf 945860936114782244) (lf 8121147447) (lf 8121147447))) (node (node (lf 14832345229) (lf 927848735286345744) (lf 7305739396888977145876) (lf 14832345229)) (node (lf 2072733) (lf 7084252369413516525592) (lf 2072733) (lf 2072733)) (node (lf 876647) (lf 963875879816708160) (lf 876647) (lf 876647)) (node (lf 139105067245789) (lf 122608834625584) (lf 139105067245789) (lf 139105067245789))))) (node (node (node (node (lf 1138823) (lf 974959) (lf 945860937054306354) (lf 1138823)) (node (lf 1269911) (lf 819744752580083736) (lf 9003001981259928535060) (lf 1269911)) (node (lf 565315) (lf 7084333434206809341976) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 1080977167783559246) (lf 7852597349) (lf 7852597349))) (node (node (lf 1187977) (lf 3490073) (lf 1004423676739420234) (lf 1187977)) (node (lf 12416491657) (lf 927837191689322542) (lf 9002812842170206535722) (lf 12416491657)) (node (lf 761925) (lf 8043600157037493141532) (lf 761925) (lf 761925)) (node (lf 16846266603) (lf 909832137216704520) (lf 16846266603) (lf 16846266603))) (node (node (lf 87970662170760) (lf 3178821) (lf 882780298319101960) (lf 87970662170760)) (node (lf 62126769446957) (lf 1117010368419266646) (lf 7305793459875714990136) (lf 62126769446957)) (node (lf 46734814781461) (lf 113256140750892) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852679219) (lf 860288693830090772) (lf 7852679219) (lf 7852679219))) (node (node (lf 12416393365) (lf 3375481) (lf 8117450174931155845132) (lf 12416393365)) (node (lf 66524816023607) (lf 7600878292670588829712) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810525) (lf 9298023804341949300790) (lf 1810525) (lf 1810525)) (node (lf 66528306077753) (lf 860288695038050342) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 4630618117) (lf 1958111) (lf 990896933730746424) (lf 4630618117)) (node (lf 4362346521) (lf 107212853051420) (lf 882795691481890852) (lf 4362346521)) (node (lf 47834057990151) (lf 8855274908481676066840) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443547845) (lf 1080981565830070358) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624500363) (lf 3260709) (lf 1062964968028889170) (lf 13624500363)) (node (lf 129205167055019) (lf 954870335600754742) (lf 1062947375842476080) (lf 129205167055019)) (node (lf 131405532717199) (lf 9150512887853136592924) (lf 131405532717199) (lf 131405532717199)) (node (lf 8389500973) (lf 1004384090159480844) (lf 8389500973) (lf 8389500973))) (node (node (lf 7748434236364146507923) (lf 3293521) (lf 6051198665889813790732) (lf 7748434236364146507923)) (node (lf 16308953267) (lf 1135043456478969976) (lf 8707773037675025088580) (lf 16308953267)) (node (lf 134704470319253) (lf 1117024657037197356) (lf 134704470319253) (lf 134704470319253)) (node (lf 66528306159701) (lf 1004423673115541524) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 14698111123) (lf 3441023) (lf 738671705970737172) (lf 14698111123)) (node (lf 12953526425) (lf 9150449830861283524624) (lf 12953526425) (lf 12953526425)) (node (lf 68725987057693) (lf 1116992771199860790) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249018089) (lf 1099000915765919782) (lf 17249018089) (lf 17249018089)))) (node (node (node (lf 1006706695) (lf 17249050817) (lf 990899682979577924) (lf 1006706695)) (node (lf 417827) (lf 1134996726765027356) (lf 8707745998485074772004) (lf 417827)) (node (lf 1908933) (lf 8855392002071987912728) (lf 1908933) (lf 1908933)) (node (lf 16040911015) (lf 105015306608690) (lf 16040911015) (lf 16040911015))) (node (node (lf 85771571798148) (lf 3408175) (lf 1062977070374420584) (lf 85771571798148)) (node (lf 59926403915789) (lf 1116999922454822970) (lf 1098986069003108400) (lf 59926403915789)) (node (lf 7584096273) (lf 819750793317302316) (lf 7584096273) (lf 7584096273)) (node (lf 7449731119) (lf 882782499154460684) (lf 7449731119) (lf 7449731119))) (node (node (lf 14295474325) (lf 3490139) (lf 9002749775282748817420) (lf 14295474325)) (node (lf 16443138197) (lf 6420169578360718196752) (lf 8707854110164899299410) (lf 16443138197)) (node (lf 14430134471) (lf 8043645202929371578414) (lf 14430134471) (lf 14430134471)) (node (lf 139104933028053) (lf 1004400584444756004) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10537361557) (lf 107212047745040) (lf 882786895388868628) (lf 10537361557)) (node (lf 16845856939) (lf 981863890047156240) (lf 16845856939) (lf 16845856939)) (node (lf 794719) (lf 9150666026733141884986) (lf 794719) (lf 794719)) (node (lf 16846250203) (lf 1004423674591936554) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 13356032135) (lf 3211529) (lf 945864779774967878) (lf 13356032135)) (node (lf 10846928735012479320070) (lf 10939531308) (lf 1044926379994775590) (lf 10846928735012479320070)) (node (lf 129206509461643) (lf 819740897712635932) (lf 129206509461643) (lf 129206509461643)) (node (lf 136905372803301) (lf 860278797419986952) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11745222791) (lf 3211577) (lf 6051198663690790535176) (lf 11745222791)) (node (lf 96218744414351) (lf 981897981551394894) (lf 1099005860212703280) (lf 96218744414351)) (node (lf 133605361361107) (lf 100062001020972) (lf 133605361361107) (lf 133605361361107)) (node (lf 70926084186217) (lf 1062926485121916940) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 14429905047) (lf 3260777) (lf 891789696731316236) (lf 14429905047)) (node (lf 31339772698647) (lf 963849490866208784) (lf 31339772698647) (lf 31339772698647)) (node (lf 1794139) (lf 8855419035764380090414) (lf 1794139) (lf 1794139)) (node (lf 16712130803) (lf 990882084351082532) (lf 16712130803) (lf 16712130803))) (node (node (lf 270351) (lf 981874338628845584) (lf 8560117993903508357140) (lf 270351)) (node (lf 516155) (lf 702645111196188696) (lf 516155) (lf 516155)) (node (lf 1925349) (lf 981890278326222912) (lf 1925349) (lf 1925349)) (node (lf 141304224719069) (lf 122609640030256) (lf 141304224719069) (lf 141304224719069)))))) (node (node (node (node (node (lf 155653) (lf 16980549869) (lf 127550328922160) (lf 155653)) (node (lf 778267) (lf 1080953530431176720) (lf 8560172037099036901396) (lf 778267)) (node (lf 1564855) (lf 819738698689380376) (lf 1564855) (lf 1564855)) (node (lf 1990887) (lf 1135012667535917120) (lf 1990887) (lf 1990887))) (node (node (lf 1188959098322862084) (lf 3375377) (lf 1044943978019749958) (lf 1188959098322862084)) (node (lf 11745419399) (lf 131954482479148) (lf 7453367402570055188518) (lf 11745419399)) (node (lf 8634058124478159274122) (lf 1080949679992438812) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1908965) (lf 122604673695752) (lf 1908965) (lf 1908965))) (node (node (lf 26939175837705) (lf 3440955) (lf 9002677715489687502856) (lf 26939175837705)) (node (lf 1071961176664260774) (lf 1117005970372755534) (lf 7748515314347014651954) (lf 1071961176664260774)) (node (lf 133605092909203) (lf 102261024309292) (lf 133605092909203) (lf 133605092909203)) (node (lf 111225898279995991999184944) (lf 860277698713649172) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 31338296188949) (lf 3285391) (lf 1098955282677366796) (lf 31338296188949)) (node (lf 101717107957927) (lf 1134986279256424464) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357961242) (lf 9298239972726016966702) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577880247) (lf 1062939679261450276) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1597579) (lf 2105595) (lf 1062972119552196658) (lf 1597579)) (node (lf 1564823) (lf 963859940656201752) (lf 747687701318516772) (lf 1564823)) (node (lf 1630403) (lf 9150368770466037219352) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 963886874932985940) (lf 7315693605) (lf 7315693605))) (node (node (lf 2885804043) (lf 3490077) (lf 1062960569982378058) (lf 2885804043)) (node (lf 127555698213028) (lf 95668451147822) (lf 8707755008982864412714) (lf 127555698213028)) (node (lf 892941) (lf 837755299040804892) (lf 892941) (lf 892941)) (node (lf 16846250187) (lf 1004423672310235144) (lf 16846250187) (lf 16846250187))) (node (node (lf 5570207763) (lf 3162439) (lf 1062924286098276360) (lf 5570207763)) (node (lf 11216124835161333678096) (lf 1117012567442522202) (lf 9002893914660080746552) (lf 11216124835161333678096)) (node (lf 64327135043605) (lf 1080980466318344236) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846332147) (lf 891817739512496148) (lf 16846332147) (lf 16846332147))) (node (node (lf 1946378259) (lf 3187075) (lf 8117477196528920117260) (lf 1946378259)) (node (lf 1405189058732695576) (lf 7084387473004291375120) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 6241869909) (lf 8043735279319965663286) (lf 6241869909) (lf 6241869909)) (node (lf 13872528070710125199416) (lf 1004411579695415334) (lf 13872528070710125199416) (lf 13872528070710125199416)))) (node (node (node (lf 10000343173) (lf 8658067569) (lf 1099000916973879352) (lf 10000343173)) (node (lf 10805813401) (lf 878304192388087836) (lf 1062939679261065252) (lf 10805813401)) (node (lf 14430101703) (lf 864774697781821464) (lf 14430101703) (lf 14430101703)) (node (lf 7449944167) (lf 1135026961187078234) (lf 7449944167) (lf 7449944167))) (node (node (lf 3020038157) (lf 3260711) (lf 1044956072647655516) (lf 3020038157)) (node (lf 1053944578863022218) (lf 1080971125167358006) (lf 945857082320945200) (lf 1053944578863022218)) (node (lf 1071978770998018190) (lf 9298113862040845713436) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1135039063399416036) (lf 1004393985764278284) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10182728842672787832836) (lf 3293523) (lf 7748299120674179547148) (lf 10182728842672787832836)) (node (lf 133603213598867) (lf 6715299469142098378768) (lf 8707854102468317904964) (lf 133603213598867)) (node (lf 14295802005) (lf 7822239238048180518958) (lf 14295802005) (lf 14295802005)) (node (lf 68727329300565) (lf 1062972117538930708) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 15944730714125) (lf 117660831105059) (lf 8707601874500905631764) (lf 15944730714125)) (node (lf 16711688377) (lf 927820694518611984) (lf 16711688377) (lf 16711688377)) (node (lf 139103053766869) (lf 8855301948771138011194) (lf 139103053766869) (lf 139103053766869)) (node (lf 8389615731) (lf 828755796300333098) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 4764852231) (lf 3162371) (lf 1044957722250641476) (lf 4764852231)) (node (lf 1351717) (lf 107214597963820) (lf 8117513238520078680100) (lf 1351717)) (node (lf 1663051) (lf 9298122867041077215256) (lf 1663051) (lf 1663051)) (node (lf 13282196226605860044900) (lf 120959097626716) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 3154239499) (lf 3244337) (lf 1099008066416705644) (lf 3154239499)) (node (lf 11068532859376786243596) (lf 105564055797824) (lf 945866977925742640) (lf 11068532859376786243596)) (node (lf 47834460741651) (lf 963865983540641836) (lf 47834460741651) (lf 47834460741651)) (node (lf 16175194287) (lf 909832137485139980) (lf 16175194287) (lf 16175194287))) (node (node (lf 3691192343) (lf 3440993) (lf 6567806579146423091212) (lf 3691192343)) (node (lf 16443187365) (lf 7822122127965194256400) (lf 9003074085033454960744) (lf 16443187365)) (node (lf 135804116164807) (lf 7822347324439237607470) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980549861) (lf 1004410480049553444) (lf 16980549861) (lf 16980549861))) (node (node (lf 121506840682645) (lf 837748699420712976) (lf 1044916484390125588) (lf 121506840682645)) (node (lf 16980123835) (lf 1134986279256850448) (lf 16980123835) (lf 16980123835)) (node (lf 1827031) (lf 9150512907644345892928) (lf 1827031) (lf 1827031)) (node (lf 70926889558125) (lf 105015306240048) (lf 70926889558125) (lf 70926889558125))))) (node (node (node (node (lf 286739) (lf 1056891) (lf 134155384815664) (lf 286739)) (node (lf 516111) (lf 1116999919636250640) (lf 8117477200926966628372) (lf 516111)) (node (lf 11806492703664705568816) (lf 954846689523761176) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1925315) (lf 7896161339924160348238) (lf 1925315) (lf 1925315))) (node (node (lf 9731907719) (lf 3195157) (lf 1062972120894373958) (lf 9731907719)) (node (lf 8486322024707295297670) (lf 138551552344108) (lf 882798990016774186) (lf 8486322024707295297670)) (node (lf 614413) (lf 7600842270470639566876) (lf 614413) (lf 614413)) (node (lf 2040041) (lf 1004403881100640264) (lf 2040041) (lf 2040041))) (node (node (lf 82208726765350394861289480) (lf 3375425) (lf 6789149491433807593480) (lf 82208726765350394861289480)) (node (lf 35737416622125) (lf 116561319559252) (lf 9002902918560800620594) (lf 35737416622125)) (node (lf 8929206032956583854226) (lf 963875879145439276) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1153054011731837160) (lf 1004393986301149204) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10330428900450345598996) (lf 3539313) (lf 7231952416195958210572) (lf 10330428900450345598996)) (node (lf 7010591510958326464662) (lf 7600842263873569800208) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733373595) (lf 7600923349557583544374) (lf 121510733373595) (lf 121510733373595)) (node (lf 9150697582724241866934) (lf 1099000915631702052) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 1089541) (lf 2105535) (lf 1004410481391730744) (lf 1089541)) (node (lf 8191210140627507527822) (lf 107212585041944) (lf 7231889378995314442276) (lf 8191210140627507527822)) (node (lf 6778691653) (lf 8043600154838469885976) (lf 6778691653) (lf 6778691653)) (node (lf 15906709733) (lf 9298140914424935563348) (lf 15906709733) (lf 15906709733))) (node (node (lf 10403029131) (lf 3440927) (lf 1099000918181838922) (lf 10403029131)) (node (lf 127555698196616) (lf 1116988376039227438) (lf 8707908131370195288106) (lf 127555698196616)) (node (lf 7315628045) (lf 8043645193033766928412) (lf 7315628045) (lf 7315628045)) (node (lf 1941613) (lf 1062924286098661384) (lf 1941613) (lf 1941613))) (node (node (lf 10403094675) (lf 3293511) (lf 7305739390291907379208) (lf 10403094675)) (node (lf 63225878470707) (lf 131954482479200) (lf 8707854095871248138296) (lf 63225878470707)) (node (lf 16443416787) (lf 117654187327532) (lf 16443416787) (lf 16443416787)) (node (lf 16577880243) (lf 909808494965243924) (lf 16577880243) (lf 16577880243))) (node (node (lf 6107127827) (lf 3416479) (lf 9002956940865608237068) (lf 6107127827)) (node (lf 16711622839) (lf 9297996761853464100880) (lf 16711622839) (lf 16711622839)) (node (lf 6241869853) (lf 9298113876334496874550) (lf 6241869853) (lf 6241869853)) (node (lf 16712130793) (lf 1004418176765280294) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 11074117765) (lf 8658034785) (lf 909834881834975295) (lf 11074117765)) (node (lf 12953329817) (lf 963877533110681628) (lf 7231952429390097743908) (lf 12953329817)) (node (lf 8486466157489704943750) (lf 7896134288639582126104) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449927719) (lf 1135039055815114848) (lf 7449927719) (lf 7449927719))) (node (node (lf 86321394720907) (lf 3326251) (lf 1062970465587028060) (lf 86321394720907)) (node (lf 59926672416811) (lf 1135014320695902262) (lf 1098979471933243440) (lf 59926672416811)) (node (lf 647185) (lf 9150566931048665137180) (lf 647185) (lf 647185)) (node (lf 138554573168868) (lf 105012756086796) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 10268876947) (lf 3408215) (lf 9002677717688710758412) (lf 10268876947)) (node (lf 12416606357) (lf 7822104113566684741648) (lf 9003074065242245660740) (lf 12416606357)) (node (lf 134705007206549) (lf 9297978763947629002798) (lf 134705007206549) (lf 134705007206549)) (node (lf 13724936101522781798484) (lf 860278799299035172) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10477894764999764770828) (lf 138551552344099) (lf 6789167512429386874900) (lf 10477894764999764770828)) (node (lf 67623924949035) (lf 8043735258429244735504) (lf 67623924949035) (lf 67623924949035)) (node (lf 138553297944788) (lf 8855364999165921312826) (lf 138553297944788) (lf 138553297944788)) (node (lf 8255266907) (lf 891817740988891178) (lf 8255266907) (lf 8255266907)))) (node (node (node (lf 9597689991) (lf 3260675) (lf 1098986074036666436) (lf 9597689991)) (node (lf 1315106069256880132) (lf 107215269134380) (lf 9003074047650059616292) (lf 1315106069256880132)) (node (lf 7181393995) (lf 9298140881439586730008) (lf 7181393995) (lf 7181393995)) (node (lf 1621361844068098150) (lf 1004379691844468744) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 5301985295) (lf 3195187) (lf 630578717843881992) (lf 5301985295)) (node (lf 61026184060943) (lf 1116998271643877440) (lf 990907372917112880) (lf 61026184060943)) (node (lf 102157552558725185994768402) (lf 1116988373152940076) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16040911023) (lf 1004418175020449804) (lf 16040911023) (lf 16040911023))) (node (node (lf 10268893331) (lf 3162467) (lf 8117333081340843999244) (lf 10268893331)) (node (lf 2007189) (lf 9297861653864642740240) (lf 2007189) (lf 2007189)) (node (lf 2040023) (lf 9150512897748741242926) (lf 2040023) (lf 2040023)) (node (lf 8121147507) (lf 909832139095752740) (lf 8121147507) (lf 8121147507))) (node (node (lf 10537312397) (lf 864780748316999696) (lf 7748434233061047418900) (lf 10537312397)) (node (lf 1581213) (lf 702645107706527768) (lf 1581213) (lf 1581213)) (node (lf 876645) (lf 8855392024062220468288) (lf 876645) (lf 876645)) (node (lf 14020102025499227619420) (lf 107758515421232) (lf 14020102025499227619420) (lf 14020102025499227619420))))) (node (node (node (node (lf 1204357) (lf 1007735) (lf 891817741525762098) (lf 1204357)) (node (lf 1319055) (lf 107212584615960) (lf 9002956945263654748180) (lf 1319055)) (node (lf 17248559265) (lf 1134990677302935576) (lf 17248559265) (lf 17248559265)) (node (lf 8929278100447367282850) (lf 9150539936938691559502) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1122437) (lf 3375385) (lf 945866978798223434) (lf 1122437)) (node (lf 12416508041) (lf 878304193596047406) (lf 1062942977795948586) (lf 12416508041)) (node (lf 7315628107) (lf 7084369465202851627036) (lf 7315628107) (lf 7315628107)) (node (lf 7315742763) (lf 891817738707189768) (lf 7315742763) (lf 7315742763))) (node (node (lf 720655664502898824) (lf 3506497) (lf 8707628889501600137224) (lf 720655664502898824)) (node (lf 62126769446959) (lf 117658683703382) (lf 8707908135768241799218) (lf 62126769446959)) (node (lf 64327672045651) (lf 1116998268757737516) (lf 64327672045651) (lf 64327672045651)) (node (lf 140753663525096) (lf 122605479002132) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 12416393367) (lf 3309941) (lf 8707691942095406694412) (lf 12416393367)) (node (lf 9076653868811560468630) (lf 9297942718657935556624) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675162) (lf 864791190456238134) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 66528440295481) (lf 122606686961702) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 4630585349) (lf 2023663) (lf 909832140437930040) (lf 4630585349)) (node (lf 4362346525) (lf 1134996726496591896) (lf 9002776810074652622884) (lf 4362346525)) (node (lf 14295801989) (lf 7084387477402337886232) (lf 14295801989) (lf 14295801989)) (node (lf 16443613413) (lf 9150666041026793046100) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624270987) (lf 3178789) (lf 1044950575089516626) (lf 13624270987)) (node (lf 90068884478223274941366282) (lf 864791194952532022) (lf 891810587452260400) (lf 90068884478223274941366282)) (node (lf 5302181903) (lf 9298023790048298139676) (lf 5302181903) (lf 5302181903)) (node (lf 8389533805) (lf 1099000913752653832) (lf 8389533805) (lf 8389533805))) (node (node (lf 14161207443) (lf 3178833) (lf 9002893888271801679880) (lf 14161207443)) (node (lf 11289920815357025861650) (lf 138551552344160) (lf 7453376426261984362564) (lf 11289920815357025861650)) (node (lf 121510330785941) (lf 131948912312364) (lf 121510330785941) (lf 121510330785941)) (node (lf 9224480056519836713138) (lf 1004418175557320724) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10537361547) (lf 3359103) (lf 9003056020057410568204) (lf 10537361547)) (node (lf 12416639129) (lf 8043645186436697161744) (lf 12416639129) (lf 12416639129)) (node (lf 53332555767837) (lf 8855419040162426601526) (lf 53332555767837) (lf 53332555767837)) (node (lf 141303956283577) (lf 1062954526560845862) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 13221798021) (lf 8657838145) (lf 945863686705791044) (lf 13221798021)) (node (lf 303139) (lf 1080953531236483100) (lf 7748515306650433257508) (lf 303139)) (node (lf 1908935) (lf 9150512885654113337368) (lf 1908935) (lf 1908935)) (node (lf 15638257863) (lf 105014367084580) (lf 15638257863) (lf 15638257863))) (node (node (lf 79174300680324) (lf 3457325) (lf 1099000919389798492) (lf 79174300680324)) (node (lf 26941055082509) (lf 981891933633462330) (lf 990899676335603760) (lf 26941055082509)) (node (lf 925793) (lf 1134992876326617116) (lf 925793) (lf 925793)) (node (lf 7449960527) (lf 860288693293219852) (lf 7449960527) (lf 7449960527))) (node (node (lf 10268876933) (lf 3359067) (lf 7231862344203410636812) (lf 10268876933)) (node (lf 2007219) (lf 9150269686876188377104) (lf 8707854105766852788298) (lf 2007219)) (node (lf 12618104422856248672326) (lf 8855274920576303972398) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16980549875) (lf 90166329212964) (lf 16980549875) (lf 16980549875))) (node (node (lf 10478164980977407000588) (lf 734172510832263184) (lf 9002776801278559600660) (lf 10478164980977407000588)) (node (lf 12550824107) (lf 963849491537641488) (lf 12550824107) (lf 12550824107)) (node (lf 1135028616763703452) (lf 9150566947541339553850) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 16980599003) (lf 945849386612178986) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 11208351879) (lf 3326211) (lf 909835982755938374) (lf 11208351879)) (node (lf 1368103) (lf 117660831105068) (lf 828753594659766310) (lf 1368103)) (node (lf 99740291233317385788735498) (lf 9150666008041444212760) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712016103) (lf 860277697908342792) (lf 16712016103) (lf 16712016103))) (node (node (lf 13892722831) (lf 3359031) (lf 8559919828922833928200) (lf 13892722831)) (node (lf 91277957943850287122169894) (lf 954876376337989667) (lf 1062970465587003440) (lf 91277957943850287122169894)) (node (lf 120410953392339) (lf 927841584031383596) (lf 120410953392339) (lf 120410953392339)) (node (lf 62129856946281) (lf 1044940126306500620) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14429642899) (lf 3342691) (lf 801717702841729036) (lf 14429642899)) (node (lf 31339772796967) (lf 864770297587662864) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711852185) (lf 9298113871936450363438) (lf 16711852185) (lf 16711852185)) (node (lf 7986896983) (lf 945846088077295652) (lf 7986896983) (lf 7986896983))) (node (node (lf 8117288054694580748428) (lf 954870333050617872) (lf 7453313349478921994260) (lf 8117288054694580748428)) (node (lf 138551351525532) (lf 7822122132363240767512) (lf 138551351525532) (lf 138551351525532)) (node (lf 942183) (lf 8855401031261475225664) (lf 942183) (lf 942183)) (node (lf 16980599021) (lf 111063492804656) (lf 16980599021) (lf 16980599021))))) (node (node (node (node (lf 1204359) (lf 974943) (lf 990896933328093234) (lf 1204359)) (node (lf 1269903) (lf 878301993096364056) (lf 8707908119275567382548) (lf 1269903)) (node (lf 581699) (lf 7600842268271616311320) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 1117005965339394126) (lf 7047258181) (lf 7047258181))) (node (node (lf 1253513) (lf 3375389) (lf 1044946177043005514) (lf 1253513)) (node (lf 15637880997) (lf 927848737299611694) (lf 7453313361573549899818) (lf 15637880997)) (node (lf 892997) (lf 819740900531290140) (lf 892997) (lf 892997)) (node (lf 15906726091) (lf 1004413776705437704) (lf 15906726091) (lf 15906726091))) (node (node (lf 87970662154376) (lf 3195205) (lf 891787497708060680) (lf 87970662154376)) (node (lf 62125695672337) (lf 1135024766928781398) (lf 7453367412465659838520) (lf 62125695672337)) (node (lf 64327135158293) (lf 1080977167783411756) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986896979) (lf 1004403881905946644) (lf 7986896979) (lf 7986896979))) (node (node (lf 10805780617) (lf 3424633) (lf 8707745985290935238668) (lf 10805780617)) (node (lf 66524279136281) (lf 819734303461523472) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332555817045) (lf 7822347328837284118582) (lf 53332555817045) (lf 53332555817045)) (node (lf 70926621024313) (lf 1004403883113906214) (lf 70926621024313) (lf 70926621024313)))) (node (node (node (lf 2483200005) (lf 1958079) (lf 1004423675531460664) (lf 2483200005)) (node (lf 6509830169) (lf 783715955829489692) (lf 891802890870849572) (lf 6509830169)) (node (lf 12027736550504854511682) (lf 9150422813661565763608) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16443547813) (lf 1117010363385905238) (lf 16443547813) (lf 16443547813))) (node (node (lf 7453250302387237781643) (lf 3309861) (lf 1062972121699680338) (lf 7453250302387237781643)) (node (lf 129204361715851) (lf 963877534855512118) (lf 1098976173398310960) (lf 129204361715851)) (node (lf 131405532684431) (lf 8043735265026314502172) (lf 131405532684431) (lf 131405532684431)) (node (lf 110016824881924623630630956) (lf 860277698176778252) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1220629) (lf 3342673) (lf 6272559594774731063308) (lf 1220629)) (node (lf 12550824083) (lf 1135043458626453624) (lf 8117513256112264724548) (lf 12550824083)) (node (lf 14832804037) (lf 1135039055815114796) (lf 14832804037) (lf 14832804037)) (node (lf 68727329415253) (lf 1044940126843371540) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12550627467) (lf 3506559) (lf 6789140490831622602772) (lf 12550627467)) (node (lf 16711688377) (lf 9298023783451228373008) (lf 16711688377) (lf 16711688377)) (node (lf 8389369941) (lf 1135007169977778230) (lf 8389369941) (lf 8389369941)) (node (lf 17249018041) (lf 105014769352746) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 1543577607) (lf 17249018097) (lf 990899676537126980) (lf 1543577607)) (node (lf 1351843) (lf 1135014318951071772) (lf 9002893903664964468772) (lf 1351843)) (node (lf 1613961) (lf 9150539907251877609496) (lf 1613961) (lf 1613961)) (node (lf 16577781959) (lf 105015709261880) (lf 16577781959) (lf 16577781959))) (node (node (lf 1171471) (lf 3457327) (lf 1099005865245966440) (lf 1171471)) (node (lf 11068262641749675245580) (lf 1135009371618508858) (lf 990900775847247920) (lf 11068262641749675245580)) (node (lf 1513271053890732048) (lf 837765192095219756) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 110620845065368920025317422) (lf 1004410478438940684) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14295408773) (lf 3539291) (lf 6272640659568023879692) (lf 14295408773)) (node (lf 1515685) (lf 6715317483540607893520) (lf 9003002015344788996178) (lf 1515685)) (node (lf 16577650899) (lf 864786792409727022) (lf 16577650899) (lf 16577650899)) (node (lf 16980582645) (lf 860288694903832612) (lf 16980582645) (lf 16980582645))) (node (node (lf 121506572230805) (lf 783715955024183312) (lf 891794094777827348) (lf 121506572230805)) (node (lf 102816351084699) (lf 8855419019271705673744) (lf 102816351084699) (lf 102816351084699)) (node (lf 778331) (lf 7822347334334842257472) (lf 778331) (lf 778331)) (node (lf 16846250171) (lf 1044940128319766570) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1122313) (lf 3260681) (lf 1004418178912763974) (lf 1122313)) (node (lf 10847144912193109418018) (lf 6442999852) (lf 1062940778772693030) (lf 10847144912193109418018)) (node (lf 1053962173398212802) (lf 864776894657429532) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175145189) (lf 1004393985495842824) (lf 16175145189) (lf 16175145189))) (node (node (lf 13892706439) (lf 3277113) (lf 666607514862911496) (lf 13892706439)) (node (lf 131403384971431) (lf 113260637192270) (lf 1099008059235991600) (lf 131403384971431)) (node (lf 120410819158163) (lf 1080963973643681836) (lf 120410819158163) (lf 120410819158163)) (node (lf 7584194665) (lf 1062972117002059788) (lf 7584194665) (lf 7584194665))) (node (node (lf 7896026202252887867526) (lf 3309929) (lf 909804095509233676) (lf 7896026202252887867526)) (node (lf 30239992635415) (lf 981863889644126224) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398278219) (lf 1080959575597514798) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712130791) (lf 1004423674189283364) (lf 16712130791) (lf 16712130791))) (node (node (lf 778273) (lf 981891930814890000) (lf 8707691946493453205524) (lf 778273)) (node (lf 516151) (lf 8855139800492854706200) (lf 516151) (lf 516151)) (node (lf 1990885) (lf 8855419045659984740416) (lf 1990885) (lf 1990885)) (node (lf 141304224653533) (lf 120959097602096) (lf 141304224653533) (lf 141304224653533)))))) (node (node (node (node (node (lf 286725) (lf 16980549853) (lf 129755190755376) (lf 286725)) (node (lf 188431) (lf 1080943082922860560) (lf 8707745989688981749780) (lf 188431)) (node (lf 1564847) (lf 837753097467297816) (lf 1564847) (lf 1564847)) (node (lf 1892547) (lf 9150666030031676768320) (lf 1892547) (lf 1892547))) (node (node (lf 1188963496369373188) (lf 3408145) (lf 1044943972181205062) (lf 1188963496369373188)) (node (lf 15503581351) (lf 136350381572140) (lf 9003001991155533185062) (lf 15503581351)) (node (lf 614469) (lf 1116978477548273692) (lf 614469) (lf 614469)) (node (lf 16712081641) (lf 860285394489851912) (lf 16712081641) (lf 16712081641))) (node (node (lf 1140957193) (lf 3506491) (lf 6272631650169745866760) (lf 1140957193)) (node (lf 1071961176664260750) (lf 1135020368882270286) (lf 8560172053591711318066) (lf 1071961176664260750)) (node (lf 8929206034056162730178) (lf 1080966172666970156) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 132507192107241) (lf 738671709124853780) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 31337759285257) (lf 3375473) (lf 8560090967907697573900) (lf 31337759285257)) (node (lf 101717107859607) (lf 6715398548333900709904) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357895706) (lf 7084387493895012302902) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577781975) (lf 1062972118612672548) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1335443) (lf 2105591) (lf 1098983324385181746) (lf 1335443)) (node (lf 1826967) (lf 963877532842246168) (lf 8707610890496253411364) (lf 1826967)) (node (lf 1663171) (lf 9297942723055982067736) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 981901273442500692) (lf 7852564549) (lf 7852564549))) (node (node (lf 5033287691) (lf 3522845) (lf 1062972121162809418) (lf 5033287691)) (node (lf 127554490237064) (lf 107214061436974) (lf 8117477213021594533930) (lf 127554490237064)) (node (lf 7315628101) (lf 9150422815860589019164) (lf 7315628101) (lf 7315628101)) (node (lf 16846250155) (lf 1044940126038065160) (lf 16846250155) (lf 16846250155))) (node (node (lf 3422740499) (lf 3211591) (lf 1098953083654111240) (lf 3422740499)) (node (lf 11216124835161333661712) (lf 1135026963804553306) (lf 8707755016679445807160) (lf 11216124835161333661712)) (node (lf 12544308438262509879316) (lf 1117009263874179116) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16443662547) (lf 891794096455729172) (lf 16443662547) (lf 16443662547))) (node (node (lf 3959660571) (lf 3219847) (lf 8560199054298754662412) (lf 3959660571)) (node (lf 12953526455) (lf 7600896307069098344464) (lf 12953526455) (lf 12953526455)) (node (lf 68725718605909) (lf 954863183003811894) (lf 68725718605909) (lf 68725718605909)) (node (lf 136905775554793) (lf 909832139229970470) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 11074084997) (lf 8658067553) (lf 891820491177246788) (lf 11074084997)) (node (lf 10805813393) (lf 864780749122306076) (lf 1098968476816900132) (lf 10805813393)) (node (lf 15503843527) (lf 8855301930079440338968) (lf 15503843527) (lf 15503843527)) (node (lf 7986815079) (lf 9150666044325327929434) (lf 7986815079) (lf 7986815079))) (node (node (lf 24740957888517) (lf 3309863) (lf 1044956066809110620) (lf 24740957888517)) (node (lf 8633913991695749628042) (lf 1116992774085738550) (lf 990893079265738800) (lf 8633913991695749628042)) (node (lf 8781650092016033906830) (lf 963856088607408156) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 131957302051044) (lf 860280996711710732) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 83418980732527781374738436) (lf 3342675) (lf 8117234002149041668108) (lf 83418980732527781374738436)) (node (lf 8929061901273685835922) (lf 6862873421732043227152) (lf 9003002007648207601732) (lf 8929061901273685835922)) (node (lf 16443416725) (lf 819750796135940142) (lf 16443416725) (lf 16443416725)) (node (lf 112434676557187077582389332) (lf 1098983322371915796) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 51129237069845) (lf 119859854393379) (lf 9002749779680795328532) (lf 51129237069845)) (node (lf 136902151184537) (lf 8855364976076177129488) (lf 136902151184537) (lf 136902151184537)) (node (lf 121510733455517) (lf 9150449853951027707962) (lf 121510733455517) (lf 121510733455517)) (node (lf 8389615723) (lf 882810541734133802) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 2617434119) (lf 3187075) (lf 1062957277017636932) (lf 2617434119)) (node (lf 1315075282931302404) (lf 107214866432044) (lf 8707854084876131860516) (lf 1315075282931302404)) (node (lf 6107553867) (lf 981868288093667352) (lf 6107553867) (lf 6107553867)) (node (lf 13282196226605860044900) (lf 129755190755423) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 5301723147) (lf 3309873) (lf 5460866824533992112136) (lf 5301723147)) (node (lf 1433647) (lf 107215269396544) (lf 990902974870536240) (lf 1433647)) (node (lf 63228026216531) (lf 981880382318559276) (lf 63228026216531) (lf 63228026216531)) (node (lf 16040943823) (lf 909804096918732812) (lf 16040943823) (lf 16040943823))) (node (node (lf 5838675991) (lf 3490145) (lf 6789167508031340363788) (lf 5838675991)) (node (lf 16443187349) (lf 7895909104260166680592) (lf 16443187349) (lf 16443187349)) (node (lf 9076798001593970114710) (lf 8043708253324154880046) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549845) (lf 891817740586237988) (lf 16980549845) (lf 16980549845))) (node (node (lf 10805813389) (lf 837759150552727568) (lf 1062930883168043028) (lf 10805813389)) (node (lf 1532061) (lf 9150666003643397701648) (lf 1532061) (lf 1532061)) (node (lf 1827023) (lf 9298086860234290741312) (lf 1827023) (lf 1827023)) (node (lf 68727329366109) (lf 105015708942384) (lf 68727329366109) (lf 68727329366109))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1056887) (lf 882810542271004722) (lf 77978150488493595035746308)) (node (lf 86441664369572614215221262) (lf 1134996725959720976) (lf 9002920916466635718676) (lf 86441664369572614215221262)) (node (lf 11806492703664705568800) (lf 83569326522392) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1925283) (lf 8043735292514105196622) (lf 1925283) (lf 1925283))) (node (node (lf 1122439) (lf 3277077) (lf 1098987173548294214) (lf 1122439)) (node (lf 12416508069) (lf 819750800632234030) (lf 891806189405732906) (lf 12416508069)) (node (lf 6241738821) (lf 7822203199355556839452) (lf 6241738821) (lf 6241738821)) (node (lf 1925227) (lf 882810539452432392) (lf 1925227) (lf 1925227))) (node (node (lf 79724190736521) (lf 3408193) (lf 8707610875103090622472) (lf 79724190736521)) (node (lf 26941189365777) (lf 1080980471888609364) (lf 9002920932959310135346) (lf 26941189365777)) (node (lf 8929206034056095482002) (lf 981890277923356716) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 132507124990184) (lf 860280997248581652) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10330428900450345598984) (lf 3178869) (lf 7453313345080875483148) (lf 10330428900450345598984)) (node (lf 9076653869361651925158) (lf 783705506442493968) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003407855819) (lf 7822284278442500816950) (lf 138003407855819) (lf 138003407855819)) (node (lf 2039929) (lf 860280998456541222) (lf 2039929) (lf 2039929)))) (node (node (node (lf 872488965) (lf 2056439) (lf 891817741928415288) (lf 872488965)) (node (lf 1318945) (lf 1080971123154092056) (lf 7453250307880231714852) (lf 1318945)) (node (lf 5704818693) (lf 819738701508034584) (lf 5704818693) (lf 5704818693)) (node (lf 16443580645) (lf 1080980466318442580) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476770955) (lf 3473695) (lf 990907379560972370) (lf 11476770955)) (node (lf 1400875) (lf 1116999921649516590) (lf 9003074050948594499626) (lf 1400875)) (node (lf 1695823) (lf 864776896805077020) (lf 1695823) (lf 1695823)) (node (lf 7584194667) (lf 1062972116733624328) (lf 7584194667) (lf 7584194667))) (node (node (lf 12013707411) (lf 3342663) (lf 8560117987306438590472) (lf 12013707411)) (node (lf 11289668611578869858322) (lf 136350381572192) (lf 8707908139066776682552) (lf 11289668611578869858322)) (node (lf 14295916693) (lf 1080981565829988396) (lf 14295916693) (lf 14295916693)) (node (lf 16846315731) (lf 1004413777510744084) (lf 16846315731) (lf 16846315731))) (node (node (lf 3959644171) (lf 3441021) (lf 8560280119092047478796) (lf 3959644171)) (node (lf 12953526455) (lf 7600923328666862616592) (lf 12953526455) (lf 12953526455)) (node (lf 68725718605853) (lf 963870382258569270) (lf 68725718605853) (lf 68725718605853)) (node (lf 16712130745) (lf 990896932522786854) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 13221601413) (lf 8658034753) (lf 909834889686761540) (lf 13221601413)) (node (lf 12953329809) (lf 981891931620196380) (lf 7305739405685070168100) (lf 12953329809)) (node (lf 1630405) (lf 8043708241229526974488) (lf 1630405) (lf 1630405)) (node (lf 6912794663) (lf 1135043453861691488) (lf 6912794663) (lf 6912794663))) (node (node (lf 86321394720901) (lf 3375405) (lf 1062972122370768988) (lf 86321394720901)) (node (lf 24741897609229) (lf 864793393975787578) (lf 891820483057057840) (lf 24741897609229)) (node (lf 7584096335) (lf 9298140883638609985564) (lf 7584096335) (lf 7584096335)) (node (lf 1957999) (lf 122604942131212) (lf 1957999) (lf 1957999))) (node (node (lf 10537312403) (lf 3424599) (lf 6272631652368769122316) (lf 10537312403)) (node (lf 16443187379) (lf 7895891089861657165840) (lf 9003002008747719229510) (lf 16443187379)) (node (lf 134704470204565) (lf 7600896323561772761134) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104933028083) (lf 1004393987374891044) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 85837127537679366701088780) (lf 138549404860483) (lf 8117333085738890510356) (lf 85837127537679366701088780)) (node (lf 11584834533905444192282) (lf 954842292282884112) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 121510666338460) (lf 963872581281824826) (lf 121510666338460) (lf 121510666338460)) (node (lf 8255135803) (lf 1004411579963850794) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 10134560903) (lf 3285391) (lf 1098986069003329604) (lf 10134560903)) (node (lf 10773348923200854310916) (lf 113260637044780) (lf 6567806593440074252326) (lf 10773348923200854310916)) (node (lf 50033081278475) (lf 1080947480969609240) (lf 50033081278475) (lf 50033081278475)) (node (lf 1621361844068098148) (lf 860268901815189512) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 9731956875) (lf 3277107) (lf 6789032397843495747592) (lf 9731956875)) (node (lf 25841409253391) (lf 1116999922857476160) (lf 1062964968028782640) (lf 25841409253391)) (node (lf 102158438002440724053245970) (lf 1135002771930857516) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040714415) (lf 990896930777956364) (lf 16040714415) (lf 16040714415))) (node (node (lf 10268893319) (lf 3195235) (lf 8560054939110678544396) (lf 10268893319)) (node (lf 16443023509) (lf 783705503087034384) (lf 16443023509) (lf 16443023509)) (node (lf 1761433) (lf 9298086850338686091310) (lf 1761433) (lf 1761433)) (node (lf 8121147495) (lf 909817291058266148) (lf 8121147495) (lf 8121147495))) (node (node (lf 121506572181645) (lf 878307490117713936) (lf 9002812830075578630164) (lf 121506572181645)) (node (lf 2072769) (lf 6420169582758764707864) (lf 2072769) (lf 2072769)) (node (lf 942181) (lf 9150539929242110165056) (lf 942181) (lf 942181)) (node (lf 14020102025499227553884) (lf 122608700391472) (lf 14020102025499227553884) (lf 14020102025499227553884))))) (node (node (node (node (lf 1335429) (lf 1007727) (lf 1004411580500721714) (lf 1335429)) (node (lf 1564833) (lf 783715955561054232) (lf 8560280123490093989908) (lf 1564833)) (node (lf 1153027620231119008) (lf 6715398552731947221016) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1876069) (lf 963883576398102606) (lf 1876069) (lf 1876069))) (node (node (lf 10268844169) (lf 3408153) (lf 1004418179181199434) (lf 10268844169)) (node (lf 15637880999) (lf 864786796906020910) (lf 1098971775351783466) (lf 15637880999)) (node (lf 6241738765) (lf 7822239228152575868956) (lf 6241738765) (lf 6241738765)) (node (lf 7181262891) (lf 891787499385962504) (lf 7181262891) (lf 7181262891))) (node (node (lf 79724123619464) (lf 3522881) (lf 801715503818473480) (lf 79724123619464)) (node (lf 62125695688721) (lf 117660831187030) (lf 9003056040948131495986) (lf 62125695688721)) (node (lf 51132995624981) (lf 1135012667535654956) (lf 51132995624981) (lf 51132995624981)) (node (lf 1990771) (lf 860285395295158292) (lf 1990771) (lf 1990771))) (node (node (lf 10805780629) (lf 3342709) (lf 9002839847275296391180) (lf 10805780629)) (node (lf 1515577) (lf 6863008529720864587792) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029609626) (lf 8855301946572114755638) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 70926621122665) (lf 860285396503117862) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 1409392645) (lf 2023647) (lf 945860937456959544) (lf 1409392645)) (node (lf 6509830173) (lf 1135014318682636312) (lf 801730896981262372) (lf 6509830173)) (node (lf 1026937276495052932) (lf 7822257240352062128152) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906676933) (lf 9298276022413756923988) (lf 15906676933) (lf 15906676933))) (node (node (lf 11476885643) (lf 3195173) (lf 1044950569250971730) (lf 11476885643)) (node (lf 90068884532266470469812234) (lf 878307492667850806) (lf 990889780730806320) (lf 90068884532266470469812234)) (node (lf 131405532717255) (lf 927827291588378652) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727060930605) (lf 860268902083624972) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14161240211) (lf 3211601) (lf 9002956938666584981512) (lf 14161240211)) (node (lf 12550856883) (lf 1117024662070427760) (lf 8117477227315245695044) (lf 12550856883)) (node (lf 134704470319301) (lf 136347495694380) (lf 134704470319301) (lf 134704470319301)) (node (lf 2007157) (lf 990896931314827284) (lf 2007157) (lf 2007157))) (node (node (lf 14698127515) (lf 3383707) (lf 9003074034455920082956) (lf 14698127515)) (node (lf 16711622839) (lf 864770299735310352) (lf 16711622839) (lf 16711622839)) (node (lf 8389402717) (lf 9150566945342316298294) (lf 8389402717) (lf 8389402717)) (node (lf 16712114409) (lf 1062972118746890278) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 7231862348606289805445) (lf 17249050873) (lf 945863680263340100) (lf 7231862348606289805445)) (node (lf 319523) (lf 1080971123422527516) (lf 8117450188125295378468) (lf 319523)) (node (lf 1630345) (lf 8043735262827291246616) (lf 1630345) (lf 1630345)) (node (lf 15638257831) (lf 122606687084582) (lf 15638257831) (lf 15638257831))) (node (node (lf 85771571798154) (lf 3506477) (lf 1062977068226936936) (lf 85771571798154)) (node (lf 59926672416805) (lf 102265520914490) (lf 1044942872669356080) (lf 59926672416805)) (node (lf 794641) (lf 9150666010240467468316) (lf 794641) (lf 794641)) (node (lf 7449960495) (lf 1004403881369075724) (lf 7449960495) (lf 7449960495))) (node (node (lf 14295441557) (lf 3391835) (lf 8560027917512914272268) (lf 14295441557)) (node (lf 12013838485) (lf 9297843639466133225488) (lf 9003002010946742485066) (lf 12013838485)) (node (lf 12618104422856248672278) (lf 7600923345159537033262) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16443662549) (lf 122606552743972) (lf 16443662549) (lf 16443662549))) (node (node (lf 10478164982626875768844) (lf 878287698908119056) (lf 801722100888240148) (lf 10478164982626875768844)) (node (lf 16845856947) (lf 8855401004873196158992) (lf 16845856947) (lf 16845856947)) (node (lf 138553297895580) (lf 1080966172667281466) (lf 138553297895580) (lf 138553297895580)) (node (lf 16846315739) (lf 990896932791222314) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 13355835527) (lf 3350935) (lf 1004413780866187334) (lf 13355835527)) (node (lf 30239724199943) (lf 119859854393388) (lf 882796790993518630) (lf 30239724199943)) (node (lf 129207314800843) (lf 9298239960631389061144) (lf 129207314800843) (lf 129207314800843)) (node (lf 16712016103) (lf 738665112055087112) (lf 16712016103) (lf 16712016103))) (node (node (lf 11745222795) (lf 3424567) (lf 8707493781512778776584) (lf 11745222795)) (node (lf 91277957943850287122169870) (lf 954876383787122766) (lf 1098999263142838320) (lf 91277957943850287122169870)) (node (lf 133605092925651) (lf 954863182198259756) (lf 133605092925651) (lf 133605092925651)) (node (lf 7584211049) (lf 1044912086343999500) (lf 7584211049) (lf 7584211049))) (node (node (lf 12282159239) (lf 3178857) (lf 828739301008605196) (lf 12282159239)) (node (lf 31339772796951) (lf 927820693310373904) (lf 31339772796951) (lf 31339772796951)) (node (lf 2039961) (lf 963865984212058158) (lf 2039961) (lf 2039961)) (node (lf 7986798679) (lf 1004418176631062564) (lf 7986798679) (lf 7986798679))) (node (node (lf 270363) (lf 963859940119330832) (lf 7748461254658811691028) (lf 270363)) (node (lf 1564735) (lf 7895909108658213191704) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 9150548936441364922432) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 16980599005) (lf 122609103093808) (lf 16980599005) (lf 16980599005))))) (node (node (node (node (lf 1597575) (lf 974911) (lf 1004423675128807474) (lf 1597575)) (node (lf 1564827) (lf 864780748853870616) (lf 9003056024455457079316) (lf 1564827)) (node (lf 614467) (lf 7822203197156533583896) (lf 614467) (lf 614467)) (node (lf 7047258149) (lf 1135020364117311566) (lf 7047258149) (lf 7047258149))) (node (node (lf 1138699) (lf 3391773) (lf 1044946171204460618) (lf 1138699)) (node (lf 15637717129) (lf 954858789453594670) (lf 8117396148228301717546) (lf 15637717129)) (node (lf 565261) (lf 8855256896282189807644) (lf 565261) (lf 565261)) (node (lf 15906726059) (lf 945860934235734024) (lf 15906726059) (lf 15906726059))) (node (node (lf 1204243) (lf 3260741) (lf 909801896485978120) (lf 1204243)) (node (lf 62126769446929) (lf 119857706958938) (lf 7748515317645549535288) (lf 62126769446929)) (node (lf 64327672045637) (lf 1117005965339246636) (lf 64327672045637) (lf 64327672045637)) (node (lf 8255332403) (lf 882810540257738772) (lf 8255332403) (lf 8255332403))) (node (node (lf 12416458905) (lf 3449251) (lf 9002893890470824935436) (lf 12416458905)) (node (lf 66524816023577) (lf 8855256889685120040976) (lf 66524816023577) (lf 66524816023577)) (node (lf 6510321755) (lf 927841585239539766) (lf 6510321755) (lf 6510321755)) (node (lf 13872528070710259515448) (lf 882810541465698342) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 4630683653) (lf 9445859000902036996286) (lf 1044940129259290680) (lf 4630683653)) (node (lf 4362346513) (lf 878297595318222876) (lf 909817289648767012) (lf 4362346513)) (node (lf 12027664488512300269574) (lf 7600923333064909127704) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15369543845) (lf 1135024762163822678) (lf 15369543845) (lf 15369543845))) (node (node (lf 1155085) (lf 3326245) (lf 1098993770618060882) (lf 1155085)) (node (lf 837765199679471754) (lf 981891933365026870) (lf 882806686598234160) (lf 837765199679471754)) (node (lf 1071978770998051014) (lf 954848889352650780) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 139104396091627) (lf 738667311078342668) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 15944596496403) (lf 3162451) (lf 666609713886167052) (lf 15944596496403)) (node (lf 16308986035) (lf 5756068777307456864272) (lf 8560235113882099269700) (lf 16308986035)) (node (lf 16443482325) (lf 1135043453861691436) (lf 16443482325) (lf 16443482325)) (node (lf 68727597867109) (lf 1044916484390510612) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14698111115) (lf 89619861889040) (lf 7231862348601457147924) (lf 14698111115)) (node (lf 1515673) (lf 7822347307946563190800) (lf 1515673) (lf 1515673)) (node (lf 6241820701) (lf 9150666024534118629430) (lf 6241820701) (lf 6241820701)) (node (lf 16712016057) (lf 860285396771553322) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 2617319431) (lf 17249018049) (lf 1004423676336767044) (lf 2617319431)) (node (lf 1368227) (lf 95668450738220) (lf 8707755005684329529380) (lf 1368227)) (node (lf 15637979273) (lf 9298113859841822457880) (lf 15637979273) (lf 15637979273)) (node (lf 16577781927) (lf 107764958093380) (lf 16577781927) (lf 16577781927))) (node (node (lf 1140973575) (lf 3506479) (lf 1099005860212703327) (lf 1140973575)) (node (lf 11068532859376786292772) (lf 1135014320964337722) (lf 1044943972181000240) (lf 11068532859376786292772)) (node (lf 1728595) (lf 864786790262095916) (lf 1728595) (lf 1728595)) (node (lf 16175194347) (lf 891817738975625228) (lf 16175194347) (lf 16175194347))) (node (node (lf 7822122132367603810436) (lf 3318163) (lf 8560036924712169029644) (lf 7822122132367603810436)) (node (lf 1515669) (lf 6862891436130552741904) (lf 9003056058540317540434) (lf 1515669)) (node (lf 14430134423) (lf 8855301942174068244526) (lf 14430134423) (lf 14430134423)) (node (lf 16712114405) (lf 1004403882979688484) (lf 16712114405) (lf 16712114405))) (node (node (lf 10537361549) (lf 878297594512916496) (lf 909808493555744788) (lf 10537361549)) (node (lf 9224227823600260169882) (lf 9298140877041540218896) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778327) (lf 8043708263219759530048) (lf 778327) (lf 778327)) (node (lf 16846119099) (lf 1062954526829281322) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 13745036271623) (lf 3293449) (lf 990900782491205702) (lf 13745036271623)) (node (lf 10847144907794593103878) (lf 13087014956) (lf 9002812839971183280166) (lf 10847144907794593103878)) (node (lf 981897982089117834) (lf 927827290380140572) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175145189) (lf 860280996443275272) (lf 16175145189) (lf 16175145189))) (node (node (lf 13892968591) (lf 3326265) (lf 6789068426640514777096) (lf 13892968591)) (node (lf 131403384971407) (lf 113262784675918) (lf 8560118010396182773810) (lf 131403384971407)) (node (lf 133604958691475) (lf 1116992771199516716) (lf 133604958691475) (lf 133604958691475)) (node (lf 62129722695729) (lf 1098983321835044876) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1253401) (lf 3342697) (lf 990868890009862156) (lf 1253401)) (node (lf 93696104730989123407855638) (lf 79171280011280) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398278171) (lf 1116988373153349678) (lf 51133398278171) (lf 51133398278171)) (node (lf 16712130775) (lf 1044940127917113380) (lf 16712130775) (lf 16712130775))) (node (node (lf 221207) (lf 89619862126608) (lf 9002839851673342902292) (lf 221207)) (node (lf 516143) (lf 9150287705672744402968) (lf 516143) (lf 516143)) (node (lf 1876163) (lf 9150566950839874437184) (lf 1876163) (lf 1876163)) (node (lf 17249050861) (lf 120952655151152) (lf 17249050861) (lf 17249050861)))))) (node (node (node (node (node (lf 548869) (lf 16980484317) (lf 129749620613168) (lf 548869)) (node (lf 516119) (lf 1080971122617221136) (lf 9002893894868871446548) (lf 516119)) (node (lf 1581121) (lf 864774695634173976) (lf 1581121) (lf 1581121)) (node (lf 1892515) (lf 9298239982621621616704) (lf 1892515) (lf 1892515))) (node (node (lf 1188963496839159814) (lf 3457297) (lf 1062958376529264710) (lf 1188963496839159814)) (node (lf 12282290311) (lf 136352529055788) (lf 801734195516145706) (lf 12282290311)) (node (lf 761931) (lf 6715398554930970476572) (lf 761931) (lf 761931)) (node (lf 16712081641) (lf 1004400582565707784) (lf 16712081641) (lf 16712081641))) (node (node (lf 3288473613) (lf 3522875) (lf 738665108900970504) (lf 3288473613)) (node (lf 1071961176664227982) (lf 981901280086278228) (lf 8707746006181656166450) (lf 1071961176664227982)) (node (lf 8043744303020015894674) (lf 927847081589604396) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 141303419347177) (lf 1004392886789505044) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 84626873552489231146975240) (lf 3457393) (lf 8707664920497642422284) (lf 84626873552489231146975240)) (node (lf 135802102669479) (lf 6862972500923845558288) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733439179) (lf 7822257256844736544822) (lf 121510733439179) (lf 121510733439179)) (node (lf 16577781943) (lf 1098983323445657636) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1597587) (lf 2105583) (lf 1099000916571226162) (lf 1597587)) (node (lf 1564815) (lf 981891931351760920) (lf 765702099828031524) (lf 1564815)) (node (lf 1728707) (lf 7600878297068635340824) (lf 1728707) (lf 1728707)) (node (lf 7852564517) (lf 8855419056655101018196) (lf 7852564517) (lf 7852564517))) (node (node (lf 5033517067) (lf 3359007) (lf 1098989372571549770) (lf 5033517067)) (node (lf 1044936279761125512) (lf 1080959579020197934) (lf 8707854088174666743850) (lf 1044936279761125512)) (node (lf 6241689613) (lf 7600923335263932383260) (lf 6241689613) (lf 6241689613)) (node (lf 15772246187) (lf 1044909887320743944) (lf 15772246187) (lf 15772246187))) (node (node (lf 5570453523) (lf 3227975) (lf 7231925392399170682888) (lf 5570453523)) (node (lf 1466419) (lf 1135026965952036954) (lf 8707773031077955321912) (lf 1466419)) (node (lf 14832804051) (lf 1135023662652096556) (lf 14832804051) (lf 14832804051)) (node (lf 16443662515) (lf 1004411578487455764) (lf 16443662515) (lf 16443662515))) (node (node (lf 6107144219) (lf 3375485) (lf 8707773006888699510796) (lf 6107144219)) (node (lf 1515703) (lf 837748701971038224) (lf 1515703) (lf 1515703)) (node (lf 51133398294557) (lf 8855392018564662329398) (lf 51133398294557) (lf 51133398294557)) (node (lf 16712130805) (lf 1004413778718703654) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 13221568645) (lf 8658067521) (lf 891820484734795844) (lf 13221568645)) (node (lf 12953329821) (lf 927848736091652124) (lf 7231925407792333471780) (lf 12953329821)) (node (lf 13893165191) (lf 9298023787849274884120) (lf 13893165191) (lf 13893165191)) (node (lf 7047274567) (lf 9298276025712291807322) (lf 7047274567) (lf 7047274567))) (node (node (lf 3020136461) (lf 3162411) (lf 1044957723861254236) (lf 3020136461)) (node (lf 26941055131685) (lf 1116999922186387510) (lf 1044936275599491120) (lf 26941055131685)) (node (lf 794703) (lf 981870487116922908) (lf 794703) (lf 794703)) (node (lf 138554573168874) (lf 765688908842614796) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 10182981044251920580612) (lf 3424597) (lf 8559955859918876213260) (lf 10182981044251920580612)) (node (lf 1515699) (lf 7084234350616960499728) (lf 8707908145663846449220) (lf 1515699)) (node (lf 134705007206597) (lf 8855256906177794457646) (lf 134705007206597) (lf 134705007206597)) (node (lf 13724936103172250681444) (lf 1098959680724262932) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 51129505521685) (lf 13087014947) (lf 747678905225494548) (lf 51129505521685)) (node (lf 1531963) (lf 9150512881256066826256) (lf 1531963) (lf 1531963)) (node (lf 139103053766813) (lf 9298023806540972556346) (lf 139103053766813) (lf 139103053766813)) (node (lf 8389615707) (lf 882798991828877354) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 4764917767) (lf 3195139) (lf 1062957271447494724) (lf 4764917767)) (node (lf 1315106069726666786) (lf 105564055535660) (lf 8707908128071660404772) (lf 1315106069726666786)) (node (lf 7181295691) (lf 8855419023669752184856) (lf 7181295691) (lf 7181295691)) (node (lf 1621357445551800420) (lf 860264503768612872) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 3154239495) (lf 3326257) (lf 6051162634893771505672) (lf 3154239495)) (node (lf 26941189349415) (lf 1080969474624847936) (lf 1044946171204288560) (lf 26941189349415)) (node (lf 50033618214931) (lf 95663954444332) (lf 50033618214931) (lf 50033618214931)) (node (lf 16040943791) (lf 1004413776973873164) (lf 16040943791) (lf 16040943791))) (node (node (lf 3691175955) (lf 3514795) (lf 7231889365801174908940) (lf 3691175955)) (node (lf 1351829) (lf 702640713149677584) (lf 1351829) (lf 1351829)) (node (lf 1761493) (lf 927837187193028654) (lf 1761493) (lf 1761493)) (node (lf 9298276040563618513108) (lf 891802892548751396) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 121506840682637) (lf 837748700024881168) (lf 1098959680723877908) (lf 121506840682637)) (node (lf 2072763) (lf 9298239956233342550032) (lf 2072763) (lf 2072763)) (node (lf 12987084341976450695200) (lf 8043735284817523802176) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 114852675792889672658419804) (lf 122607894986800) (lf 114852675792889672658419804) (lf 114852675792889672658419804))))) (node (node (node (node (lf 1106053) (lf 1056879) (lf 882803389875388466) (lf 1106053)) (node (lf 1319067) (lf 1135014318145765392) (lf 8117513229723985657876) (lf 1319067)) (node (lf 11806492703664705503264) (lf 1080947480969183256) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 1990851) (lf 954876377143345230) (lf 1990851) (lf 1990851))) (node (node (lf 9731907717) (lf 3293461) (lf 1098987168514957382) (lf 9731907717)) (node (lf 11208532105) (lf 878301994572759086) (lf 990885382684278826) (lf 11208532105)) (node (lf 7315480645) (lf 783712103512260636) (lf 7315480645) (lf 7315480645)) (node (lf 7449976939) (lf 882780300131205128) (lf 7449976939) (lf 7449976939))) (node (node (lf 88520417976457) (lf 3440961) (lf 765686706665242632) (lf 88520417976457)) (node (lf 62125695688749) (lf 1135023667417153620) (lf 9002956961756329164850) (lf 62125695688749)) (node (lf 1744981) (lf 105559559241772) (lf 1744981) (lf 1744981)) (node (lf 140753663541484) (lf 1004396185324437524) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10268893333) (lf 3195253) (lf 8117396131735627300876) (lf 10268893333)) (node (lf 9076653869361651925142) (lf 8855220860888101011472) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675210) (lf 7896071254737473241142) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 66528440393833) (lf 765703202493775910) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 1409359877) (lf 2056431) (lf 891813887665029176) (lf 1409359877)) (node (lf 2214830105) (lf 1116982327987077144) (lf 8560054952304818077732) (lf 2214830105)) (node (lf 11953940565910645915652) (lf 8855256894083166552088) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638241477) (lf 1117009263874277460) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624254603) (lf 3490079) (lf 990907373118521426) (lf 13624254603)) (node (lf 32438747504683) (lf 1135002774548742190) (lf 828760191729549360) (lf 32438747504683)) (node (lf 5302214727) (lf 8855301932278463594524) (lf 5302214727) (lf 5302214727)) (node (lf 62129722712109) (lf 1098983321566609416) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 14161191059) (lf 3162443) (lf 8707691939896383438856) (lf 14161191059)) (node (lf 11289920815357227327522) (lf 136352529055840) (lf 9003056044246666379320) (lf 11289920815357227327522)) (node (lf 121510330785989) (lf 119853210615852) (lf 121510330785989) (lf 121510330785989)) (node (lf 16846315699) (lf 945860935041040404) (lf 16846315699) (lf 16846315699))) (node (node (lf 6107389979) (lf 3506557) (lf 8707854071681992327180) (lf 6107389979)) (node (lf 106115288719513) (lf 7822284257551779889168) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510321749) (lf 9298122883533751631926) (lf 6510321749) (lf 6510321749)) (node (lf 141303956283625) (lf 1004423674323501094) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 11074183301) (lf 8657969249) (lf 909834883244310596) (lf 11074183301)) (node (lf 864779649611399312) (lf 89620667432988) (lf 8707691955289546227748) (lf 864779649611399312)) (node (lf 15637995717) (lf 927825092565123096) (lf 15637995717) (lf 15637995717)) (node (lf 16040927463) (lf 9298276037806919712880) (lf 16040927463) (lf 16040927463))) (node (node (lf 702640716170477700) (lf 3391789) (lf 1098999268176199772) (lf 702640716170477700)) (node (lf 59926403964965) (lf 927848738104918074) (lf 909834881834975280) (lf 59926403964965)) (node (lf 6510206993) (lf 1080949679992864796) (lf 6510206993) (lf 6510206993)) (node (lf 7584211023) (lf 860285394758287372) (lf 7584211023) (lf 7584211023))) (node (node (lf 14295408787) (lf 3490135) (lf 738667307924226060) (lf 14295408787)) (node (lf 1466533) (lf 684626314640162832) (lf 8117513259410799607882) (lf 1466533)) (node (lf 9003002017000365523092) (lf 7822257252446690033710) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712114419) (lf 860280998322323492) (lf 16712114419) (lf 16712114419))) (node (node (lf 10478164982626875818004) (lf 734170311808974864) (lf 8560054943508725055508) (lf 10478164982626875818004)) (node (lf 11585104751532957909018) (lf 8855391997673941401616) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1135028616763703452) (lf 981886979791339578) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 16980599027) (lf 909832139498405930) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 11208302727) (lf 3293443) (lf 1099000917779185732) (lf 11208302727)) (node (lf 1351813) (lf 113262784528428) (lf 6789167522324991524902) (lf 1351813)) (node (lf 58829174300683) (lf 1116976278525444120) (lf 58829174300683) (lf 58829174300683)) (node (lf 136905372803303) (lf 666607518017028104) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9731956871) (lf 3309875) (lf 7453115184498247565320) (lf 9731956871)) (node (lf 61026049777679) (lf 1135012670153392192) (lf 1098993765584617520) (lf 61026049777679)) (node (lf 102158438020455122562727954) (lf 837769590141796396) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8855513644349823500462) (lf 990868890211549196) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12282175639) (lf 3260771) (lf 8707628891700623392780) (lf 12282175639)) (node (lf 1098979476094877844) (lf 819734300642869264) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 2040021) (lf 954858784957300782) (lf 2040021) (lf 2040021)) (node (lf 8121147479) (lf 1004413778584485924) (lf 8121147479) (lf 8121147479))) (node (node (lf 14832345237) (lf 927831143100301328) (lf 7231952420594004721684) (lf 14832345237)) (node (lf 16980123805) (lf 6715317487938654404632) (lf 16980123805) (lf 16980123805)) (node (lf 827427) (lf 9298113881832055013440) (lf 827427) (lf 827427)) (node (lf 14020102025498824900700) (lf 108864469516336) (lf 14020102025498824900700) (lf 14020102025498824900700))))) (node (node (node (node (lf 1597573) (lf 1007711) (lf 909832140035276850) (lf 1597573)) (node (lf 1826977) (lf 878297595049787416) (lf 8707854076080038838292) (lf 1826977)) (node (lf 1597507) (lf 6862972505321892069400) (lf 1597507) (lf 1597507)) (node (lf 7315726437) (lf 981897974907617358) (lf 7315726437) (lf 7315726437))) (node (node (lf 10268844169) (lf 3424537) (lf 990902975072010314) (lf 10268844169)) (node (lf 15637733513) (lf 878307492130979886) (lf 6789203553321033809962) (lf 15637733513)) (node (lf 7315480589) (lf 7896026204447548293148) (lf 7315480589) (lf 7315480589)) (node (lf 16040960235) (lf 1004411577682149384) (lf 16040960235) (lf 16040960235))) (node (node (lf 87970662170764) (lf 3547567) (lf 828737101985349640) (lf 87970662170764)) (node (lf 35737416605713) (lf 1080981571400237142) (lf 9003074055346641010738) (lf 35737416605713)) (node (lf 64327135158341) (lf 954876376337989676) (lf 64327135158341) (lf 64327135158341)) (node (lf 7852679251) (lf 1004400583371014164) (lf 7852679251) (lf 7852679251))) (node (node (lf 10268876937) (lf 3252619) (lf 7453367388276404027404) (lf 10268876937)) (node (lf 35737953558553) (lf 7084369458605781860368) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956382669815962) (lf 9150449851752004452406) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 70926621122617) (lf 1004400584578973734) (lf 70926621122617) (lf 70926621122617)))) (node (node (node (lf 2483134469) (lf 2023615) (lf 1004418177973239864) (lf 2483134469)) (node (lf 2214797329) (lf 89620667007004) (lf 828752495148138532) (lf 2214797329)) (node (lf 1630279) (lf 837753100017549336) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 981902372954128470) (lf 15906676901) (lf 15906676901))) (node (node (lf 13624369291) (lf 3227941) (lf 1062964973599031378) (lf 13624369291)) (node (lf 102816082649227) (lf 927848737836482614) (lf 1044932977064558640) (lf 102816082649227)) (node (lf 113813078204559) (lf 8855364982673246896156) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584194605) (lf 666609717040283660) (lf 7584194605) (lf 7584194605))) (node (node (lf 14161436819) (lf 3244369) (lf 8707908112678497615880) (lf 14161436819)) (node (lf 12282388627) (lf 1135039060579942512) (lf 8560199085085080240196) (lf 12282388627)) (node (lf 117112149942421) (lf 138546787385388) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727597867123) (lf 990873288258060308) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12550627475) (lf 3408255) (lf 6272631656766815633428) (lf 12550627475)) (node (lf 1581241) (lf 8855301925681393827856) (lf 1581241) (lf 1581241)) (node (lf 6510321693) (lf 1080963973644025910) (lf 6510321693) (lf 6510321693)) (node (lf 16712114361) (lf 1098983323579875366) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 1105927) (lf 17249050865) (lf 1004418178778546244) (lf 1105927)) (node (lf 352291) (lf 1116999920441557020) (lf 8560172045895129923620) (lf 352291)) (node (lf 15637995657) (lf 954846690329395224) (lf 15637995657) (lf 15637995657)) (node (lf 16040911047) (lf 105014501302310) (lf 16040911047) (lf 16040911047))) (node (node (lf 85771370446980) (lf 3359023) (lf 1062977062656868447) (lf 85771370446980)) (node (lf 59926672416781) (lf 107214866743354) (lf 1062957271447273520) (lf 59926672416781)) (node (lf 925713) (lf 9298275991627431346204) (lf 925713) (lf 925713)) (node (lf 7449927727) (lf 882810539720867852) (lf 7449927727) (lf 7449927727))) (node (node (lf 10537312389) (lf 3440987) (lf 8707601870102859120652) (lf 10537312389)) (node (lf 16443138213) (lf 702640709660016656) (lf 9003074068540780544074) (lf 16443138213)) (node (lf 12618104422856248573974) (lf 7822284274044454305838) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139104933028069) (lf 860285396368900132) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 86322065875085) (lf 89619861700624) (lf 828743699055116308) (lf 86322065875085)) (node (lf 12550758555) (lf 9150548910053085855760) (lf 12550758555) (lf 12550758555)) (node (lf 1826911) (lf 1116994970223116346) (lf 1826911) (lf 1826911)) (node (lf 16846315707) (lf 990885382885965866) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 11208417415) (lf 3178761) (lf 945864786217418822) (lf 11208417415)) (node (lf 56628540203047) (lf 6442811427) (lf 891803990382477350) (lf 56628540203047)) (node (lf 120410416439435) (lf 783712100156801052) (lf 120410416439435) (lf 120410416439435)) (node (lf 1908967) (lf 1004392885984198664) (lf 1908967) (lf 1908967))) (node (node (lf 13892706443) (lf 3506487) (lf 9002641686692668473352) (lf 13892706443)) (node (lf 91277957943849737030778894) (lf 963883583041880142) (lf 1062977062656868400) (lf 91277957943849737030778894)) (node (lf 118211795902611) (lf 963870381587218476) (lf 118211795902611) (lf 118211795902611)) (node (lf 62129856913457) (lf 1044957718492545036) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14429642887) (lf 3211625) (lf 882782497342357516) (lf 14429642887)) (node (lf 65424767508531) (lf 954842291477250064) (lf 65424767508531) (lf 65424767508531)) (node (lf 136353804877976) (lf 981880382721572910) (lf 136353804877976) (lf 136353804877976)) (node (lf 7986667575) (lf 990896932388569124) (lf 7986667575) (lf 7986667575))) (node (node (lf 270359) (lf 963877532305375248) (lf 8117396136133673811988) (lf 270359)) (node (lf 532543) (lf 8043483061248158040088) (lf 532543) (lf 532543)) (node (lf 1892581) (lf 9298122889031309770816) (lf 1892581) (lf 1892581)) (node (lf 141304224719085) (lf 115461539381296) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 1204363) (lf 909407) (lf 1044940128856637490) (lf 1204363)) (node (lf 1826971) (lf 878307490654584856) (lf 9003074038853966594068) (lf 1826971)) (node (lf 680003) (lf 783709904489005080) (lf 680003) (lf 680003)) (node (lf 7852630117) (lf 9150666037728258162766) (lf 7852630117) (lf 7852630117))) (node (node (lf 2885787659) (lf 3440925) (lf 1044957722653294666) (lf 2885787659)) (node (lf 15637880969) (lf 954870335063883822) (lf 8560118005998136262698) (lf 15637880969)) (node (lf 893021) (lf 9150404801462079504412) (lf 893021) (lf 893021)) (node (lf 16040943819) (lf 1004418174752014344) (lf 16040943819) (lf 16040943819))) (node (node (lf 1812111379) (lf 3293509) (lf 990866690986606600) (lf 1812111379)) (node (lf 11215908654132681342992) (lf 119859854442586) (lf 8560172056890246201400) (lf 11215908654132681342992)) (node (lf 51132995510293) (lf 1135020364117164076) (lf 51132995510293) (lf 51132995510293)) (node (lf 7718199347) (lf 882786897200971796) (lf 7718199347) (lf 7718199347))) (node (node (lf 6789122479188201341064) (lf 3506553) (lf 8560181039900245147660) (lf 6789122479188201341064)) (node (lf 1405158271937331224) (lf 9150404794865009737744) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 68725987057755) (lf 8855364996966898057270) (lf 68725987057755) (lf 68725987057755)) (node (lf 13872496543863466164280) (lf 1004410480183771174) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 4630814725) (lf 2105473) (lf 1062954527768805432) (lf 4630814725)) (node (lf 6509830161) (lf 878301993364799516) (lf 990882084149395492) (lf 6509830161)) (node (lf 12027736546106338197510) (lf 7822284261949826400280) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9003074085041038983332) (lf 1080983764853325914) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 24740957921293) (lf 3162407) (lf 1098993765584724050) (lf 24740957921293)) (node (lf 1053944579064422562) (lf 100066497658934) (lf 891813885987192880) (lf 1053944579064422562)) (node (lf 999912930287337614) (lf 8855392004271011168284) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 139104396091621) (lf 1004392886252634124) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 15944596496389) (lf 3195219) (lf 6789068428839538032652) (lf 15944596496389)) (node (lf 133603213631667) (lf 684626311150501904) (lf 8707809066472044118084) (lf 133603213631667)) (node (lf 14832803989) (lf 6863008546213539004462) (lf 14832803989) (lf 14832803989)) (node (lf 68727597867093) (lf 1062954525352886292) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14698373275) (lf 107212852977692) (lf 7748371182666264117268) (lf 14698373275)) (node (lf 2039993) (lf 7896134284241535614992) (lf 2039993) (lf 2039993)) (node (lf 68725718556701) (lf 7822284280641524072506) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445854497302812360888) (lf 801734198536060970) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 4764803079) (lf 17248952513) (lf 1044942878508122180) (lf 4764803079)) (node (lf 1400995) (lf 107214061027372) (lf 8117477209723059650596) (lf 1400995)) (node (lf 1908873) (lf 963853889584152600) (lf 1908873) (lf 1908873)) (node (lf 15503777959) (lf 122608834625599) (lf 15503777959) (lf 15503777959))) (node (node (lf 3154255887) (lf 3178801) (lf 1099008064269221996) (lf 3154255887)) (node (lf 11068532859376786292748) (lf 927848738507571264) (lf 1062958370958917680) (lf 11068532859376786292748)) (node (lf 50033618231379) (lf 927837185984806956) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175194343) (lf 891789698409218060) (lf 16175194343) (lf 16175194343))) (node (node (lf 1237015) (lf 3375457) (lf 8707610877302113878028) (lf 1237015)) (node (lf 2007225) (lf 7084252365015470014480) (lf 8707908158857985982556) (lf 2007225)) (node (lf 16577650887) (lf 9150449847353957941294) (lf 16577650887) (lf 16577650887)) (node (lf 16712114389) (lf 882810541331480612) (lf 16712114389) (lf 16712114389))) (node (node (lf 88521223348365) (lf 819744752043212816) (lf 945837291111579668) (lf 88521223348365)) (node (lf 1581243) (lf 1080943082923098128) (lf 1581243) (lf 1581243)) (node (lf 778319) (lf 927847082797678656) (lf 778319) (lf 778319)) (node (lf 2072701) (lf 1062972119015325738) (lf 2072701) (lf 2072701)))) (node (node (node (lf 9739988966106397196292) (lf 3326217) (lf 990900776048754758) (lf 9739988966106397196292)) (node (lf 10847144912192639614982) (lf 131948911886371) (lf 7231952430489609371686) (lf 10847144912192639614982)) (node (lf 1053955576127045770) (lf 963856087935975452) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16712016101) (lf 105012487651336) (lf 16712016101) (lf 16712016101))) (node (node (lf 7600842263877932630150) (lf 3359035) (lf 7231790284410349322248) (lf 7600842263877932630150)) (node (lf 131403384938639) (lf 1080977171206242382) (lf 9002839868166017318962) (lf 131403384938639)) (node (lf 133605361377491) (lf 1135007169977434156) (lf 133605361377491) (lf 133605361377491)) (node (lf 7584194609) (lf 1098955282677751820) (lf 7584194609) (lf 7584194609))) (node (node (lf 13745439023113) (lf 3244397) (lf 1044912086343614476) (lf 13745439023113)) (node (lf 93696104730989123407757334) (lf 1080943082922672144) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 67626206978075) (lf 1135002771931267118) (lf 67626206978075) (lf 67626206978075)) (node (lf 16712130743) (lf 1044925280483532836) (lf 16712130743) (lf 16712130743))) (node (node (lf 221199) (lf 107212048171024) (lf 7748515297854340235284) (lf 221199)) (node (lf 1581247) (lf 9297861658262689251352) (lf 1581247) (lf 1581247)) (node (lf 1876131) (lf 1080969471202164800) (lf 1876131) (lf 1876131)) (node (lf 17249050845) (lf 122610311200816) (lf 17249050845) (lf 17249050845)))))))
set_option maxRecDepth 524288 in
private def p40379 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe2e201838a871f100c1c7434584c20d12162c25f0589112e211844a88ff109423f4481884a1202285c4270a15165e2f085968b2717842c945918bc216422cac5e10b2951b6211946ca867109ca19542b84be50aa9d9c40327651536028854ca91b1b8c388548b82425036198940d029122762ec85e712c226ac44e83f9034a4eb40e880db017a0442a44c18b12c6225e4ce8896915322a41065487807a10baa42c149282e10baa41c8f7129f259c4a748f5933a23d2a40c6e30e1551fe078947d84920462a3dc74928f310bc48f8992a8ef0484a245475911e264aa39c635086951c635e86bf0c2551be0de9398a8db01e432f844aa8d703e407a8028885f106421754698bb2214c2f3546790a616cc0a0945127f25182a32c5b32881518e20280f127395186119945f834a073a99dc51b26754cf6291851b267907de42585dd28b2137c4a98955136a26ac4af894b0bce07dc2aa545d909616cca28945b846a25a40e788a5922e2292a20c241288151660d787cd09be160a8dfc249033d46f68df9253237a145492a54578dbe1b743095455880605bc1c5545392c6266e4ce899aa8a3176411a85b30bcd513e6f58df309be37eaa26d219268a14649ad544b904a20b44045449883200f40a39417085d511e7a490c10a3241ba977d2d923ce146497754458b7a16bc668544390ae4f6c9318612a883176442985e727c6103aa1fc4250d4e184aa1ec20f0432067a465c909119550ee10b8225033d50e60298434a86f04bc28554358bc615daa19c5e10bc61412931c65d0cb220f2198c25906614706121819e8a13109c0978508a37f498c8df85112381498e28f851924c54f6e42b93daa863109c284542f8c8e017c3348085285b25ec43ec95d10f950ae35380b905850c1e2028306a853186c33454278606508637586e70c25507ea0f94212332123c8d75421a83e5084246919aa84b186c217542384b60a341c7828aa843124ca0fd1a7234612948cb541d894212742459334a1db43b488b810522e943b6083810921d9506e24a849126850ad612b80a70569247e4ae891ea833048c01d851b275e4ea40a3488f92ba223aa0bc9211123242444854158c5619549fa54138da20ff418a80df05e95046423840ca81f188c3498257013e09b415988c7116550364748888a8174fd442a883ca813108c2f285e3089523a64d188e882371adc3598d36822b046c1098114a80f0924a02c0f30225500ea0186270c464d2aa01d2590c3e496aa00c1370a190df61fd837ca7ff21e448d53e187ee4f8203ac42300ea03f4225434180524e0c1a0838ea7fb02bc23e53fb8bc605cc01481b10455235e4da88d6a7f325849fbc9ab11394fd63e887cf0c254fce12680f10231036634f86ee81ab035400880d8a7e302bc23f441587fe21741d88414a7df0ffc20a53ed834e1612260c5e501fa13029f5c0af09014fa63ea84f90b254f9e31593e58d361b129f1c91312cb259c4b253e1848210429efc049272600a29eec7cd035e0f3a9edc6dd10794f662f084010fba20f29ebc0f1049a04429eac523024205229e9c61d04d54f46326806908814f3e13493cd81064f2e45a8879934a21e29e4c05f02fa02129e3c1c10ba54f1612988b304d54f0e0f880d6a783215c40453bf929226d444953bd900e1b1a9ddc2c704d14ee640383f2a76f1f94290874a84db094c01b82d904d9075e06781d703be08aa4bfc99712fd4ed60f2810f821e033a436c86d13221d2a9d9c78902f20e3a383c7070e0a20f29d8c51b024605229d7c62704d94eb611a820d0bce229c4da895ea75705249d4c8b9111b260c44653a782ca1dbc9d2c18d0f424e8e44c8967133d4e86370870ea73f084c108830710660e429cec6e3060d4e6e1fd81630ee20dfc3d088f3136a26629ccc7d30b2521c643882d505a643d2438d0e705ae44223dcc0ad019d1eae3d587b910791c4e21288708e1b1c34413871290e31a9c05c847e90d3186443c887d10d221c44c7897b0e924e5e2f98668a72b0da41a791eca71b0014001938ca72704ac094822aa72323a44d1898c89831bb42604305880a0c129c7c5e50dda13129c6c71906614e2e2f284c0925f4e04115492b92ba24aa491c9a3125d2196432892291fb248c4d189748a9b10842a648c79346231a43ac87511f925064368940800f001c00093898c8e10fa9c3c66912ef21a44bb48ed90da23b2492c8691249230646089a511d54e164d288c08a9b18e42a684348603101418048c99182269446448a191a62624450524ba37a0d7492548bf934622fa443c6490cd11b2e4c4888682e705cc0bb80288d8f1b2c2fc86c6a70705d40b88028a70305b40b58028a6ff1f4c0da8592a6fb1c3c31587108417082c0ff87c907a21fb49bdc8ff136a269a207c3f7081d4de605f810aa6ef4dd48b082d925254dd616a82d3058e45ba9b9d14f24860b449135371a4d6491416b9158a65b1c0437f932ca6df20a44138423084a13129b6d36d264e12a498d536d892e1244990536b8c321e643a2536984ba0074302828a84d3094c1345367a6ce2ba44f68315152d4d9e9b38aa90622281a989d36925721c0498953698dfe1bec95b536786260c744ee513980e601dc11550f9809a10d2872d36721ca00b40189138a1cb4d9c87c803721c94d9e01780350076439a9b2c2410819) (ReplayFast.packedGroup 6 0x556e4518904a9cb06943e494e503a1539ea7381ceaab322943f5555787f223fc43983cf02be0c9c1c7555584361652aa9c97712d9553e1408303060220ccaa7555185020c1caa7c221072152a607e94a8aa9b19a44bb891aaa971984154554981320462aa3c45f0e2155160269472aa875284a49554184360462a9fc447097d54f622384c2aa7705040e6553992aa2582a9bc40f03a2228c489550baa1610ba9fdc6890dc254720d9c0cd27f506c60d881b3005154d613982a8aa67058c0c65531a2fa45dc246917aaa5f1e0441e472b8e5620f2a96c6692a5725dc45a5529aa52129c24a92ceaa534b4c24892e4aa4f218c4598268aa4b211c2075523834a1f241e855218d3a0afaa8ac6e301e21c44a8a8118aa3f211ca8d551d90be1c42a8dc40f0fda54664c1890caa2f1aaca6f5515852e4e72a89c281072208849ce5511855e0f42a87c971129a155aa86c301060e1b9c161550b917a2482a84c095049253b4a83c221033d54163e684650b09540e20694af031954063ee8596a9ff1b8ca7ec6890e2153ee12583c127dd53e604c94dca9ef02649f954f58b2e165427985d4a9e71ddca78c1690aad53be0d285b9046a25849fb80c103a153b604a8249022153ae0b7838ea9d3012406843438fae06dc1a183dca9cf4fdc45454e58fda229645289b0a9c71a24a0c54e181320452a6fc6890e1953760798118a9b706bc3e683d0a7774eec0e854d9812e51f2a6bc2c107b9115e07984c30e22115c08c54b183aa52c40c454d5836a1652a69c21b022553463e38584a99f115408c5407812e501aa56c98511ae23fca5682f484171f243f6820b134e235c17a54cd837e1f742ca54cb888612faa64c141039d531e11994c590a2103aa61c0f10609530620782e311a62442a5fc853081d52f69fc81d0a97703c4a5554b9834a0742a5bc0af01ad52d624d9176a967202c207498b922a262aa58d3f7112952be44c8912a95b07fc1e854818d925202a55c6e3060952a63768304a94f224445854a592822472435c98110d5528e3e38582a943260c4b0549f922652764b29468a937247c45748cb919622c2a4cc96f12bd01b6225846080d701ac036822aa92f21bc457545984964fbaa21c20d12e5509e37084c2a84b1894a3d541b8dc21c224d2c7c7134950663708710a82b48e43129244a8232114a07c5b929254fb628b91d8a7b71ee406780f506014f563718302a7a7241c4b453cf91fe0f3a9ddc0bd02294ede3f5861f0fd9227611a889ca76b0974a2153af8c4a4f120ebc04903ad0d062018340a75b17649d641f78ede07da9cfc405284d4e6e01893ce8bcf212c2f353958c3e4eda9c4c39b27354de61189378a6cb176ca2c49bb892e506a4dcc033284926de3e893da886b109421a49b584ba50524d9c3f7282126ae129941893530b64a0749a58bb64fb24d1c215273d267620d9388932f00ec9d7499184a64f4a4c4c0412769259e01e93d492bb18749dd495986ce4e52196c25906590996129826488230fdc20842f587fa0bd2159c257056511ce20e84728877106c21d4441883611021bfc3fb06fd09fe12a827e84f7095413d427d84aa09f213cc25504f10bc61fe82f087030fec1c042f787fa0bda179c3fd05e509ae129826a84cf094c133433384b20cca197c259065d245e1fb9364881b0fdc206440b87ee102a204c3f7081113b620f84ec887b106c21e443f883610fa274c41f09d113c620f84f089d7107c27545858bb616122c0c5db0b0122ae48b88aa922b245c48a4907922e241a106c9670419228e4b388a29213259c4ac489992ce2262006c9090019239e48488e6917b242445e487f921221fa478c90911e121be4ae886e9273257449c488192ba22024a1c95d1285261e4c4898691b7262446d48d39312234a4a3c99d128d25364ce894c930726ac4d4495593562552480c9ab1201233e4d588ce92df26d44b74873936a21ca4a9c9b512a525264da894891ff26d447f48f3936a23ca4c0c983132123ee4c188fa926f265c49b48e3932e238a36dc9a50db524d64d2893491f3269447c48e1934a23824b5c9a312d5218e4d18862927b268c49e4821936e20824b9c9bb104125c64dc882092df26cc41046db93021b6a2fac96f0be925b64b685f492d725ac2fa48b192e617d2457c9710be90836457820c915b22b410648ab91620832453c8ab041921ce453820c801b21cc006486f90de0032435c86b0019219e433800c90c7218c006549580a21524a4743cd87f20f321e7c3f9079d0f461fc83d08b07176c2c145538bba154a2aac5dd0aa9155e2ee855689df107c27754938bb2179aa39c42128e551be2f0946ea8d30904a3453998bc24e6287cc42121f150e62109438a87f097ca1f5437884e50da9f0c85327c10ad634a82b4a7fb10949fe54018e6250029f5c42527d509b6311826ca7bb0fe49ee53f1884a4fc29e8c41b27a14fa62f093e8a73b10149ce537f8b8e4dfa181c40506050c262028308898b179426242bd84be0af2160c25f05810afe12f82bea923109487c458f8bc2163aa47c4210869120e212848288fb109423e447b884a11ea25fc5e5097d12f62f284bc89871794261438d88060e321c8c40307210e4e20183928a0b109c28243dd88020f72145c25d05150b0e12f82c28a1b109c2864507884e141a2b2c5e30ac9)) (q (ReplayFast.packedGroup 6 0x26ac0c28e792c1629a4760562d8802100cb09c1370e620d12b05c45d093a3e72ae3c69b0d8129a66118f4b06ee00ec53482691176247c22c8dc5885e3e72534c50f0a463e7431790f88daf100420187150e2e0d1409b8fa886ef3c24b058fb306ee371476043779e12582c7d9962b06a23e541b58fb70e32308c7a5862706ba3e6472b8831080220ac1fa8403080a0ffc05e81eb2c2e0fcc7c687df10120b3c2cc8cdd14d234046788c7b07960f241bb81d311361b5c3a38995117a1164134803f1f391b5e31382530f2e25bc13386d72b8d582e6118f4b2c1658c47c8cf8d058e3e42b05d60b06a23e541b58fb70e32308c7a5862704d222e44c096130e921d1c3ef836b1f6e10041ff83f303de58b2b09d60b06d63edc1ff96130e7e3454403962d9f5a116428e8f9cac270dac7db835d1f32308c7a5862704d222e44c083511f2a1c6420083ff0e961f7cb09815907e5584e20183ff1b1a0e6cb098c3eac17308cb058f4aac571a4cb158f8c9b8b12ac2548fad1f3a18bcb164c3b9c0a0e6c6ca4c2398460a746e2963918753716611829d1cf23e441ad8f990446089c10a840506ce3c240cf81852c7a0c2c18b81191681308e6118c3b86ce3c22611c3692c8a04ec7d88dc52c2e3e341ad8f99044610044158215106e10147db87bf0c321e64b178e79033e06146118c11055e30eab17c35b1f321014b178f91069e3e5438c94750e922634474938d072e591c1858317172202546115647982233ac04a8311170159167d8835b1f3220ec415883707fe3e441b487111f6e1efc38087991c09590e1b487be9867100420283ff186558e609d8dc52c2e3e341ad8f990446100410a840507fe39e40cf8185186730cc60c82af180d585e20084052c4937161ad8f99080220ac41b840507fe3b041b48fb72c2e58e4b218fb10f7e1e646e28d5f055e3e34b188fb305ae3e42b21d63906ce3c24760835b1f32088c113821507fe0a7473c8111033e3e440c28103168d58e6b0b8ec106ce3c2401a83691f6e0d3c7ca835b1f32590c7d8963928ea187c7d996311f1a0b247c8563986d258e2b21cec106ce3c2401a83691f6e0d3c7ca835b1f3218643cc94750a463e74b17844d1cf23e84b1fc185285d585e1b383691f6e0d6c7cc8223042a58fcb1e8fb10f3258d4b0b8c10ac830a740cf563f86d20d6c41588370f7e58f61b38f0906b63e641118227042a0a7408c8e79033e3e44084963b830a2cfab1ccfb706ce3c24b1bc5232c0158d620183ff2c67344c1cb8cfcac6310042029520a8eb1c640909475066223bc474888f131a051c1ce8748a8eb0e641cb814728ea1d22b17c52308b63e72b16c4a9292a3e72b15c401080a1a3434882c501723e92a41d4832bad58a60828088ac4f18d4aff5625815a0af2b11c14727522642b10c6472c3f017c220561d8076586e0a39619a75209aab0bc09b033d58563239428ac27065c15056118ab21422b07c6390a8257fab06c4552852191c7d0560b807e5802b04c2690e92581e4c088b8ac0b3ecc16c8ec0ac0718a4b00c4591f3957fe023948eabfb1c643a455fba906155aafcc3f90f9225baafbc8f3121557d612f825d060557ce26f84650b464d3a397c85b0d0e1c2a395c72f0e5557c63e487ecabdf00ec13255ed818208c40e855eb8ea21d84a1045f5928217d2af4c82510661c2aaf3c76f02ca155aaf2c0310c4e578e04295e1a79609aaaefc66108c157760df87dd0b2555c64229570abb703b40778028abb306943e483ceabaf1ddc0b4837eabab0934ae155d3855e548aae8c3b727dd573e2dc81d0ab9b05943b78554ab971704a7255c987d6035aae3c8bd11615716314842eab870eec42e93eeab8316e435a94e4a7a74f4ca4955bfa70600a419b838ea7bf02b412f93deab5f02b406b411bab5e046c69955bd846a069c2d094bda97a524aac1c2352b0556ee67d95b98736058c3b8837eab6f56dc16c82d7248156de8bf82d522a956d6ada917505aa4542adac2d905ae48daad9d19305a6493aad8d26725ee0b4c8d855af82361ae472555ada856097c2cb80b503720b0c3058028ab571ad43f755a982f215925ffc59f17fd569e11d818cab4b1dbc3ce55a382c6059467b5353a83e26ec99a84a926a5568609a8133045533362da85b70b3a3332661c5b50b6e16bc6614dd18f921f1c6e8559f801e006406b559d820203525e3d59d17c2131c5e3559d89aa132c70d559b908e1f1c2d4951aaa7b03ec370953cab33208c3eb87db26fa184aacbc84f0d6a1f1c2cf87ecab2b132470d5587ab0e3922ac9d5931c922f942678e1eab27564c26c84d11c35564e5f084cd178d564637680fd098555a60b49568ab1f0abca6d558d83c24e4aac5c0ad119b1a7416041f98da20abc16f88cd11a6235c48882f503f25312a5fc241297d562615782df119a234c46b891105ea203c2075587898e387aac2d58517c2134c5f2558589aa135c7245583834a1f342d0955b87a2556c0e855818082033aabfc05d04fd55ae376956aaafb0c041108392aaf71a9416155798f8e1fb2abbc5b50b823342abac0c129c955ce2d8823b2ae3524ca5087ea84170abc105556fa8d60c1aab6c427084a1642ab5c0fd060d55a63bb837caacf1304a1594a8aacb208c41395638b2a558610d938aaabf0eb49f78825104e5542aaec8a503a1) (q (ReplayFast.packedGroup 6 0x9a27cccf7d051a40f27a5c5df01d60832771cb4307322d1a762c1212c453a662a8943120311d7e7ca84011076089c201840509861d7ca1c948f001e0044009802b00a2011c026828b0c02180c33b82c508fe0d14762848b1e5241c47e78e991ed6405c20d8257059a027c02f81211e1257ba762cef31d6a3b747678ee31cce3aec762841b04b2048402f80a713223c2643788ba8ebf1d7c7848dc510620874294853b0b253c263af853b1e96121c22c845b1d32426c41d82271056085438881191e123fca7cac403080a3e3632f807905153d2e22c8227042a55243af8f4b08b63a827a5d0c3105620ec3888ffb1e1304243808ec1978a131c5ef4e7980760614b114dc58806101423d847d1ac31804570c01905151d7e41d8227080610142618445088e0a2a29bc69b27d50dde418821d06ee3c243af8fad15c23e74028849f0942121c7d98ec11f4a18d4057869b291e120429b8592984707ac0684ae18ebe12647d6475f8ebe3e741bb8f09093a12147608fa514d301240f694b68ebf0ddc784883b044e0144a4a854928e617e47d984a309123b047d293f1089a130a36bc64708750dde36b83771f6e148c7ce875f0c6a3ecc2fc85211f5a146c7d484a309123b047d289ab8b0e4faa3afc6d706ee3edc2918f9d15c222ec43e850f18463d2c01d90f92bfe3b0473c844d1f42017c082808286ef1b5c2878a6918463d2c01d813b044620c410a821d06ee1d7c7d6851f1f3a18e4aff8ae11176223c0a181c90b66169c760835f2922067c2ca8c648ebf26ac1af875e935718e43198f9d09363eca3afcae1116a25dc36b850f0ebe3e7428c8fa90e4a2014b1e87671f621e34b068d608ebf2b8445d887d06ee1b5c2878c231e9600ecb0195ff1d8258a473c437786be1b5c2878f99030a39e4b1b8f9d0a3e3eb41bb839d0dae29a46118f4b15c2201445988b52c0223a44bb8fb1135618749cb46d794d2308c7a5803b06ee100c57088b3117622e4474888f130205240a38f8d0dae3edc6e2835f2c923e641cb839d1b521d743af4dc594d22b8445988e9117226046118f4b007622ec4478149028e3e3436b8fb713570ddc1af83531f323e541cb83308daf0ddc11986d70e961d24423839d081a3e64487834711ea3e54adc83308ebf26ac73c8f8d18463d2c01d875f1f5a2b8445d891f0a7a57fc6e249ab98463d2c01d8a6913553e366118f4b0c5218747ce84591f61371e4038dbf83e20fca3afcc231e9600ec3af8fb70c4e09ac3af8fb70dae308c7a5862714d200ec578c8bb1172223c4c08f8c8ebf29a46118f4b00761d7c73c89ab95c222ec4478147030a26aa570cc231e962b84af749ab86be3e623afcc231e9600ecb078f9d0c521d7c45d826a8ebf308c7a58a690076223c0a484a51f66200c4d5437798463d2c1bb8fb10c3a2b846e3803b14d209a445d888f15e23eb4b158fb71b7e05242e0875e9b7f371cb158fb706be36fc5788fad0a1e147c7ce96378c7257fab15caf11f5a308c7a583771f6218745708dc7007609a445c89811176223c53486d70a423e360a4874b0fbe26aa578caf118463d2c1bb8fb10c3a2b846e3803b04d222cc1298f8d2c8a3edc36b96371f3a0134a398fb3089a58ac7d0841b0c8e25aab1bd6451f6e3e345708dc70a4658dab22caf12c1707c420083ff2c0b20141f94f8d98463d2c1bb8fb10c3a2b846e3803b04d222ec48f850f0a763712578d60b1f3a2bc429d96452c163e747608c231e960ddc7d8861d15c2371c01d8269117629a4129960528e63e34023809f1cf211347d0841b00be21ba578cec118463d2c1bb8fb10c3a2b846e3803b04d222ec4478a690276085410e83ff1f5a07cc0e4814915e216ec65956459f66128c760560bac163b02b17c523085d582e6118f4b06ee3ec430e8ae11b8e00ec13488bb111e29a420083ff09523ecc25384911f5a3e94403869b07e61b240e086330292148c7db56058802101434e947300220b12b01c6392c5d371e784835d1b8d3e4629d94729caf100c20283ff1a820e6c60c4dc798460ddc1514ae198462b847a54dbf86ee358661182a686ef308c7a5837715c32b847c84c33830a30ca570cc231e96585cb1896049357070420083ff07e50dde6118f4b2c06308c7a5837700760ffc13488bb13563edcb05875f2c8a2b84578c3f118f52b8640285bd1f591d7e4478a6918463d2c01d82531cae10041fa8403080a0ffc0a38149045e1d7c6f78dbf1aae3634570875b034a058c6f696472b711d7e4478c231e9600ec5348149028e08bc1298e5708020fd4201840507fe1d7c3b28e0915e2371c6cc8d612b7206940b1964791ee083407380e310dd582e4d58fb70fbe5914b0596472c930d4c7ca871f0a563ea2b23c40108060ffc6df8d8d06560d4c7ca564586ee26acb008fb6ac7b143c31685191f521ed4b1cc7250ecd5806287862d0f6a1d9c3928fa90a325802b05c9ab1f6e308c7a58377007609a445d888f116623a453483ff028e0524b05835f06a63e647ca833107361ed429e8decac6f0ffc684562f8a8e43e2b05c5c11f591b5e38c86d71f2929a609181211f5258b47ca49ab98463d2c1bb803b04d222e44c088bb111e22cc47489ab068e3e540908719066258dc3a58c231e9600ec3308749028e21049c449ab8e6a308c7a5837702763e641b7962d1f52) (ReplayFast.packedGroup 6 0x100c20286332cba0a2c30088030d8159767818f951eca01bc7398e99030a0d7c7ad565b8d5a3d7c8108f7d214214247ca8f650c8e596c7c3863310021d9c30486c10de2199ab2dc6ad1ebe40847be90a10a123e547b296552cb63d6ab2cc6ad1ebe40847be90a10a125962b2dc29308c159667ca8f6506d63e1cb2a835d1eb559563cc9614ac970dac7c345099f2a3d947be897512f6219448f96471e0614247bb836b1f0e14742178039000e123475d84ad1ed6592634d93f08a133df44bd891f2c8e3c0c4ba85091f0e18ccb24450990ca3e547b28647083220c410e8403080a592c4dc842f1ce6000401c800700de0a4c2208ebb05163d6c2a886032c521e642848f6b0b2e1194714564b90ca106428b8f712c5a3d5c12c871912d63e547b28403080a592c14586030a1250dc2a885870876119c7b5564b8d1a015c00c843f095a119c23f8f6aac93100c202836510021d9c301828b00de0aaab23c03d085e583628c85230a3e3dc47c38f770e4a51de31990b790021d9a850cf951eca191c20c8403080a143c8508e7300de0a4c1458f5b0bee180485b897512f6219448f842f000200e475d96291ed612347bb9477007a3c0aa3bc403080a01bc145860326d209742008043029e00a41a28f5704b202b47a7869512d61c642a58f86a16f191cb0a86670f321bc47c387650d814286323805f0a1e10644dc891910ca10fc48d8977124221fc019808309a2199a810c3bf0f1a3e547b28f7d107620ac2018837080a3d6c3df86330eb64084739806f0516180438886c0a04300cca17818506d63c0a80fc5870a093aa629194769b8b00fc6e2826a9d33017c0424e859d5e1e647444e7d80760614af146b18206020a356ce7d1f2a1ab4822905f1ebe419432386b11d1a00c4b2c826a8d633e54822864705263fa481482d50dfa1e64133952b0cc91ab673e8f950d5a591c742849b1f0200fc3588ea9052640fc13587991b8b22d44bb96148d6300fc323871904b2106402f960d1d3221944b5842f087e147428b84ad08ce432485b90a10b0e3712356ce7d0d5a3df480f803f2c5a526c85946ad88323e543568f652026421c129803f2c5a41dc38b851704d622cc45d88b9123e26044dc874b2c9a1ac44b546ada04258b43568f81216e00fca4dc517272f542c13546adac5a191c20c8401080610143568f710e2e145c9cb828b0c02180c1a2801f025a0b147818f4f007a095c349949b085d4e5e20c84010806101402b8019003601bc1a28e730c1226e416289191e9e095c9cb46ad807e094c323841904d64ebc45d88b5123e25dc21796150cce1ce4356896a9cfb10042018e7d2c924084b25801b068a1c9c835849b21bd592e81096552c95596645a89770cce1bf47f4565780be061404256558802100c202828b0c060d14096962d09363e0485b8f3f007e2644b29c5192a15594637d8666a0433e5480690131eae408401f89910c8e22d44bb86670dfa3f8ab25d06b06a64032b24d0db06a6407a73ece7d1d0a417ab22c0ad058958ae0f880d0ac53180432093f1095a10fa742c49b21a939f620184052c8a58acb268e7d20d63a34832829300de3fa4814828b05aa1bf42fb86010c06099c45988b7116a23a44bf89770cca1e34742850f0a5615148298f1d0e3e049c01d8ec507360cc2742d0650ece1f7c74286bb0d263f1273ed64d007e39f4802952d932222d44bb90178e02199a742c401080a0afa73ec03f2c9a123ca9696011cfa1a3434996491f761bf480b82689cfb123ca968e850e2a1c7c73e552d807e5934b25952c9cfb580401f8403080a594473e8e9d059e09a445d891f085e1294254850f1d4258a47335651807e5934201840500de0a2c300964904d222d44bb86670dfa3fdc25284a91ff626ac765564f9fba3f92742c03f0832593412c8e85116159367ca8403080a1904323828b00de3a4ab25c831080220ec20184052c921804354828b00320af2b24c401080a0b5416782bf1f7558aeb228f95080610147af8e731eca3e1c7c0806f0c8e3d4414586fd0c06199c4ba962b091e3daab15c41904b258047a786932c5625aab23c49b210d591603d963d9f2a1182b15c71f1ee2100c20284a509523ddc75d85312c53161c057850b0902006cb11c60105153a660188e98ac1b00c44598990ac03100420286a701720b12a96c269116a3fcc4bb8fdd8dfa199a74cc9211d0b22f44c8475f86ee3e542008403080a1d7c2fb86150bf217ec31e862f0c7218d414580570032006c03782c5068a3a142188e99211a436c8128f8721be3f8420d864704b200c434982cf04d222cc432896b08821c7c2a88fcfa86242f274cc40108060d1420282c51f9e404c7ab901f1f7a408420d864704a600c434982cf04d222cc432896b08821c5c74c4fcf9076089ca968fcf21aa130c23f848921353f3e20d871904b2100420282c50c8e5804432896b272e26747ee84ad0d2211fc7e75601916625d433395ef0df63e02af7c03113214e5e323841b272d54b641d8227210e130c23f848920e14e5e432896b133a1a5434984ad08fe4282742ceaf1d523a4c7528e731cfa3a14349841b0c8e094c167871912d622cc1335017aa56199a7dbc69312d53ece007948e9f63004ca474fad900a1d9a3afc75f06ed3ea64a089289f4b1874a9689909f43189c1354f9da796)))) (q (q (ReplayFast.packedGroup 6 0x17043a540c9a0b2189c746803104d622e44c088bb110221f47f4801b00ae003c11382151dae0444169810300fe05f47768f99019207042e0815d0e9614b438b90529f33027c0508fc52c024132776c01b001e143c0ae83f10b762e0a744c403080a1954145801b0032015c0078297052218947448f990a1e14747bb8ea11ff600fc13595e5117605f443e815d0106040c0f58eec9f3318947528033085e3bcc4908101117a308c1358f5102063aea752c6252cc239ca744c403080a1954145801b0032015c007829705223a2475281ed01ad3bce0198ef29d4b18947528f511ce63aec01981031de710bc9ff80829d4b1894b304e898a1e3a240f7815d02fa3a9424e8eba9d4b579424e8e669d13089c10a81ed02320342742c2952052100c20282951fca0a5c74482911eb600fc32a828b00ae18a474282691197232c45d4e85858e58f47e048cb90fa0d960848082809f1d7c1bb804f06c922be49588ae8d6321b449446ad8d2a232c15a4509834a5172027c04f0d5a0a3c7ca828d0d624114746850912f621f47f490291f9e00bc1b38f1c8a133e548228647051a40a435686690f321422358c28d1f2a100c2028ea51d0a00cc1378ef3205a1ac402f80830202034c06a8019015e0a2c81985f70c02123c81f83f10d913bce7ca8ea5051a3a141378033083258f42008403080a3e647e78fcb04ae3bcc042808900ae0404081828b1dba180c32080d306d2007c057908d068a41c43cc90130d2a50a4841c7192aa53bce0c28ef29f9f20ac41b805f1d32020cb21817d08060ffc7e796351fdf0e6c1ce8cf09f9f10141ff8317061a395c6af4f9980663fbc74c818506ce3c42358d02d1fca3b4c02f86b09d0b0da41478eaf1d0a3f3c147964d285225ec48f842f0a463e627e7c28f007a3e661b38e6c9d4b21fc4be828f1d4a00cc01e964d1cda0d841b68e8528513a96b1e828f1f2a09c4146836910fe24842178ea5211a148c779c3671e453a9643f8921085e3a94287897d10ee219420c86472c2a199c3cc8e850de23f84804805f04ae1bf42208ef30aa23e643628695014e18244b5886309c204747e74ea592fa1064820902d1f823a94323961504ae199c39c86f111623f6e34686c49f33191cb0a86670f321bc49f290a69de7437cb2a90869d4b40fc81686472c9d013e356905f21aa3f6c1478ea50066013c147828d04c63e647798f9521063a9402f8083010a04040c280d503d63cea234c6010d91013e14790d51fb60a341318f99009e3bcc12b8f9521063a9402f80330832100c202887710fe248421784690516006406b81f12186147428f90db06da3cea234c50f10ca180c3209629087e110484d846708d215444b5886309c20474a1890b29de740047528223044e085420183ff1de60444164810316e62dbc1cb8b3f06ce067a027d0011d4a088c1138215009e012c79d819f1de604440c282c902062cfa86ad601213658c424790d4ac7b100420184051ac30afc6b082bc8d5b1ab482f862506d2436ab11c87d1d311ab630d86190a130da483543658ebe0d94284861d0c363d7a284d05f0c523df21b2c75f06ee3e54356850906ca417c841803f2c460a4c752805f04d622ec43e808306ee0a4c75281092001588e1558403080a01bc14585f70c021b14749c83b10561c421b2c3770ebe1424356882b106e0d943c683bf0f7e18cc3ad9623007e09ac6e288b512ee3a4c03d82aa9d273e5420184052c9a3a4c332806f0de20a2c850c6010d810d961bb875f0a121ab41b290a1083200fc13588b3117622d4432887d123e25dcb1e89b90a1e148c28e96652cce199cb2f83771f2a0d7479156679f2a100c20286410c8e0a2c791907d077a003c02b801b1fde0574041810303da3b72b32cf9508061014b3286410c8e0a2c791907d001e015c00d95e502fa07bc0ae5665a852199c3cc902d2cbf017cb2f563d8d5a142401f826b116a25dc20184052c9a58f4037828b0bee1804b31d65b0ccd42863af90a104ce58c47e282c71fd142861bb8f950ebe411432388b512ee199c45a897706ee3e543af90450c8e19a445d887d116621941bb8f95208a191c3cc902905263a3401890a0acb71bc4362436586ee1d7c28486ad06ca143cb2d9661807e4e5ab2dc75f20d618cc3b2962386ee3e543af90450c8e588c45a89770cce1bc436356238806101413580311d1a1b24037962286cb0ddc3af850906ca25f445e826b007e00ec835836b1e390d961bb875f1f2a0d9482286470cce0ddc3af86ad20d61bc485bc80320ef18cc3b386090d810d961bb875f0a121ab47ca803f04d622ec48f842f06ca423483b836b1e4541de31985190a3e41dc83e8725216d0d961bb875f0a1200fc356826b1176247c21788b310ca100c20286470cce1bc41b2851f2cb60a4cb2f805700be0a2c7578ea10bee180440086c0acbf132421f565b8de20ddc3af965b0d590d961bb875f0d5a1424323803f04d622ec43e88b310ca42841b2965d8e023c421b2d65d05260d94757565d8de2596e2018405055601bc14596598bee180436256478802100c0968344a143017c810c08309a210fa6abd3a3031514263568f5f20423df485085091f2a3d94323840507fe5964781803d2c8e248443f965b1eee147c333965d1f0e59547ad82931ce63d4402f8083063a0c546ab565d8de2) (q (ReplayFast.packedGroup 6 0x567403f4125809e0dcc12a887710f622fc474896b11f609e4198864b073e0494197804f05da0fd420183c907960abc4b98c7904660832809c5f90c121d9a7b5c50f1e06146428f8f711eee013c1ca827311020a8a7a8c78d0a1e3d44b068f029ea310041ff836b1f0e14747bb81ed27710d967ab804f06e60d942f686210c4a3e047c3840107fe200c1f9836b03823c0c090803d28190d967ab804f06e63aec20183ff06ca3c0c7a8817d1ed636341ce836b1eae013c1b980491f0e1c643a481eb131a0574474811d06613dae7ab83651e063d442a28f871ed614b47b84f6b8e32013c1b9840307fe049c19888ef11d2250c4c684ef0e961d241ce81590a7e324c2d68f769ea33c0c02783731ea2000c00481271ee214b48098e73085e4ffc0424f519e063aecb25804f06e61c6419888ef11d2250c4c68f510932126c24284ef1eee3e047b58f710b0e14da809c403032e30a27a8c5790e961f7c2d48f7703da14fc2e943659d763d5c01e8121009e0dcc7a8836503820524b0b88891e9e22fc47482e71f2b09ec3f2c5f306610d967a8836509363e021b2cf570276013c1b983950802100c20283ff1f2a3d3c1738d4306de1d941f940a5814a0d3c1b283531f0d0d96052962d069e3dc438b90131d763d7c28b83652c8e3c0c2008403068a004c08e801f007a42343f28f810a6e15e42778945112205240e080d68fcb0294b16834f1ee21c5c8098ebb1ebe145c1b296471e0610043f2874b0fbe0ffc9ca8dbea11b3dc428b87170fca1d2c01e8831043a165c846891d085d42363ef803d111a25040a484ef038216b42e88f768fcb00f428b947886cb58b47b885170e2e18242fd87e51f020d94846874b131a24f4277857927d63dac2bd8fcf1eed423630485fb0fbe1b223f2c7e506cb0d9484647e58fca42361a88f028fcb1824b168f710a2e1c5c84689930e961f7c3f2508d8e2e42323f2c40107fe1f946dfcdbf1eed423628c894309de15e424793eb1ed5421e45f827ca0fb0614a245013814a404c312834f1ebd404e0528353069e3e1a052c0a50c52189c8095071807e09aa829c5190f6a42f2822c01901a540ce009801f01a1339602e95e2814b029401f83512c5a10041ff90331e5e3ad41a98f450a2e1c5c13588b91e2226043a587df07e6013c418821d080a07c4b0b85931e6a3c342d482e7058e3392819c0a5007e58b413588bb123e58bcb30851906a642f27e7c8070d91060e2919396814b0d447e7962d20be397476b90531e3a00ec8199013030609ac38b851b0246107c027825507ea22cc45d88b9127a223c4c084ed09de4ec40a387490e961dbc0b287c70b5a069c11788410f424e9c4cf805d1212083443180a50b09060e38b851b020200ec091840108060ffc13588b3117622e445b893d111e260447184ef2762051c3a4874b0b5a060c1cd8797073a36147f494e505aa1bfc192503f80ba061403f50339fd2013c20283ff2c2e3f1416382e716da337418e868919d140b628b90349f9f0d447e750218f321d227e7cfcf007e40844c888b512ee013c324965d0ccd40867e7803f132258b4b2988b512ee013c32486670e023fda7e7cfcf132200ec1a88f1c9f9f22d44bb8fcea0270d4c8354fcf809e192433387011fd13f2e7e28fad85ce3fa27cac401080a1a74b224f658c8e017c81086669ddb007c1a24c2380be308a752c6472ca13a8632390169d3b020c744d42d0ccd308e257843e91970c3418b8d5c8ebf0e645ce43778c8e199a132c725286103261cb8cd8809f0ddc3af804f05220a5c06482651196308c742c03f006639ca611c2912c9618a420184050caa0a2c00d8057001e0a5c13588bb10fa247c6118e7f010a020c217817d0a1e057474281ed09323fea742c1051d95308e3148c2304d539b60f580d6984722ec48f887d0806101432a828b00ae308c04282971cd9308e14b8c231cdb0dac7574c2382fa100c20286550516006c02b800f06d6020c21781030a1e3bf40f5815c91970994064836b20d509960648e850806101432a828b00ae0a5c14888cb1ebe3a347f48f1d006206140428879116a0994163963d1f89232e2018405052e0a5432a828b0036015c1488f95184618a401f8e891cda3c44465826a9d1300fc314826b1176247c217850f0a3e14647528e89030a3a747504ea58802100cb1683450e4e42f2744c03f0c5209ac45d887d0a3e3a2428c850f1cfa3a7674e888186de18b44404e89a0fa3a647504c23852e0a447ca8f651ce63c0c7c38033030a18b474c887b111a0d940a3850f0a3e14647bb8f7111031ed43928fac86cb04840918f572c5a3dc2064ce850806101432a828b0032015c007829705223e5406488810c4a0d947b28e731e0600cc0c285231d324ffc21743658c4a00fc13588bb10fa3a24611818506ca3c42744c625007e09ac45d887d010a308e73685231d4922067af8e8d1fd23c743138031030a09ac45d887d00fe040408180d31dad03267428403080a1954145801900ae003c14b82911d123d7c7468fe90c4e00c413588bb10fa0324041810102063b5c0f680d08193189c746803104d622e44c088bb10fa006c00c8057001e0324440807f0202308a440c627110207ac0be815d0a1e05f420183ff02ba14b482987170e920e6c1ce8c92910305f482c81c102ba143c29690530e2e) (ReplayFast.packedGroup 6 0x172aa8dc6352929539640385d0a9a7178c2f085e508fa11ec00f86090a1952162f085e528f302e43538482a8a720142e750d99faa4362a06c541274d4f9640285d0a7731f7c2e84c4da7723192624c5e10bca313426f8c48a78f04142578b48a773133463353ab8bc217341f885caa74f17842f2847d08f600442fc948ea1bf134c62840e98bca315c62484cd18b1039607280e910c543564cd87a0a19f178c2f08fe098d70d7c4044c61871e0e4419c82890c252fde5fb8c6118ca16e46354c618b4216b46384c4b8bc617946258c5f099a3182864c5e103de1732861c83910521c42859c5e10bca4ff47ea8ef709524362856c9b32a321faa7cecf9d0111429e2f185e10e2a1c5c775908d825e14324bcc98112f13e1e7c38ef6a0e320042e550598bc6178481a50538a1e148c28c8f011dd640e63929432a06b04bc2834fe1884e50027c3cfe10c363e1c490891b117a25dc7ca90391daa0d6c81a50398f323c041b4903584d63afa80dcee128da3b0a7f0c03f007a3afc1b38eb89f0f3f547c38ef11f5a143c29f842f007a3ae27eac5e10bca3f2e34d847a9f5b178440385ca9f2b186c2f185e52c2a3b84a3688871d853e1e24684a71dcd3e0642287ee9eef211c3e3951a9ee354a4a984f6b8e3a1f241994f5b8b6a1e74a299492878b092c1e293ee9eaf097412d82a297ff17642d8873f0bce514c3ce4bf797ee2ffc5fc4f5187660e427a7c20f29a53cfe1e382c29e6b01a413e4f2fa75609b24a1c94311dd3ca622c82aa9e471a6c7e74f198fa6163a78ac69d0d913c3634e86c49e071e143094edd8d3611fa769c6a709013aee30b8ea52a5609a24bfc17d0aed06764bf8332832706740c9822a9d6b172c0da85d49d5f172c2ea8e85836a165a733c7df278d395e323805f087d308e3238c229b8f191c3344dbf8f1256a2460c01f01ad0f262c3943687430f241d0807f118236163149070918318a401f850f2a152206426840d065e1e723cbc40107fe371a1e4c3a10a1e01fc052804f201a3b5c78e83c906e640a4090835f20d61c643cb43c980760484027888111810e8603f80a5009e0e848068ed71e3a585c01d81211f8a0f247d688c095e3007c06949958c4e1c64135833112ff23a445948c192fe22cc13585ed0bd20cc4460827a92ff22fc4748f94879301fc1e48ed7014a40340278373205225fc4ca835f20d5265602783732052585c7e2852120b207c42909059080210141ff83f3100e41941678c7702820ef4600497f809e3b5c440d6171f950f2676b8881014a40340278ed707920dcc8148121080210146a7835f06561e5c8354881ac2e3f147d6804e8f2f00ec31389948793585c7e2804f080610147d68d42874301fc052804f007e18a41d08ecf1d6a04843cb83c91da51e5e3cb852311011e5e3cb888186be3bf23cbc0a51d9e0484314803f15e11be6a9286bb90e6242a1e4c37304d622cc45f88e9066217cc13f805d00d2399c22a8edc874310041ff88f107423c5428f85232036361481243a191e236fc1d083c90a3e14742888f3b1e8a3cbc31687250f6a1d9c40184a51e7d0f264788dbf0742013c2008403080a0ffc35d85190a461be486790c3215a18b439287b50ece0d7c1f88803207243241b982cf19de33c463c8cfd19b20f24119884d05ce54da37cc5230a3204846df8629007e106402782551076089c13588b311d21be486d90bd06de0a7c757805d10c6029c853858713564ff430485050ab2130a37cc04f04e620141af82a30a461464090804f0c5a220482990350ece0dcc38a83308d773cec79a960b1e8a013c3cb864d08a63c8a1d0c04f0c921be41d08f3503e21aec78c879706be3d123cbc629007e106402782550e32145c1358f2f116625ac346869513563ca235dc04f0c9218a401f837304d622cc45f88e904fe002419887190d750e8602786490c5200fc28e8f4506be3c641b9826b116622fc1d0827a8df318a401f851f0a4609ac45988bf0d7607c4867835f009e192481c83730f2e09ea35dc04f0c5200fc13588b712fe100420183ff07e61f7c72b835f100a200c81c90c906e60b3c34986bb19de33c463c86fd0df20f24739c2332a6d395e1ff840107e61f7c867880721be0b3c34986bb0dfa40226dfd61708020ffc786851f0a463f547f08d8583e25812578c719132b2bc413548f18c525982458d61902911e46093879090eb18a401f82688f2f0b9c7fd47918e3e13ba325cf4b12e50fd6b0b8fc487971a6c36443a185ce3c421b2c79d08220cbe48a89a085db0ccc092c8f1116101fe0528f5f00fe3d6c7ab812508020ffc1ae835f1e063e1c090803d0e320cbc4c9888f0292070417683f2865f189401e840107fe1d2c3ef83f303825212176cf870e32189401e87df04f351e43a5406184aa028c030800c824b0d741af8f030a463e1a03fcebb06ca01fc20083ff024a3c0c28f8dbe824b10041ff81eb07e501fe3ef81251ee20fc403f836b1ed501fe03f850f1eae013c1b983951f0e0dbc31287190e8e0124097899502ba21d40be83a0824b145c2888f87100a3dda03fcf57009e0dcc03f817d073a395c20183ff08023614b0b8cf1055e3d3a03fcf6b00923d447c086210a1e3d5c02784191ca60dac7c387190a2e14743cb87911ee23ddc09781ed02ba065c7398e8500ba585c7a78693024a))) (q (ReplayFast.packedGroup 6 0x539632486471f46190441c822900de0a2c18294852caa116c2429652a9a7026ca1d544f8cc204ec53f8539032e0aaa859d40900ae02122a2c5e30bca3a5ca368e7a8a73191c330813b14fe3e548598545286a1e3429c90e3219200fc0189653089a116c74b50c98bd209ac45a89770df619b2859c661027629fc7ca86490c8e429c2f485f31052178c41a90910f7e1e642bb850f0a86594c01f947aa14f178c2f2903128da3e6a82cc35d12f1406e2f185e520353f2645f88769f6f18242fd86c89f2b178c2f296669f0f25e422080390bc214e475f85370a9a54947b78f63091a3dea7a1c0ad05813cce1ac89789e5b1edc7994f0f90fe24b229cc979120e14e4787878d0c3a18cc2a696531fda19a44be88bd04ce0b1c8598fc89e1f14e43c689790072241c2f08f870a6e00fc30e826b116a25dc33496552a4a1234b234539920e18744bc853900721784796803f1f0e09ac29b88bb123e10bca928f0f0a22121484c4f2d9e5a25e4483854d0c3a14e4b2990571f3e3ccc815835920221c7c0938373066223ac4769385117209fc000826a9e6706647994f2d8bca178ca368f2d12f13cce2a294349e5b15342a29435032e1182787d0b1091a425229cc53920b13b362a68979888200e44838eb91e0e3b347a189790c3a3ccc790803f1e5a246c4bb8921117a18cc7db8f0f12ba3c4a796c5e10a6e3cb4217848d0a1e32ec79c4f338a8255124bccf4912f2178401c8eb91d9a3d0c29b8f2d083a241c2208f070c3a094c7858f331e4218d47ca896d12ee3c4c80bc61d202d3ede30e8f0b0d3a598a7cacecd1e8620e4414868d0e221b12799c5e10a6e12147964ecd80723ae42f085e509123b3278bc5e10bca02bc2414ed1809a1504a474ecda7fa3cb24bcc5e30bc21c5c38c8f331fc23c5a220ca7f088243242f085e527fa3cb44bc8f4303e2173429d848f1e4125e60f88ecc8ccb1d244bc86649d9b1784a724ec983da178429f85cc94ff432422081ed0bc2173429f90c88883432401c8eb906c2241caa98efb0c2e59ac775841f044a20a441a8ed508820e4476182550c9259bc3df8f0114fe1e648538ee11d9a152476d8f9512ea25ac7db86911d9252147734ecdacde3c04b358eeb1d9a36a41b983551da13b3628b844d1db529fe21b8ed5120e1104761864904aa554c77d86172cd63bac20f8829106a1efc7808799214e14fcaf1817d032e534c33493a712ea3b9c348896a8a9725d443293d089c3065caf144418bca178ca368ee12aa63bec48388391052085c9f7870b051e3b3437e86470c2e59ac775841f0452178c10b85e11cd6044402f8fdd12ea219422084e11f6e14fc764944f2cea521418b8ee70d2229fc4b544e1acd63bac2f087171e021394270854b1c4d554e7c3951b1db53ede12b86171f6d09ee32482e706e609ea864c3672191534e77d8edb1cd63b8430b8033285d4dae0c594af0819432686480390bc2179475c8f431e724ff42498f2ca1930da401c83670bc23ae429b8f2d083a012c79c89071e1618dc41488351e9218641a7835b1e2e3c6c3df82590e321e649b583f10d8e4324364536b8f32186420e8f0b01ae5114abb80ad26d63c3cb34898ca1931bc434695530cc9391e2ce8e46a04714ac81c4039a1923f5401c4fdf8df60414b3a45318a6240e201cc4a32192241c7a180390c3659c48344039920e43247a194d3217652147ef90e30bc2179423d868d2ce241a401c9023123210bc25385172c324332811c257204559c62a193a6a1c7178c2f286490c8e59c2811c41f12d61c7c38b902306b2438ab3cc0370c3a0b4c13456778c7a50e2b3ac5e30bc259d2b1ac12706655866b3790e29feb3fd405e82290bc6085c2f08117020e59d2864d6772c6a4324b0c5677ac3214fcb1a5675979e2f6c26f8bd4ace718741345671a11651b47da566f83de17842a59452acdb1a74161566b8a664162b34c69512d5599e32486472ccb3d34a368f68a93f0904429949f082159860cc95e2acbf14ec7d6565d8bc2151c77b5635ac323cb4b1a853b1f5a125c7a1563589223c82b0cd6352c313c2e2f185e50c92191c785946d1e4d2efe2578105177d58d62509634acab178c2f286490c8e3e9ca369074aca7178c2f286490c8e59367cf946d209142462f185e51f7251b4848508d8bc617848465635ac9a42642a19634ac9b4264b2696352c9f0144a39564d892e4332b25c2d31ffd591e2f185e50c92191cb22cfaf28da4202b1ac49120b958be1698fecac531a7436156199e721254796560d8af61e42863c6332167200c78a509f8bc217949fe50638bc220042e84ef7900a172a21fc0690c9a10fa483c90720c642cc242909e920f431c77b848b0946241a863c5e10bca4ff484f8487218e582e29d95289783141ca19801b0c0650225dfc5e30bc217945df84df17814ee62f090d9a762255e3a581c12771241e86c909e80c31c6444886250832259c090874b0e9208bc0d38f6b06660cc42d6858302c6255c4ad88f5120e22acadc80612a4558162f185d70bc2179471b8e1702d257340729601929a229aaf1c53f286956a60b2823b108a5224a49559d8a5a4162a9bc071281154c602e8862aa531784838c1f10b9921b6436891c88d317dc2344cbb8bc241c210fc0bd042e087c2f0813b039207cc2bd85151975549640085e10a96) (q (ReplayFast.packedGroup 6 0xd6ca1d405b8cc20d3437b844102763b842a281451e16107c02d90910f2a18ec0298ec48c770d3437b86610882016c848863b0f2a0514785841f1dc2151409d948f1d8b513c4dc891b12ee3b14a1a836328753b1606e8bc18f1a50a23cac1451e1614643ca405b828a3c2c330834d0dee110428d814500b63c2a0a2c5e30bc22f0202dc4231e7e19841a686f7088240547708545005e397c2eb841f1d8a1e343c7943502fa1134a2789b91232248449e889110fe13b42778145034e016a762cee10a8a0374334897b123e26e43cac44d289d1bde2f185e52cc90d3677085450cc2098c30e87951e160d3484886f71d8a41641554ec58e2e00c480a851b04d6586c45c817d13021d2473cc78d28691bde770854500621874135850f0f2a3c2c1a690910e2e39e420f8ee10a8a00c430e8e5f01ba175c33088b3117622e445a893d111e247c4c089771372199c334944f0dee1e3c2a190b312f10d36330834d1f2939e62f185e51fe251b47c9434d8f2a3c2c1a685190a2a513c22690c8869b40543ca8f0b1dc21514018861d1cf20d3429c8ec504d605fc45988e9127a42321a6cee10a8a405473c834d214d21a62a0944e8f2b1e5481190908f2b178c2f08427280214e477085450062037478b87950a1e141ca19801b0c06502443447959dc21514af788b9130200c480a8995116a25dc45988e90e32187472f80dd0bc6175c2f287490e963b1483d87950f1e56e47b5946d11ea3fc44b886f70ccd3c5e330959d12f11a4634686911e2e3e9aa27c5e30bca5932864d0492cba4202846c71f066213b4aeb87772bf540560918121202a3c2c3988538a0f73e8c77085450062187413588bb123e10bc2268f9ea03705f42f94ee188aa3b841b48f691fe20374330836b12f200ec32250158bc6178408e81230a1a3c2a7e6c1eb29d13b8680a860521223cfc22a8ee09e7f178c2f087170e323c2ca0085389dc343247b482531f4601bc8488619202a181c30286030c020374330907b1dc200e44bc901b0086423478b8f0b20ea107c4b586951f9a02b4014811d025a3cfc29c4ee1a1923b847b450e387e2035283dc8b30c3209ac01f907aa1930a3c7d1508b86b6429a80ad537202a41ee22d9048a02b54dc80a901b092212a483a8fd521154056a9b85e10bca4ff424290749e7f521483a841d015a23a412c896b06661a3479f4f9586d625e2770c03b01ba21a67f886458c3a54b22abc305051514e62f185e50a71016e04480850462016c02c96010aad17ce2f185410f6e15da06ec6470c92178c33080dd10d2594c22d85450be600e4220897920363e540cc85432a8a00c42bb90e30f1a43222f9c6470c923b84848864110d2594c2268fa30842037472f86450c8617a42f988390452178c2eb85e1005e41ec7ca826b116622ec45c88e9127a223c4c0944f21663c2ca0085290a0e50cc80a811d003e006c304833305160f1ca4dc2c3060942ce091851b09da051c27787490e9605943ca87c72a1d3b8643496530c8e192406e85e90a821edc81c9637286a3c2c2a2817d024600bc7708147111a22e413583631f293b8632388692ca619242a080dd0f6e50d40be963720723b8478548698c8e192443490b30a1e148c28c909120723c2aa27c371070640540908330a16721a401e8f331f2a41ee1ad80dc9fbf00f4217891911d2048419895b92891397e2f185e51cbe51b472a4f338bd24e5a434c6470c9203742f48661088225e47ca959d1e5a00fc785949b21211aeeb03826a8a734054a368f9681bb192432390a70bd2037486786bb0a8a14e4434802f030a3c2c09194e51e66594c7708e7906ae3e52770c44d0c92191c2a2802f0bd214547ef96471f2a580c1358ee11176041443e80889e67048c28c907c9e17178c2f28fab28da41ea434c53901ba198479945398c92191c85386bb0a8a037486785e90c821984848879910d200e4220897920363e5429c8155006205f413590c9117622e4871887d1302551485995252ca6145c83d48698c92191c85390910f3220a441a86610f7e1aec2a285e3027600bc0c2943b0aee143ca72800910d2021235dc0dd219e192432390a70bd217cc22a907b289e3c2c35d94d32aa642443cc845b28f6594aaa9c0dd219e191c22a907b289e3c2ca6986bb0bd2116cb29950b0d7617a41ab826b1f2954962f485f32041534e32386490a1e146428d96532c6e4242a27c1970a711aee01e845b2ca503763248647214e513c78586bb1f46037401d802f1f2a0a3c74b40dd8c92191c853944f1e161aec7d180dd1f2a0a3ca278f0b0c8e192485386bb202a04842a294d329cb061432386490bd217cc287907d028e594c44785411326408484854d3a89e03747ca94d3105220d4330964328693f7e323903920f619242a28839045220a410b86610a321454b29964700a6580ca398ee10226438c3848fde8d7719242f486410bc617842f2946d281211547cb8e7b089a006c09081852ca6512428c850f0a0e3eaa06ed44f1e16192432390a70bd219042f185e504d622ec43e80dd28da115473d8185216503763248647214e17a413588b512ee22e447d88bb10fa223c45988e9289e534c7858225106a0e3c2f985d71cbe4054090833306620dd4a7285451cf206142878143286a06943c6866d0746022473e88510466037418e86bb081d) (ReplayFast.packedGroup 6 0x11be02d902308de11c40e2803d1ff2186c217891b12ee3a82238c66112f23e1cace849b217511be3308f9506d2126c30d85e1038a00f4091842f1232248449e8891117a05240e0846f0a6e418c1358f6f1ef658341a98f5888df09ac7c24349909656f2030ce111c5a133c5e7400d80b6106c06e8661001a00e422089791d863d34ace82530c3a3eac030847106b23e5c38f846f1f3e0d247c3826b1f6a22cc348896a88df1984006844112f200e4761959d1f56018423784719f72145c2898f9f2c163eba030c0610cc200342208f4d0c3a11c47cf8349272d11c6330800d088225e4237cf2d2c1e0a9a030c661001a25e42208f4d0c3a016c7dc835d1f361e646e28f9f08b60a9a006c1c508de00347cf861b289201840e2805b001a3e7c33083490c3610bc48d897702fa50d43c6961480c307140068f9f0cc20d2430d842f123a2604490889100c23eac2388faf0a7a3ee438b93b888e300347cf85e10bca12347d38fd527fa3ed42558ec2801b003429d8faf090e3e9c84f8ec31faa128c7da400d80c23eac23781c500b617842f285072c1e39ec01793a71f4e12bc0068e0d0c2e15ec7da8fad1f5d003602f841b01ba178c2f085e5095e2bcc7058e0d1cae13944968925001a11c44b6450780c23eac0e2805b083603742f28fb90c321c5c9d38fa7095e2bcc22d8e7b0a0e395c34688ae8a0f00bc02d805f00c23eac38b861908de071420d80dd0bc217945798e571c1a24b4492800d12da027423884831f4d01860e2813b00b608942f188350bc21794330842709ba50041c980611f3e116c29490392866141c0bf8609003e0e542418fa7095e382c6cd877702d2520c2aa40618bc611bc0e2805b0836198430d834900c240e4a198fb90e2a51eca24878d12fd0186217891d13022484448891911d2178c2f0842728023e5c12c84dd08de39542eb85270a563ebc7dc871900c111be2f185e1024604847d58fe11f2d0d2601e803f08823d320e2c50f08de40e42a2803b0c3a071402d85e30c760d2482b8e910a2a09ac82e88bb0a7221f43db897f1d310d262879039007618742f185191d3e0d2413587b7117615dc43e93c88c77143c2a2803b0c3a09ac37b878d0c751bde45a89770c3a0374334463b8bc617ce04d857688df151401d8263038a143c09d805b01ba178c2f085e50be63e7c837851b20ae109ca0085072866047400f87150c12120c828846f1d220a4c1b745f38a8a00ec30e81c50a1e04ec02d80dd0bc617842f28523288e141ca19811d003e1c543048483215637143c6857708de026c759446f8c3a094c20d805f04d622cc432886312d611bc72b4545838a19842a285f31ec6148c7c545f38be618ec291828d1f7118ee1468f9e8be7143c09d863b0be63e7a31dc50f0276148c7dc85f3851e05fa2a2c545038a143c02d903920ae3dd47d5861b007a0d8c1478349a06e04ec74f943b069115160e2850f00b6146428a851b1ec63e7c837905d051e0d8c29cc5390c2e32ec83445399d2200bc09d943b20560d26a1a81850f1a50ba0e2c05b038a18f428785fb286618e42a2952908b614e20e2c50f2bfe143c02d85e30bc207141a490f90a723ec428345398a723a7c28d965d1d6514e609d90e50a1e4e9c11482170a723afc7b78f7502262efa29cc61d0a72578474c45398c3a143c06e817d04d622d44bb8e790cd10d2628785390a8a0d2428a8f751d3e00c402f863b010a05f40c285f3206d18ee43b88651cae12bc9d390948693151406e8f7b1d461874018834910ee21fc432897d1cae132433343499d46017c1a4901b010915162a290d30a3642c22a2c5210a2a430229cc50f0bc617842f290390a0e50cc00f8609090615142908f8b1d6614e485545459ef63a8c84c8539895e57bc72b834d925622ea1a4d03b1d46071e0179656838b143ca1c417f9052178c41a943b0f7e15da02dc34d0dee016c30d944f00a61854a47805b0c32424430d886880b73b842a28661069a1bdc220805b030a422a02dc05b02fe14a47858421038a424479f850f0cc20d3437b8441202a3b842a2802f028e222444788e9127a264c27687490f32429c1a48539066205a484641c582fe150402d417f80b605fc785852b02fe3c2c2f285e3038e51b4a27841900b6143c7708545137224744c08921123219841a686f7088200bc0e285271f5d05fea27805b0a1e3b842a28661069a1bdc22090150c7605fc29c463b869a1bdc1ab84dd038e108ca27841900b6143c7708545137224744c08921112219841a686f7088200bc09d85e12122153c79f90d8838f513c20c805b0a1e3b842a289b9123a260449089190cc20d3437b8441202a00bc31d81c52102149c785817f0a72512477085450cc20d3437b8441030a0d24853417f883226e448c893d11d241f4a24817f21190716848889111d2513c20c850f202a04ec72f85e30bae17842cc854f084e1374a008f3f0a720964030c96728f651243a58331038a071c03085b92c0918eea27805b0a1e3b842a28661069a1bdc220863b030a0d8c853463ba02a512202dc661069a1bdc770805b0c7611047d1813b0a8a20a42f188350bc2430c14690a7287606142bb8c4b0f7e40e478584df189a312231dc34d0dee59dca2784191dc215144dc891b12ee03742f1863b178215da31dcee10cc20d3437b84410276))))) (q (q (q (ReplayFast.packedGroup 6 0x59ec140950f0136232c37695532c6e564c5a18bb6acf7493cb3ac2cb2451498604c828f11960104930804121660c02b39c84d2a0559c66c0830d17c959a61a7838eaccb59948c982c92541599e8ca82d72661599616b82cb22c951ee9f7943928f52e26846868304e20aaa465c8cb06320c6c1878b88ac8f37fc65783491bf548b61f280d6a2af591c8ab508da45a117c84655038472540ab31cd83061a2f9ab26c0af01a558165f283171c094236916835b2119498607a80d2a45b1a0c91652318b724f8a916d23106b6520c15285f90bee48b492ec6ef01e60d7c31f844d2c0948b608a80f105f60464b2682450c2a0d7c31f844d1e9a4974165848924594976933926124ba12bc75088fd1cad595e6ff84c71bc159560df83dc894b12949309259091a4992a96c04d01ad48c61ad952d2905455e91882c922ad54b61db952caca7034ca69c0f529a559461f580d4ac9b4424882c2cb2209591e16b82cb229954b6a96964391961bb4b1f5599909a08e4acc563f9d8258de18b8de1099e37fab0dc23921a958363b88bfeaa13086ca848300ab1337fc1858d7a9197232c5db830b171d480e43b80829b37480c6cd921caa6f035c08a521b8e021bfc90d5483904e09c4a9b960d2c361a0c04c809b05462dfc6078237290634449f78d33048e320caa98d39109654161ef83ed1a0a541469d5483846e0c44674828119f60e5caa98d39109a5624a41561b8d060aaab08d5f91125583613896112c1958663b881632885584622f908d86be4232b06d53704e2583434183bb1a720d7c1ae83ed07d60ee431f8d3b1906303c2188d2302821cfc8e2560d84e254dcb03d6011a21581608a8119097e09147a65601872a0efc1d383bd1a7233ec607884d0ee208e4206890f11ea266cadc8273054a19843d055fb821213245ba55f783d60352af0c7c712dd2326464827cab9f231449593d0ab7702ac0ee80d6ab6f2cfc18a8c00ab63336418a8b6eab574fdcacec1a50c755666adc9589abee1032ab9c3991805554e41388330eba1a043df553784e254b6341950eaa4b0424779550f8e021bfc933550987ae02d4a865505a9de503a86ac40d21aa243aa72c9150819534e0568300a97309146405485980e0c7459f548384e60a04add547b848e0352a23c22102214f8ea3493e3122d50b6a168082a87309349f754339a26502618e8b80a8032e0418a8cea99db33b418a8b82a7cb4f9418a831316e54f9666e831d16d9497e0f880d4a4ab0a047a852518ee21e82252c4a524aa124c92844a5891e129492f53c9899e346a9dcc0f106014e5e5bf937f862233a286cd0d91c0a0c2c6c050d986320c3c6af50c985f61bba85dc0f1048a0462859c0ad01a5423622d863ea1170104069507b8e3204841995063848a044282cc12101d140e64b789990f39408e17d82be9e5f00dc79750218c3641f2356c41d0d59406e1859588a02b20bcacc43418c1e0d027fac61920413cce01f8f329fe3185cb284bff90822ffa7eec6171fb9371630d8dc49fcf56dcad84fb9908656aa7dac2352b9d3ec6422957283f30c4c0fc4a25846a289237bc5a10ded3ebe01d826a9d4b185c7524f4b87fa3d2a7d5c1af2a09179e2ec85e69f4f212c9c44e0d90be4fba0bac1751c193e8e01896729ea305bc7a84f9f8a5a58424dcc4191371265e1298996922f214c48b4a7f827629fa7cdc0f3284d3e5e2f0937e9f2b0edc1f94f93841e086c08b4f87802a005ca2b4f4d809a52da79fc58709013c5e2cd94689dc3193c328883c9d8717147614ecd8ee20df2762c0ad01520c12761c4f31cf306d42c94e5f906620bc399945696870e741cc8b429cab086410881f29c1b0a1c1c84e0b848a03bc1154d9b8a3a148c90a436382420d8a65dc64904f931be2f280f30455313611c818a98970974211865f27e928962d094929447288c5128612989317642ee8e3a97832f042d08caf099a329a5e0cddd099a37ea5dfc711054a1b7c1454af38dca184a4bfc7270ecd22c605b858b090121a605682c28f6f209c4178808878b21741e247958486542404a80cd01964e040cf46f7834e18ea348c235039d18ee11a81d08af708cca5c454586320c745be447187320e5c637446f9096569210fc6190f3258fa074c71906610036330846f01d2087c834800d1f0d0d8e01d88b0801b11bc00680e91ec600ec06e86451fd9087e23780e90bc21794330821f00723b6c24493fd20a1087e237800d01d23d8c02d803b1d760b547f640e98a82087c07486392c1e003481181c500b608a410b90f902260d8c25793a7107220a43308ee7212a04145e684cd0e223fd21b1c0dd0bca395c7078bbd10ca041426c89751d7e1874333421f8cc23b32074c6611d9a408cb078e9f0a8218e4a47804d1cd659749d38ea3043e3a6a006d0230452085c2f28661088204ec0e2800d2c1e15041b1943b218603a42388e9f1d06046438096751c22133c71644718cc211040c290370452085c7f381190e020424b3a400d8cc211040e2846f2046003402d905702460a3c748802f06c640ac0c2965710f622340a3446f8cc23e541b4847108de186c0e2803d024610bc4908891117a09ac0a485e103824f9475f81c91ef514e61e9838e88e311bc81184711dd5141e4a4899888e3198401c80350c3607142178921117a00d413583691ee9) (q (ReplayFast.packedGroup 6 0x1b8cb6b86e12dde5bc418596e4ade31b84b6f56ef85fe19e4b6b96eb8dc25baab76c23b17fe1cfc4098fb0add7131c5d656e9976a5b9e1858b8cadc72d041858b46adaf19e417f86e10dc65b5c18b830d2dc3356c2678d54adaf19e417f86e309aa19f2aa9c3bf2aa553562e394d499bf341c1888cde8cfb343c1888ce68cf30bfc33e96d70e1a1aac35f86790dc2209cb6f8bc72dc621041db93ef07be08b4b7383eb2dc2031cae556e7974e131c5d256e59716131c5c656e39792131c5f156e196ce131c5b056df96ea131c5be56dd9aae1e72b6dc3d3057d5b5e17f86e10dc65b5c18696d989aa132c6b356d785fe1b84b6ac4d509963462b69c33527655b460bc83928cf319e43ae96bead9f08bc42085b91f03550c7c056cd812e5a6ab65c1690aa90c7e5ce84cf1b3d0bfe17f96c1063d5b1603d82a4ace359c469c5233ad8a34ca8acd233059245629e4d3c916fd4fe69fc9492ad93017cb108f0f9e1e020ab63c34506dd4596b639151058e4592b63c2d3059248a2b62cbdf061a35eab61cb69061a32428a9c2c922a55b061f686c6ad7f209c41983c30f7d5006a00830f06362e42ad8d5b1061e0c6c5c256bdad7a0c6c18a8ce6ad7b2e341878b7cad77058c42495a70e0222644cf9250ad73346c2638d32ad0721142d89492a8672d4418b8c4485ff5a0c17f809911961bb4a1980992c7d58de5db88cb0dda58dab5bc39d072e36f2b5ac24518dd5a0ea1982ff1a2202645bf831119d20264b4156b3a77e0632b58c39924a122560a0889527ee074ab44c8cb27c950ceb448319063650cc4658bb50dda5abe2668bacad1350ccb4456ab85020e9c151543381320bfa886c1631d99219e041887910cd408e2ca858f037250c217fd10d0dda408c17f963f28655a76b1b8bb685ff0c7c31b862b05560efc811910d063e18dc31582a505fe0a0437686c70c6e18ac152827305560e5431a85f9077a0fc4230946d2c0e595c4178115023202f49f8820f0ab2165cac3884d2b3231b45fd95bd18cd581e6cf84c71b6d408e18f86370c560aac1df831f221a1bb431b862b054a50ccb03831906360a045cb82fb0c6a17dcb3d884904e6408cb4e8b46ac0f0c7c31b862b05560efc18f862b221a1bb431b82a505020bfca1983192c0d59fe0a08508ac0f09cca3e96072cfe3804b53c4cd1bc559feb3f8c3d099a310ab3fc8492d39581e6c584cd1b2550ce18f9607063e18dc31582ab077e443418f86370c560a9414096ab2cfe18d42fb94332d4e0c7442482fb04e61bb4811969d167d5a9e88686ed2d4d5aae18f96ab2c0d5ab6a368460ac0f18dc3159606ad57443418f86370c560a9437686352d5611842b5946cad57443418f86370c560a9417f8119045a0a0415583950dda5a9c428840d121e266cb5596ad09a634d2b56c7710e021e82b55ccf92d53133467956a79a1e133468356a5845a52e46978d370b5a5a8e4d995192af14dfe46593e516fe49769bf8d10a21b17e42fb86ef063e18d431b862b05560a9423084472d312d0e6038c010626303a29cc539061e0c6460c4539988a0c2c610431f96860c7c16a82630a72026434182a504e60b1c92e910d00620bec95582ab06be18fc3228647089a4a8a92ecb4304c614e404c8683055617e42fb925cad43017cb4fd42d06ed58069c9817a9f3b1dc41cd87a0863f14e404c831f1686098c34182ab2c0214e404c831f1686098c341969105550c7e29c80990d0618545a18101063e3e7489b431f9686098c29c80990d060aac1df831e8fdf16ec3f7431f968614e418f88510626098c04c8683054a09cc2698d3519ce0a0467c969d8e024e22b4dc0f328f93e760188f9c863f14e404c8683063e44de37f8701226d0c7e5a182630a72026434182ab054a040430a85f7006209a445d88b710fa238c041831f00ae0b94b4cc3a705154db69b691932316123c8c656979a1e5a561898ce6ad1700c47d1805f279957ee43e80828a732d0c13188272bf61a0cb4a93752d2e5a2c151853905f608449f788caad170b54169968b04c61a0c7f393752d2e1854149915f0c92199c4ba88bf2d320b941db88caad330b4c16a8f3508aa4682b4bc5f90bee0a9415582fb11960b041d68ae0ad2b2d0cafd968b16fe13546995693831a4e8c3ce5691876e3442b47c10903195a360bc8390ad175a3416a82d30d065a2ab46c6830dfe5a2c08384d316f95a2e38091b0a10f421c4595689a7ca1bb426496879a0e0c745ba55fbaca257eab21c3b70555443688982fb221957eeb4396432bf55a1eafd88cb0dda5a1618c9681863613245d655fbabf65a046888b7f062233a4b41c6ed1a36132c5bf5681a7ca026c020868301a6534c149932d27ca0a04b3f94850736554ca1955fb968657ec13186832c0f581c15555fb8d064f9437686ff0e0257ec89b4f358c9a3cd2b3fccf1063a2dbaaaec2331365520e48a8916a8f7069caae9578833b1c640ce526192a63eaa0fac3d306dd074e0e981f503a942360fe81cea04711842b68b89a8da01d41804b43904e520c8468b8916864fbc108827128f6455c93085398bf217dc419806f05f6408c29c828aa8f7209ca3d4b4397120264a418b43211a09c48ab88cb05f6498634182a296872e2404c9483211a2e249308683168559f618c831b175d59ee18c831b17712d0e46582a305f6) (ReplayFast.packedGroup 6 0x88408c575b904e5be45b8570b8b6a524aaabc6c929bd54165318a6128ad337eb8e8d1296e315145b8867d0afe337c5bf86e12e15337e2a28b710cfa15fc92e86e1099e337a679c8f514ce29ac678945702c65a947668d0b19df0c9ca864b759a125d6c6784b718afe2dc469c8b811a6a1b842678d1c96e315fc2a28679104e1b344198b711a662df46738a7914fa3034370823707fa515c68c85df076e4fbc108824719020f7c1f68d031a6e069442087c92e5233e40b187710c952dc62bf8b71181e2cfc37084cf18112dc61db882727de091c116884b0bb215fc2a2883319de2dfc5b68b570dc20ff41ef83ed16ea2dc45c180eb034a1f242dc9493275a257c0b1955716dd33be1db882727de091c108822d109615fc33c95050dc233bc1cd975f099e33cabafc84b2a0a1b7c37086dd10660e3c19c84cf14d933be2bf884b104e4fbc11682472a0a1b8467784cf18f933be2bf884b104e4fbc11682472a0a1b8467783ed099e347a677c57f1096209c9f7822d048e541410886790b72524c4b1895f112e23fcbaf83df19de058c08495a699df53bc677575f90665d141c783272bb20f7c532833928ad5d76b949456aa0b5414641575b82c65222bacc249107620bc41c882724c60a2c039816d29da08ac0cf80bd034204ec0e657578ede57e2baac60b0ddd5a5e1dd94388aff15142bf9696aea720bc41385c90ea22022ba8c23b17fd5d3e0a096dc8f8708ec2ec877102c60fec42485b92926258c4af889711ea57e44b7818b1d9a56e43e1813d005e0ccc02e974d81065d2e43e88ee8aff209cb7c857eae931a5c361569789a65a5aba3c09905515d1612e826107194236846818aae870fc43b35689abf21f244d387eaab6f255441055b186ce0aaaa00c099055531de1898c7699db33841898d0899b71a5c3624691874a50e22bfc6910ade1a442a288270de25a24a7d95b70d9a500442496bd19da176411d8cdb2e861dbc0b297452b620fec1cd96a512e21c0426c8963271249445b69493133e0ba42cc820d034215fc9f48b7aae8b151441386f12d1233b441983ad27de0844b94574399c60c545bc4ced8a8a19e4b5e84cd09b233b45ba4af38dd22bca66dc5670d231514378968919b6570c12397492d7a5d0c2d9882729f656dc0a0884f28a225849fb8691034a08b40ea8963112e5d14ba395a303120f7c0818b70ae9331dc18a8b56ae8f1514378968919b6570c10883c310660e3c413868b06a61efaba2c56b19b533b637486e52e45336e2a288270de25a24a7d95b70aee1514a0097430de25a24b5e823b19b656c41cd877117fe5d1266dc54528025d0c3789689106605e41d6838f07da0cd4676873f1f621f2466d831516e15d161f68cecae87338418a8b768a8b151437186ed2d715d06420873f0f395cd600b802301ad5cbe27c8e78addf06fc1f95687874e5a1ab52c99b0f461cd4ad2568785025cd2a86c82f106613d43aa87328a8b1b9c37586792a1a5cacb438544a9730ef41544545aa1a5cbc6878545013203c4a5c947d181952e633c972f2a1a343c4288545297234d4695817d1a1e0e7411c809901e21bb437586e72e5629f453c86e3105e20cc2bb8119022a083c10893b919f24fc4b7787252bd6165c08d96a4a7730a041c993b9067e21a2b77c7a32ddd5cfe1ce82392d625396a7289a0ae7b01240ae573b84e65662a5cd50d0ace348469a88330cf21bac373972b2e5e343c2a2973719f2058c1ce8239013203c44288119297205049b5573781320a040bc93b907260cfc4348114ad0f1a2cb9c550daa1a5cbcb4380f10dda133404c947d18115cd619c838caa1b5cbcb9a950d2e6e568c42786ed2d0e03c426680991a0e33cc08c8397048a31f4a44856f1a2d5ce64138833077e1d3c3df56878dda1334b4357378ad65cd2a86c67910660a041da950cae6b213cb9786ed2e6a58cc38084cd1a0e3474679925129062682b19cfef2c655cd6140867910660e9ca86d54f071a097c17e8339066a5084011950cae67098421387310c255cbe376972eae630da415554438f920694a21555f875a557c4d1c28113455cbeb988d1909a25cbab98c4cd09b253dc5ba572fa9ee2df2b96ca85150e184a536ca6d14de184ab95ca7914fa184ab94c339071d1e8e3bb8169105e20cc4a688f50f455c9e19c94eaae4b15bc69c548984760504a449450aad3097c12e93b8901b13fc2e647a38aaa55a426e83270e651e7e3d1880d0f3d5c8e4ec89d70c255c863b787a0ae3f19e4362571d97020c44675467d8cfa2df2b8dc00f05155c66b74830d1ab55c5e3e497158e7e1faab89cf43058202c4a7657118d5a0bdab87c09702295c3641394faae171354b6f4d278b6a16bc693570981620b02b83c59704321592b82c961018e56aa452c8a5039d5bee0b29502977f0aac1d38115177e5bec00780192e07091406b56adad5a0a92b80c099054a1184b7fc56728d95bf61ce89b2aa87550caf856fb823203bc5df56f9876e50e2b7ac7c912e119ee29385968cf319e417f86e30bee19ecb7a86370c6a026423082ab054a01e4b4c56f78f8a09dc17656f58cf61c327c0c5b504763e02b79c1a52c315bc616391128fdf210439f87eea6eb260cabc5157a6ea455ab70c6e12dc15bbe487840cadaf115415546798cf20bfc37196d72dde5ba45be56ef85fe))) (q (ReplayFast.packedGroup 6 0x287c1cd8ab48a8b151404c86792ad25084011801701e20464b8181148aff198415245458dc605e433c88270a8a2984a108a6314fa15fc542831b15860e6c5164a8593c20e6c4e8457f802e008c0bc86e30afe209c9f78247019e1b9c33c83df07da0b0cba4966494fb0edc2bf4a63966a0c6c5054a6184be097418082132ba22984501831715cd298618c831b13d5151637188332abe1514a10857f8afe2ba418b8a068aff0c6418d89ec8a8b097c12e82612af905e633c81790a8a0efc3438833104e1efc36e870d0eb61b222a2c1790aea15142b781788a8b15fc6078d230a8a15fc5308d11013234cc4298a6319f6058c1cb9489098e320c68d8a6b848a5372531c179076a05e441380990d1620ccb9887be94c305e441396968a8b15fc6918c0f02f215145bf823724ba570c1238d33190605042d9856b1a5a05940838109296114260b783b329d6067c1aa82aa82f305e42b885088f2b054c06b467d90021b22284d08d2a96142469a8d250a8a337c33c86dd0dbe5cb45438a8502f219f49df8c848cfb344c4298241012a09245438a85106616cca28896127ee5c8c1de8d288a1305e4846954b2b6e151433c850914f229f433e8d0f049202541de879526d632023cac8330dba1b7cb95972319f20e643b883bd109a1b8468c85df19ce0ff441786cd046640e469b875307ce340c0d2840d121e244c485899b2d4a3d2c4b796b11a56057c3e68661033e34bc15583552e1914260bc908d2a9656dc2a2867914d6342c1ca83990a1205446868a6314c21e54b7b45098482212c2a288330a12183c308972318f25bdc2d99451049202544b093f71a535d64150826f28fa0884aed8cf38296067a284c679106633cca828249012a05bcbb694eb033e515c19a813b147214245324d0b82f24234aa58d0b2b6d34360a88243106605bc1d49723033e02546794d0b8cf215143e28a6a9a0f097412d82a094d71b845338a6b1a0e34a41ca8d0b18f605443ca84cf16e5342e4198a670dbe1b7453586132e4633c466e86e11a0e03ac1fe884b0b66342c68a83e71a0206949d681692ead342e3b8884b0d9a176466e83fd28a2257c4b788d712c625342d9882f0e7e5a243e38d011a1a0cf40df83dd055a0b0405c82f70b2e0de426e84ff0aaa342a694c83314ce1b7c36e8a6b0c265c8c2ec86cd2eb60f9469483f11a2934a639f8d28aeb720cc53386df0dba29ac309972319e2212c63d945112c65a94babc56d1a155c8e1d49726ae1b13fc39956f799b20c445b755b79a421b84bab554bae1a05e2846c1790afe15144138a81150634e46998d2329f649745bf908d19064efe1de936b82a21e52846c0950492209ca7d8d110482212c41994510b66258c4b0899b27ee0ef48468cfb2eb2552cb58508d82de53ac0cf8335027651846825039846626cc19797409a53210466e8d0119e20ff43e48771207134762ef8fab0f9a56da5b8c22f16e210320e7c141045e10344878913112e228c0c581fd0b7a073a679c6df0dba151433c972319e60c4452e4cf38dbe1b742a286792e46515c52fc31114bd31fe6848ce106222dda63ec239109a058c9b54c09828208e42df89b316e3243c4898897114642320d1c77102c60ff4420822f11e621cc4b795b91d9a068cb7b4a7b82c61dc4b6e41798afe05e460786e11812131c60641798afe05e469c86e105d334742638d3482f35d6c2bf85450cf205e41748d331a1e339c53d83f1190129ee3708d1901d608e41ce884d07ee29ec5b88cf902c60f9c2068d03122606947a54b7194f229f4a2b87530dc2346419c950d1cbe34ac26e84f907ce57346978d03129616ac4aa8faa94f729e453e94570ea61b8468c85df1a42050453d8cf902c6062c4498873034a0f9c6814a7b94f229f4a2b8833074e0ce4b948e5f2766057c26e8d2b03164efcae642e982f20fc41744a73884e108c6df8a728f8b16bc9f142e982f25d6c5b8857f0cf21f14b198a7b05d21b841768b75898e31f2174c3f7047617642bf854519d2320c67d816307ce245cacc8d0512160ba40d2887294f7212c11d8d1118f62dd4679896314db16dca4947c58afe19e4417883314f61f14bb0876514da0ce4399950d09ba13e41ce8917121e244c04c894d11460454ae680bd18fe1bdc6944a6d8dbe1b8436e84c714d95d86370839d27c616bcbabc4c71a2d1f161ce857f0f8929ee68886e114ef131c68347c599060bb62db93e282f35d6c2bf85450cf21b3441997571a66343c53c8a7d1a6e1b84426839d0472515c68c85df05da0f94681840d121657e43b8876f19f234ac1d381792e510bb62ef87151a1e08e41ce884d07ee34dc6738a7714f61b34640840d121e244c48588f51336235cbb08cf902c61dc4acc8ecd1e9657e44b7827703461f14176873d0f395d86075882f0d9a20cc1d383392e520e340af821904e63d2c17b81a5055a0f746815757aeb615fc33c823b2ec25d9c1ce8fef1a223454bb483e52ead5d9ebad857f0cf25d9cbb5576d874e5d12babc84b0bb21b345338a6b0b6a3404a2b94930672257ca869756aed7344469d85b527c55da6425823b105e20cc5338a6b18f6515c2dc83390eaa524ca86873312c6342c26e894d2b995d86bad857f0cf25d84bb3c6dd2aad5d969188c78aeaf5d5c6855763a76615dabb0cd111a76348c1ce96ecaebf) (q (ReplayFast.packedGroup 6 0xc341858bb883470fb45c2882703461c74b7c86e102f20c341fe8679104e1b344198be313fe27f45e1884128ae177c1f583b707be2d9c9f78ba70422574c3e4972912022e6c3b888208e3b068c2bf831f104e5be491941a382f22e14186857f063e19e441381a30e3a0f7cb7c882707d6212c11d85d907fa1b3441989d316d627545ae9457076e1f249f782112e522d6c3b8839b2c1a25c45b196a50ace2d9238ec3eb2df25b0a0d1cb850afe0c7c41396f9109608ec0bc830d0cf2209c69f83df03460e541cd93ef04221c745d08b950b724f4cae9471d90665ca41c7974528ae0c9c50789e92bb216e49e941a38cf20f7c370884b02f20c341fe88270d9a1f0c68581a317a228345078bc917562e841db945701d606940b193ef1a524eb41078c5117b9068e425823b0bb20ff42dc949312c6257c47a899b11fe574c4f189e7172a2e943b8910d01d625bc3ce871d0e7a068a69fc179061a2f9c2dc949312be0f7c47f95d3175134a62d081a7275934362dc884b06920b5cabc4cef884e57745934b8587da2e12673d7052925321e64391b699ab11fc2c74c878596470a5c2c8272df215fc18f81790cf2209c4198cd5072a0e6c9f78211048e2e1464396c3147a28ecbae4b85904e4fbc108820f045a05e433c8ce719de35145c28d4b109602fc1ef8d1b034a34fa677c6dd107620bc41c882710665d141c7839124c65cccb949457084a27742cb80bf15420d245524cd58afe0c7c66a8cef1a1a0fac6474d0d8dc20fac5ac84cf191533be1f58c9099ab33540bc86cd045e33bc37083df1a1a2e346bf8d671a8a354442087c90bbe03841fd96f29a1b08bc2ec884b1a1a2e4c5c28b870b721f241fd87712932524a686c84b045e02fc68681a51a36133c6b64d1b8b724fe47da4d0d899e3532677c22f1af6360c5c78d47109616e40b1949312c6225cb474cd5904e33bc66a8d0b87d6342a677c1c119de342e0bc8679104e20cc1ef83a514c64fbcba28211071e5ca41a78f8728ae008c067916499df08bc0bc8ce79af6360c5c7884b0b7202fca4983df12c256ac6a94cd59922091c1d693ee8f87212c3e14c7d87e2322263cc2cb22d9298e35082be8aff0c7c0bc830f063215fc2698d5a8aff209cb7c84d32d790c7e371831f0afe298c636457f99aa31e4531857f063e1b8c0bc86791c9237fc1ce884d047255a43718b2b284231f4af5840d1226228c66d97530f6e333c2cc85c3018e07440d38e3e98fb55a43718b2b284220cc7168c7d2d0e36da63ec39d18fa05041f88cce99ab298c2bf831f0dc605e4653cdff062e2f7a63cca630afe0c7c37186e702f219e44198e4916562ca47258dff1082508418b839d04722f7c206890f133631e447a88410dc620ccb438db70ee2058c1be96a5064e543471c4c79908238b439f97412b4a1dc471c97371b6d2a163718cda94f7355c3d04a6382f20c7c2bf83190dda29862648dde8aff53dc2bf831f0dc631b42bf831f02f20c6c5a7457f8dc60c7c2bf8e4929ee05e418d857f063e2f822bfc3eb29ee0fb42bf831f14c11bde42086f694c31b8c37686cd199e38647258bdf2abe08bc2ef884101c236dc1fd877102c60f7ca218dd48def08bc0a0873f14f515fea7b817906360c7c37b89fd0afd1bdeaaf884902f20c6c18f86ed104e1b341db93ef17862e6c107824707da0f7c2ef877116ce2f8c5d395f90d6a1f244d387e90fda1cfc2cc85ad179a4fa45ec457f82f20c6c18f867913fe50822a2c39b073a365218fc6e30dce20cc2a2831f01e22a142bf8c7310962984622809914c6046408a8c2f041e091405e839917f656f49f18c670b3216cc9f48c588aff2a1418f80f10a8a1b8c37386ed105e20cc530857f1c0a214c04c96871b7a5adc0b18119022a083c12280bd19aa522448b8e331226228c37b8e4509f24fc42cb457f863e02645308a850a8a1b8c41996870afe0e6cb5b8d948aff20cc2a2968710962984542831f01e21b8c3768119022a0914b2b96072e76534c06b973f04de15fa628c59927d12f06ada95b297331ae47034a8582f20c645308a850dda5a9a5b0c2d5058e4742542c17906321bb45428a61099a30f25a4c347069e0aaa542ca85109e05e418c831f01e2151437186ed0476298438084cd1b1602641cd92510232267c107824512ca329ca4994510b322f049f48dda8f8752240fe87c2956b1714b974a87867a1cca542c31f0a8a1b9c419809914c529f63a9873294c703c408c811504224ee2530d4f7063d1f0e0a0945c863f1b8c3768179104e298c3e1831f2c0a387c5f28c7327de557c07082471b7a33541fd816307be0fb46ec8e4f034a21142dc93ac863f1f0c37186ed063e2d442678c50863f1f0c37186ed02f258fc530884b0f86298c2a285d90dc6209c36693ef048e0c7c5ce8b6907f61dc41cd816329122f3c1ef83ed14fa2ea4b7a8be6863f1b8c37683df07da0c7c1cd81630ee2212c2ec86e30dda1b3426781091b963884b0895a68f871b8c376959302f20c6c37687c3099a2d223e1c17906360c6437696af14c205e418d86ed0f860e6c54247c394c6209c9f7824714c205e418d86ed0d9a0fb454296bb099a2d843e18bc8950b13345cc4a6394c61b8c3768179076e58fa53ec77111ea5a941be8cef17a9298e0bc831b06321bb41db96ae94c320ccb438544943f) (ReplayFast.packedGroup 6 0x46de8db91d1063a470a8dbd1b717bd47466ff83111af5470e18a8d5aa36f2e341898bb4a213005401080d09f4f1c047d350d58e3258d2846c82f10665c1a81ccbf107322fba50dca1f0732286a576c8411c052b1e5768397158d3e1e2dc95429ea318cc3604e4d8dfe4d7a723ce471c991bbe303860d0ddd393e426840c9b97108c6e54e4daaee3932723d5771c8d391629585929c430e3c2bf82a09c3f04bc0ae4de18c6a11826ecc6b326c1195e23086570895374e25f85970b2a110c29385769acb35942cb4dcb884a31446dec0f3097d35fe425884d1bfd35b62698d6b899232d26b3c84d21a935962ca84fb0ba9358e02f939a985f30bc1cc8c4498775adc61d4d5d909a586a6abc5b70b3a33226a8c2411aa135566ff95991b6d354611a823b17e135360ba95be9a9737a42d38df89a8f37fc11d8c449a8b0844a234cd58bee335269fc3a70afd3436a1182a8868305d41a047a3a7ba1e8c4814d0b84225d7a679cc43045e32b2530d65709a6298266ac5f90ddd322e4238e4c98fb069c0d28dd28f6f1d843db4c518c0a5d522bfc83b105e20e4413857e98371a7c23f4ba5907620e454bc0ab015208aa543d6f12211278e35082c092e311842b6844a867f02d411541d582f2075441381a329f60cfc465883324aa25c418b831917ca2e7465383990482245c489857112ca2f3c2d785e692e3068c0bc81d5104e53ec19f88cb0dda5a040d181d502f2209ca7d833f2c6d23662678de08aff498c145433f83460254a3f8179067e0c640d181d5104e53ecac4817906320c2c0ea81a3012a5a6c5c8433f867e068c04a882729f615fca3f8d5a8aff068c19f809528fe15fa44ed38119e600a2327c369101115fe0d1809503aa209ca7d8d5d2d3613346aa433f8346025412481d5104e53ec0bc8833061e2b9c574833f076605bc1c7819f025a046408a80492bb50cfe0d182e50c9e209ca7d81d502f20c3c7029589109617645748ae707fa365419f87711c0e4efc65789e7046a16e46e1857f0bcd193e35097128aff209ca7d8ae715d24efc65783bd012a20bc366895f12c225bc9fb87c72eb237ec15081bf0a130d3c1ee433f82f20c3c0ea8827034653ec6ca8827034653ec0ea8179061e38141729589109615b404a830f104e53ec1248df302d215c46f583f107ce32bc6e185b311390c7e3278659055107563718827034653ec0bc8679107620bc41c883313c607542848f5107660cfc18f972727690cfe36e86df106653acb99832704e61b8441d882f10721b34186830b175a27b407593b5067e2e8c15782f711b224049ee83cd176606947cb8b5e8a130ef436f86e30cf2026c34482ab055209bc145807908c215c4a4741d583aa068a18fca97062e27720eac833049202540ea86890a11075636f86e3012a51f4077828b0d1252e20d1c179063e068c5d2882712e25be429c41a383aa0fc44b881d5174a05e40d1830b0afe209cb7c8e051c0e21041f28dc31bfe08ec2da86b9170a5284af841d5974a05e40d1830b0afe209c4b896f91c0a19e46578dff03aa37ac5438e070eca0f9c6e182af19b61edc06385c32b0637ea543c179061620cc6ff81d51bd6212c1178ae915ce19e441785b913ce524c6e1896312c225344c18d0d1bf6306c35c96cf0e6a595c5438af29837137427995cd1be507560ea8e0707ce59fc6e141d5909651444b093f70b660504117873f2d9e0b5c0ea4c198d3e4fc25dfd59f05152eae36e86c8974b278c1f889e312e20c7c33c8ba5104e026434481152e6a2efc13780d70032096c3b286df0dc2159c22584610a522eaa604cae51793131c56f4ba593c625c433c8ba504b6026434481150e1a551423097350aee1564a2b875317570d3c72f4ba592e20c7c41380990d122efa5cac04901ae2e2e00f815c96c7473c8e9879923951f161079540867b0cf4b2a46f787361bda0d1c57f063e05e433c81a31b022d8c6488cdb17160fbcac48aa9154e1f146b8975315e62e462638d688f8b0fbc6ae839d0f892e2e18f81a30afe2d8c6488d8102f2360c1f58d5d04725bf448989652b122e16420970a96c715fc18f81a31b0205e45b18d8307da3574176958896d721345b2c39d039d2d8e2bf831f034636045c28d7b1aba0e7491841a383460c7c5b141a383460c7c5b28b6396c635f25b2c9e3063e2d945b583f1191d2dae5b58b650cf22e2c1ce86e1105e4f8c263859d1532322c54d8d65156a515a5c5cb6b0dc20e749f184c70b5e358a5b5cc7d16cb05e433c822f16ca21341ce840d1226228c1768b6b15462a94a2b86dd0dc220bc0638b8b0af60f9c6a84b8b8b3216ac6bb84f928de33525b5c39d109a073c6b742ed873a0bb25b2cd5b0dc2131c6aa4b638dc2131c6b54b45873a30224b8c31f02f225c45ae83ed16c625c40bc830d063e2d745aa83eb167a2d3c4b8817916c60c345a9831f168a2d724f3c5b92ba6279c48282d7114656725a2c5b910821ae44f383df16892d8e18f8971183e2d040bc831b18421b842678c1a96bb5b8c18683171831279eae9937b2be125c618f857f12e2279c0d189e32ce1279e0bc88cb13c71b7433c955692e30c7c0bc83ed119625c44f183172dc1278e4b88179063e0fb446586e11716131cb74497182f20c7c1f6830d06162ed40bc830b061a5bac465471d8e3a2e4418b8d5e8e3b)))) (q (q (ReplayFast.packedGroup 6 0x3186019942498a314b470f4c37a82a189c31492d8985b30b42918519265130b6991851b2639309e0348255014e525a5b2cb6521fe440428b910296cb2d94291851922692d96899851b22612b1e37d912293c74b2424d92bc92134bbc28d852325a1230600988c0914b1c5c3a548a1a246441c167910e90a302ac06b47a38dca4fac6de47958732309a398c2cd25551bbe17d89e28dcf00c49e6826a843f00bc10f4657807a148ca12457b80be017493b42ff8e62470a0fcc62304d5059e310940281b303640b394de81b3036404a947f01b25b3404a83bd0492314437793bf022a342c3ca40d9813203620d1c4c71b3d036665c83f1104e5be418f81a301b255a437686e702ce20bc41981151a1602f4b9a959f27e207e4330868308a650845d2875310120f9c2cc82ff0ace149c2e18733064e29845639441121e244c3d1899b114631f442896b1193e326a17fc577101a0bfa0fcc6ed03f215ec2b3853b0cad15ee2cc81a30dda0f9c5308ac72882244c45193b516ca13246b6857b1b910b7601896c883f307e416e82aa9017490494882cf25ed036604c80d88c9f122424d92ce8b0b4a2c1679238867348ec167928c81b332e406c431f914a30da06cc3f101b10b7641788270c9d074eb198c0681b3342c3e281151b96074c0ea88272df2059c41788331b46567c19c80d910120d4c1b48e2081b30f9c2cc80d90b86161448440d98b320c7c06c8cd507ce02f441785770b9a43e42cb855908c2198441988a1114a0b74a20880b16ca3b8c193838f09923672405c6cd2882202a19ccd0b0f8a04540b3882f104e03cc19c8c8f10110ce661687650a4e170c19c4c2d8dca20bc41985770b9a110c6be8dd283f320bc4138c6a83a70d7c1d3811502ce0f9c63080bd03aa209cb7c882f10120d6c2cc8ccb0cc2298445294410b0a0b740fc85c31dc6074c6d28141185931866e581151b463184647c7630ea62bca630c1151b461b940798167105e209c419880906b60d1c665868308a62bcc25f89ab0e65074e0e993f7121a531ca5f8e491baa21344c5c1a51ce5202e0fc8233101606946ea898b1a0507e66478ccf194607e4640489b84b609bc014480b9ce60744405885111364f3c6ea4bfd8736362a5b8d6332ae630424c3cdb317f922864c38c371b8232b46ad8d0f188637fc6f481a5018e1adc157953b11420b7a484c3e707e230dc48489879b12134c4c349099bf237046568d5b1a1e069c3e680c7055e556a2c2cac7121623fc48989091146229416e944118c22dc464f81c3018e34bc681848b0f9a161264fc57b03a2069c6e74c379aa233ca4c3cdff1a8e35fc64f42dd8d9a30dc485890d1222510446b88cf130e34d472486b705b9363e426939b08212d9642694411c5a31b45b28cce86731b949f584bf089a114c6c78af314fa0d1c1a783390afe0a9a0fcc6b703f1262e35b898a9b670e7481c4da3802a008406b4d8f84e218fa6c4ce0109a63812563c8a5186e2134207447188e236e41ce8c2c9437286c5634d4b995a37a46218d4b289a0504673d20f0a2e48023d1cdd71c7236dc6ea87a31c7d29f6417883314f9059e67380f129b20fc40b34c9d84e21b12633c8510821059e0b394e0943f45fc3cc91829437286c1ce8a1e85ff368c2bb416799ce1a5c37693f1017a1b8c36282ff0c2a09c4aa986350c56059a5fcd5b91b1d059e04c82a505f609cc15583952d5603c437686eb0dc6209cb7c882f0f8a0464b808461045a2e242ac859707ce2984204891302ce561c63e94451c5e1334709416794c2102448988a312ca243c4cd88f5109a2fe46338d6d02ce30b42638c2682cf1dc43ce837f03fa059c0e881cb0a425124b0e923898cf2fec636834918cd2fe6530884d2b3232746b68d8903a2072c5fc81411b4936260d381a51b1132766aa8db306923272673c3f119ce1afc3828697106602646658d0b022a09bcb9a80d7174a00642bf91df86b60aa2766d3ed23bd375e6db839718d932e63458cb89b4742342e64ce787e2339a6bec9ab0ac9339e34b86c504e218ac04c8ccb854a0aac08a83a72b3e15fa65cc82710660efc1794ca584ba096c1534c9f9a2232bc64f8ce71b85327e2db8cae94330e741cc8a1885e71d6c3df42dd9afa34d47248cd11bae214438182af03f20bcc16e80c50c923e924c5c8510e06262ca624c99805e062a1b2c84d0f1a1dc4238836498c3328c6638c812b1e323a5fccbf9144a51446d14bf9992a166c64c4ba5874e5d146304b71909a2fe41ce8b708f2b067c5d28794986f2294a5f94c51c912fe64b288a3292630dca308bf88a1b165428645538ede154a5f7c8f5193e2fbc5fa81691d99327e47a894d221a579c64b48a59aa208e41198bf88fdb22943f64bfd993e0e5c5fe4c7d9212228c63e8cb9194a3eac6654c7d98fa07426dcc4711b7135960dc8d64a773134cac353b599a215ec6eb4ac7958e28c29d6c53b2ced4d4e04d82a893771cfc2d895708957507c9a989bb0956129c99c539b865e1e7a9b5c06904fd4d8e2df94c8a6bf2104a07525d93fe2a941888ae495db21345764d1d8b4634721c2c2ab070a0a9292ac4cb1c3148ce38086ff26c52d7e11c822f16bd140e27e85030aed474622f82a0a38704dc28551c182a24702771c7710732359a5a9cb531dc60e741cd8b9696a72ee45a98397173d) (q (ReplayFast.packedGroup 6 0x201c0f8925f0d8e040437884db126624f47998feb26fa208c42f85d50ba20fcc0df867aa17f04247f541838306136a799c5f9015e14dc4d58f3327e13ac60f884e901a2146c7584fd78202497a799d0550b1605b21a6c057069a418431590671e0b127c82d4eb180923c7a1a6c05720b6127c83386371ec20d347f54e53809251ba1a6c6150bbe1764380834d1d42411c22a8e8f12bb042426d893b117a57ba1a6c7010bbe17644ba897b10ca24e436b84db208e042422a8e8e83071c047f5410f869a1b5a02bc4eb1d62015c08741298936432a087c10f09361264865410f8bf617e430a8637093a12642428f79212e3bbc01f93f11e8e42bc0388f9f1e6e148c79986451ff901c601f907f2b221b5cac5892d1fae22f44ae8ffc80af12740c18eb109d617fc2fe85f90c2a175c85f90d10a2e3d1c274802b006600f449f89250dae126c24280710c6e3d048448e651d56428c0f68057021d01c62ff85fd0bf2175c7298e751e0a3d9c7b6807103da043e05793f1005204a408750d1830642fc2fc90d10c6e3dcc4d584851ed943462cc85f90936121477f50bf9d7a18dc24d8ef883073ac433084eb04c618fc24e84850c2a00fc7a385f9100e1b1c86890dd01aa07b485f803f0305437630a803f1e8e17ec2fc8ee91dca3cfc2c3801f0a4e142a868c6f1007e177c2ec810109b624ec45e861504d542fe79589ab1e6142a6291852720d9423e2c3848521393ac675884eaa0db176c2ec8e249f1314cca1b43c98a660f2202bc5df0bba015c038843d21113d1e28b8f889d633ac428e8517093612742428f469d63185424e8499093612147588f471f1310bca5284e89e8f17e477f862b1dea431484e89ab21693bfe8658ef9214626ac85c44e98bb6177438b84e89d6300fc758862b0c623e0a758c03f1efe18dc24d90d6821f01049f584b7015e162c087822a82db1c5c72e85ff0bfa176c2ee84f109d20474091850f1e3e01240f6802901a205740b6819518dd29ae37f8fea89d751747a385db0bba3ac4836803d093a126424d84851dfe434487090a90d364fc405789ab217e048c28c84eb12822474217861b0c5243747c4804b053a034c53580d69d63116422d8eb121ba51747a394b9217e1134a3f908f125a24a4a21805f10fe2504a4b850f291e013477f9445820a5112a21c6150c7a18d47c4944321c152e6a5c85f90c6a4384251849f09123bfc86889ab215152e6a5c8eff009a36e2a5cc4a30916128487090a921a21a6c2978f3f0022523aa58c69b1e7d52be05480af27151b5e2ef85dd0dad525e2ed85dd024613aaa3fc5dd08b611347589621211d51c60978028a8bb5174a3890a8a8bb51748368489090e51faa38d49728e23bfaa4cc8bd1f45525ea2e906d09461284a3fd0e12a364342a38d45d20da02bca3881ed21a2127c870947b8a86593aa38d45d20da014406b546f83d652daa2ec49d0932121477f90d114d242a2a28c4db126e22daa23c71f066151160168082a88724b443288bd12ea3e8c35b8376a83f0934a7c541588061dfc41e540f8dc64bba769c0b91da54fe63be87bea6fb19e49be5159a2b20b4c163917095e3004c57853ed802a00840695139a2720a2a9eec42709ee51aa9e9c3d92af51cb631396088e531cb4394883ca79f3b7438980f506094f36391872110794efe0a6815728d54ed611e8317081d4ea63bd87790c254e6e344951c8cff216ca3887790e9a1efa339c6730cfe4fd29c0c4432b214cf601084808e1f215c4db883d0fa64faa22bc6e110ae091422b408990be1b84079937d0e1e0f2c9c540878112000404344838d36120a6e9d5f5005251ac03783069b37374c99e8d9a861309741845377847a103a9b9c16f033d4d7601d826b2752050a5e7cbcf26ba0c7418b8d22979f2f3c5d74be597ca0c5c69c4bcf979e0c645bb535d9a1259f46f54dd39ba64d2299ccd132cf638126e5cdcb25a64bd429191e0a14317dc8505329846202fca3d53238d321b0a98ec82f10461c2a981c4d317b100360068906a5df1a1c968c85b0e2149a6314851902465872933c05f0dfa185cb4f522982460484981520f909e21147034cab8b66166c6554cc98b66166c66452018a4621d28fad17f059a4a4281fc02f207d07de2cd81f69b13455c6c446598d42196264fc629193d059e355816695db212c5764b5f846e2d7a6bfc8491afd470e3c19728a34f1e0cb43510d8736443219ec7d7067945463c19722956b1f5455a51358fa65352899c7892d193d6e4208f5aa263200c1b74ecd9d9a126c2518489232d4406880849b0946462a880d321093a464a87fc4892635432624492c0a073126424392ce9b134dcc6c49377059a4602398d2670e6246c2766cecd0916127499c4ecda33612148d34e21831a52bc2044dd5905e20cc2b282190b25374e9ae8519243924264848ecd25dd373e8be849d25a5372e6e591e70a3a47626e5c5210a3e4b626d9cdb31b15044607881109b7314a4a4746598cb243226d9d22905a245426cfc61d00be1b9a6c5d24f23260b349504d89a6e60b3c9bb4d7d8ab204e26b6c63519b5351e9c091be90eb21d4314803f2a1533ce09186250a2e512266ac62524d1332e8f791fd0a2e47d265cc1230a325122651c5172849327e310861b24cd323e30e86230c524d1a63ec03f1f4931ae97d852323c9) (ReplayFast.packedGroup 6 0x175c2ec93f115f63b6416e84da84eb161c2b3827489b7128c383906685bb19443c0861284eb15ac2ef85d91c1e014402b84eb03f608244088e2f0ada110c62b8dbf2b2236946b793891f3a0e6c13a899f1132063416e90f92cee11647bf8ef50c4e041437342dd8bba415482384e91f524f42087c6a30d361a7c087858708ea0b742ef85d90ace383a16ec2dd094616642b5805109d6177c2eb820303f6082440885d91c361cfc70e8f97196a15b462781412a76227c44b899b03163e741ce8d9d1bbe100c3c4885910790b7602884eb21ae42e422c90670c4a3d1c019845f1d55043e34d810f0ace014486b845920ce13ac2ed85d91c4a173424e85231df207b47a0410f821e176c2ec86b71a5d043e087849b0946116476c856720e1043e028869f0d36176c2ec8e3f0e12215c2e5853b09364182028c4eb0cc2014437d849b021e0b7432d8e5d0912128c8278ed9015e198c82a84db0e1e157c49184430bbe175c2ec8e190ace15ac4db8e0f178e1cfc70e49238ac239742eb93f127d612dc2c5822b03ce0352387c6ab0bba17643868e388daf176c2ee85d91c6d198e2ac85270b0e3cfc304850489b7126c37d81f10202177c2ec8663127e24d426d466389d2146c78f8049296d196e226810e85bb043c22680510936416c24f8050821f014424d810f1e0a0144087805705ba060e24f84a30306523a16ec10f00a2015c275850f093e128c16e8183809a3bba087c0510936015c0c190470a76128c087418380a21bec24484eb0936186402b85df0bb2106c32386d71252249c4328925128224dc4ba84db0cc6128c08081830cb614ec087465ba0aa413c76c80af1d61060e30c8527021e413c76c858713560bfc836868d201e1ce412c896c821f57fc87c9677021d027602680af01a101c604e81c1019d0146038818300a111ce34c869b0b1d118e34d86128307015c27581830a1e523cb3b95452c9e57fc015844d021e11cc28d852108c5043e7348edf1d7a043caf744638306143c2268057291e0044aff95452cee118a239c5dd1cde3c9408296c888c711cc32d86d721a224b445e870e8307015c275818305ba0044026804700a6113423184e908e6191c36b892d10ca22f44ba865b202e1c3eaf78e808cb73af47b98f79091652c47b64473a0fe3b7c83c848b296241ca231c945127e22f449286d7213a57bc7b342dda91e113429d852920fe42bc36b8fa909d1060e27580570bbe176c2ee85d90b32060ca47844d08b614a42b3856f1c2a38dc71d9591094257743cc8dcd05ba13a44a2893f117a249436b909d205e57bc1ad8f6685bb17742ec8d751dd2562c7e982af1a55060e026804700a6128475e8e6914d657ba028c07100ae13ac0c190cb00a20b7449f89250dae3f5a028c50f0a42523c0288f4085bb015c27584e9217214a4a47804d04cf128477c418380e2015c29d967721f257fc7c182dd1df204147554071830612740c1807109d6186413385171e8e13a4019893f1d56249436b84552111099e13384852145099e24c84632172432c77f85870c123e248548f4080e313ac02b849d093212144918071212e3f3c13385df0bb2201c92f86c702021bc426d42678c3224cc49a8865127a246c36b847309d210bc01e826688e7148c28b826680e318642eb84250d3614dc9f886c50d921b8442b8473002a00ac02580491e8e0e84387816d126226ac3948f790c26196c03849318bba17648578f310b86148c71149239dca3c8c7774473a96e02bc9f8845701a5099e304869b212641cc7cf8f2a8307015c83381831db2122c250904f1e46416a0c1c66100ae060c36286c910ae099ca0c85df0bb617649f891351c2d099e37886610bbe176406a810109b624cc49d8923117a5234ac58fc704ce413ca5b804100963a3caf78f6084cf177c2ed80a70d2a11ca0c1c5df0bb61764346869b0d3a413c7e380a708e624c449289350dae411c13380d50202060a133c34d209e44d4133434d8bbe176c2ee85d91c6e110c70b42678bbe176436386f109b6121c080925f20b505b636286c90dc2215c3e9883d0f023c0a02bc0570c7a18540b6895d04ce39d47a986150c7a25741338f332bde257437d8489069a01342ef85d9116622ec43289390dae136c0808ffd089a41ca7fec0af2c553cce24f8ffc9ceb015c0b686150c7a2574133845b1d01099e37d85df0bb2116c1338e7502123ccc26d42678df60b5480182671166219436b909d889a3a52801c5df0bb20424a288fa292bb18d431e85df0bb23e0c803870108b625747554feb8036057216ec5dd08b6113475582dd21113f5e2269088869b18d431e834d1f06128c75e4f339266219436b844d1ecd0d3631a834d1df2116c734803103f229ae45988650dae113476f434d8c6a4344251900682db015c317816d1dea18bc31a84a321ad05b602b862f0c6a435c0b6849f03e243120b6c057009a18f43178f7f0c6a435c2fc84eb0bbe176c2ee85d920061bfc16a816d01a2040426d8933127624f445e89971e7a127c24490c5213a15244d593f1216a5b3438b84f1023a05720b6c0af0912427202bc5f909d6177c2ec8057069a3ccc83384a309123b6482780af13564fc49f590550b1605b449f89351fae29ac26d4f338c56418431b8f611e663b647f590d18bbe17643809679020e5142799c5df0bb2))) (q (ReplayFast.packedGroup 6 0x5a4a44fce5d09363992274d0b920ce146424e8f4100923be225bd38b096e13ac370974909d11f562df955926c51d1624c849f20cd16262eb883d0b1204a6094905a85bb532c3ea850f00061cd440d85db03f6082440885d9084a15b42b584430e8a2c747208c6509860bfc57986390c5a118403d82dd2d251fee316876688931ba422484c28fab000c39a881b0bb607ec10488110bb21c943a2c56d0ad6110c6328e41284e130c6df8e3f1b620e6cb6e879d02822684663891503aa319c3a0c3eb1bf1118e212863308c513ae00186330c7212dc274d0a3090a419a25bc4890936413a1a6c1b9005109d610d84b70b2d0306122940480af4cf430940518282030475b400380a213ac2ef85db0bba176400184e900ae38dc70b84c11aee0d342ac84bd0dc238fc2b6856b18ca390439f82751c860fb46fc434d8006177c2ed85d900ae385c2ee8e37069a198e25e84bf10660cbe110856480af000c02884eb065e015c33184bd097e20bc27fc21b0b2d015e19780030e8a12f4001832f0e8a36f421380570bb21b843a084ff0f2f2bcc59484d713f91d062ee85d90e8238e23a2c4e900a213ac229844d20c2147484790c48e8317742ec8dbd09ae2f4a39cc7d30b2d1c3e25e84bf105e5552383c58f0b2220bcab0432f89d213ac2ef85dd0bb238541978e1d0e7e15ac70d46d7837e5402197c051000613a42ec85df226a32d42ee8e150ada17742ec85df1c2a313c0a0856b1c360cbc2c5c39d07da377a274c00300ae13a42ef85db0bb2159c7078b091c4a2c2c22184db211a13fc57944e98006014402b84eb0bbe176c2ee85d9162a38dc70a8b131c4613a44178af309f2198c2cb821b097d13a62ee85d91c4615bc71d857118be177c70a800300a24e2c10984e889b712f49c585590892086c21d8596887b423425e443b8faa1f64309416d8dc24e2a097c6b32195000e001805102da4314097849920c104be0b6812f00a2015c21d8ef50ace524221dc00300a205b425090c482db04bc001805709d6175c21d8499093e128426d84591cba419c34d8537087a02bc76e85370d36397421285d70bb24154289816d1ca6153a26dc4591db110ee22c8003025e109402b84eb20b6126c24e90cb1dde1a6c29b93f109b6159c21d44db8a6e1a6c0018e63025e015c2eb90af087b156c2c687070d8910ee73185d70bb2145c0b6cb0902d904be001842500a2015c27585db0bba176426d8e37162611d423b858b1c4610ec36b84590e1e10f479b905b215e126c24e812f21963bbc02480292a7a1b12387c5d90bba388c24c84a10b7a3c7c76c81eb19891b5e0288057218a1264250906129223bd22c5c4db0bb617642ee8e3708ea2c4c001842500a2015c2b8856f18be38ec274820f04264fa4579861309e3111426144e98bba17642748df109e20e54a0f8e0d17a6135c71c44f18bba17642748df10b1601eca6e8bd309ae4fec71c44e9903607ec40885dd0bb20e743d0858b134201ec48a8411021253745e9443b8a4210ec22c90c489b7177c2ee85d91c2910f628b845920b510ee291852120b50cbe40d81fb0412204453d4275903607ec408839d06261e841978c66821f03cc261400380a2015c275810f0b0e136c34484eb00ae0144087858709b61164001905509364f9c85c400389d6014408785870cc6015c26d845f08b2176c2ee871704ea10ec496892910fe250427484f10a2e000c0048e8f217e020a13ad04704ea3a5221dc5df0bba10ec21e85e90002017c7a38e8e89b7198c2ef85dd210a42d426d845b20c2189428b8f4709d2000436b44dba16a198c84285df0bba118475384db00be13a436bcfa90879198e226845508a63a9c83090b504eb00cc3128f46821f1b5c087827508f6120405985db0bb2159c22194270b96130c71f84d701b24c0a32dc0b70901162e40d81fb041220449d24435906612d42b242dd872a0ac61cd93b31b6109d62b382b108ee13ac13a858705ba148c28b8f31086a1274774443583da01242ea80d101e6110c06c84c285bb0ac402b8051021e09d421285d70bb22c2424d849d086a0b740b690d6886b39443cb8e6485bb015c212810f0bb22c2413a849b0562161c2eb82dd02da42e216ec425021e09d4275849d0936162416e8ef9086a07c42ea443589d224f44c686250fbe229216ec4eb09d224f44c6871700ae176458482dd0c4a175c38386c11c5a1f7c3fd84d70e8a20f45e68f470f1a075404c80331d010ac6275805700a2043c13a85890b0e10942ef85d70bb211fc9f880210936127477c8ef51ca23ba416e85170e0e1b042e18e0e804b0054012815c84ef00445c5427584ea143c2c38277056213ac02b80510b0e09d426d810f084a11dc21a44dba92a116485a851b1e7910d6221805100ae13ac2ef85db0bba418482a904708be1c5c28d8e8f1e3e017c21e892d125221fc4a084f1024e403c13082dd0aca05cc02494451db10ac6087842500a2015c2ef85d908fe4fc457d8e190022135c21a8bc320c2117c22982dd1a8a159213bc2750a1e1624087805100ae13ac2b6856b09b6143c2c585890b0e109440885dd0bb2110c6df9591284e08842b287810f0a50fc309801504a2098459689c914522a8c55f843507ba1d0439c93891f8e411c56a827727a20ac445744db80a2015c23f8011086a418472e84250bbe) (q (ReplayFast.packedGroup 6 0x4be001853d004a000c3fc8823104e1c940bb84770c22183c40b81fb102217742ec812f0baa080c261821d1c72135c3d88bd310c215dc1229407012e111c1dc80cd1139087671e8e230e6a216c42f8e3b1be2158c4d889151c9e0e741cc8c5f22a236b2101c0fd01e604bc01280030ff21cd440b81fb102217742ec8e231c7a2f4c6ba84d71c72217c6f883110ac654642074177897a09d49c5412f804a000c392808f904e2094045c44300a30cbc2614025800601440458725004a110c33140258006080c01285db0bb2087400182030a7a11dc001808b0e4a1844307820300a200942ec812f10761b8425c84351c5a08440bb817309ae2f340478113036610f606c85d4825f1c9c2eb85d9279a100c0278e59025e3692045c20300a2009400185d9096a10f429e8b0901162bcc26d84750c261e142c68448811717640128003040614f458484b500a218e4319862d283638b427584d7179a03cc22184610986022c0478922887b109c2128423087912d610180250006176c2ec821d8a7a3892101c5db0bb2080c02880250ace3892101c05104061c1c2ac870e84070144101821b09721634416855b0b25080e0288203105e110c26142038bae000c028821d089211d421284b5040624b43094203804a176410144b58bae000c028821d089200942ec84630407080c584421d8e4a164c10c821d086a4f32101c0510bae13cc2c98219043a10d441e855f0985014601280030bb617742ec8e37162a2c4c711820300a238f43a887d30ec22bccab184750c2613c42ec85dd004a388c00180511c7a176c71b82030fa6086c72240518bba17640288e390fbe080c0128e230bb638dc00184d717a603cc25a87070a6a12da25ac0250bb21774711820300a21ba471c86b30ca61f7c5898b150bb638dc00185d708ea12d47a881291cca18e49e686128dd317642ee8e3909ae2f4c07986b30fbe176c71b80031b7a130c23a882f1ea204a486585350b8239e466246538bb2177437484d717a6111408740518fbe080c01285d90bba388c5898b150bb638dc00186e100a2194c6628ab5036a1df430080030dc20144364867128351df621d861308ea1652329c2030ca602260e087df0bba176469583f30112170406380d51ddd194e2ec85dd0006176c71b80251c461f7c370875500a2080c5898b152bba533429a84750c2611a40944203800600942ec85dd1c46176c71b85c30b8a1df43aa8cc51c7a151c2cc8b130e6a205c10181fb10221fac4d788a32bda07445e9849d0946122c7cd941920ce413c32984628efb17742ec80251c46176c71b85c5198a170c71e80030b321cd440b88111c721acc26b87e717a626bc451820303f602649dd436588a6506216ec399135a266cba0412f86e60d7c72d40c189461274833402585ba1e34012850f0006176c2ee85d91c6e0d94060812f198a16243b386390c6604a22c4c7230e4a39e2097c5dd0bb238f428785d70b7e398c09786e1279a01443b3412f8bba176471e8e3920ee04ba060c36505ba1e342878003018251dc30486330d91030601285dd0bb20d9471e8b13162a176c71b82dd0f1a143c00185d7018218e4316941b1c72175475a84eb113e135c35984770b0e2f4c27480f30ef90306001850f06ca0b743c687670e4a1c8c2cc85db0bb217740128e370bae175475a8e850b125244a47804701822f4c26b8e390dc21c249e6844f044e130a2c4c5db0bb217740128e3700061c943918e8508ee1c841b28e3d16262c5416e878d0a1e175c44f85890dc212e471c84d70d662f4c274877d848a24bc2bb4365804a143c2ed85d90bba38dc3e98003100a200c1b281290c7252443a0c18304cf099c8654365a0461c9438342dd8bb200942ee82dd18be15d462442dd804a312400185dd0bb20b746628b13162a176c71b8735102e175c10181fb10221d743ad874f07d638f45798df106ca4f646e68563134e26c447f8915079e26cc1938395072e36b4a0a838d051210ea2b1c5bb0fd50d963bf8dad072e16ec85642dd8bba176439a8817040607ec408875b0faa38f2012c02505ba176c2ec856b1c810b762ec85db05ba009422180f317b215b428780030e6a206c2ed81fb041220442ec8c650ac636c41cd96932dba04240a083650e82331a2b1cdbf05fe0e9c9d944bb963a2c7c39a86390c5a11842b6807b18ca5a4c1cd83951b621e2404995be80a318cc3168708804b0b7425d858d0ab612ec16e858d0ac612f423a84250f0a1df43c4882d044e175c00193cd01e6086c28785d90b2651dc2b687970ece184c7cb89fd1452293c012910900a11e5e0018735103607ec10488110bb218e4316870908c2561403d879709ae2e6c4578b4e8f2f36dc4578c6c8ac720b42b182748b1b089c11085d7107a110c2b2858d097912ee41982dd044212ec2b280030e4a109c25c80f30dc217642758796924f375c6ff42dd924e0b7422485d9088612fca1384c312522ca426b80d913f924a62128003125210d4392858715e6118c496c639025124a63e98003043215744028592924f0b7428780030bb215ac2219591097e509c26190770e8a249cb07863929221d9c3928dd5086a17546a283eb236e046c803492788ee10942ec81290b0e10d40b9811b09d11d162ff86110ecd04a63a28128924711dc21281730052140421a48af8736) (ReplayFast.packedGroup 6 0xe820fdc403080a3fa4b1882b319b20ffc66e804f00ca09cc111821520520a841cb8367033e3002032cfe92c620acc7e28403080a0ffc032829d1ebe0b1c66e8cd9053e40a41cc839719d63004343809527ca33a2032c07b1fd258c41598fc5009e100c202832f05923364032835b20520d3c15a40659fd258c4159840507fe3f141648cdd1f32013c1398f5f054600dc1ca81fb00ca0ef41df8c012ce633aa197c04f04e60cbc1d0839386ba0a8a197c0a5201a417c027882b080620dc202835b06d240a43df906b06e61e646a441fb9f8a013c15981fa856b0dcc80642b3809e0b9c7e242b1880e2dc2134c49d093246ba0e2c239047a2d3a033c64906e619a44ba88bf11d209fc0048330800307147518067120e00047bd8839045220a410b85e51ffe1c44380828f0532026418393ef11964f248db41c580023dec0338441005e10d403d82b1120e037441c82291052085c2f085e51ffe1c4408c870102122f145008a0501062f6c43b887f10c625f42368fdd08924262033c1c520ba12740338ef0838b071484f8fd51de2128c86641c5a132071424490cc838b00047bd8229044a20a410b8835038a1174aa28fff02320a4414d868b0ae23a8c084903b07224fbc5a941c589163bc2031c10324cd000603189070c3a00043808ffe8387134c68c40638386116482e400180c6070c82e909f21320cbc06e866712ea25f443288bd04d23e8c0008ea308a24204257899c80cf17842f280668387179403185e100cf12149fe909880c70e4c7518ef108c64174228908100c642647ea90cd04da22d44bb845d1d4a241a031c3931d46118c82e80630c4e583c86940639de202841c98ea308c641742289081083600dc197825304d222ec03382b110de01a40e1960f00c6434a0e1c1c508ba241a033c45d0071018e159832f006e09a445c89811176223c459893d118e028420d82531cc2175c2f282b110de58740a4874b0e5a01a40338063045e070c43988a9041a257c48088f726be56e44ca901d2bb2433c15a90b11fb213b41e984391b91118e7788491213212a4224cfd521990e4e1c990d30c4e3bc421a8037065e09a445d887d0106040c7ff43939de20e4c2459098886b178c2f2805d00be59121c9cfd5219a12a4a06905c865f0cbc21a90c7072610d67ec82c71ffd0e4e1c9964b1de10e4e869839305620acc0568449203a118c4748333078e10d2231c03b0c4e4f12224c0ad07a610d6b36832e87273ce47ff82d30725103e31386bb11490e4e77880ad069b0124736432fa19a0b547ff42b18246048415842b38e321c5c158d01d219e42c213ac1230a36099e38b84ee841308248f6851723d508262918519261d027e04f81fa837306e409c41fb83f617ac2f4820391920aca0fdc26903f622cc2f888c7056507ee8438268837b16e411a95708307166c78b953926c905de2d29364825308449f7408f92aa252a044d4570e2101461269548804b08d4a5e4003804a177c2ec85dd1c2a15ac2ee85d90bbe009470a8051196a023c001881b03f608244088e1b02ee383c04487350e4e15b462781292e9d05de01285df0bb217742b38e14818306f41a640898bba17642ef8e150e6a206c0fd82091022159c2b5856d1c1e1d9c70d8c4f0282162cb6e40518182177c2ec80250bb6385c02885c71c3a17142cc808f0bba385400187351036205c408856b0ada1d9c70d897f189e182439187251d0a4fc404487e7135a266c3ce8129872a0e6c9d98d9c8113128c04440c1804a177c2ed85d91c2e01442e385c5011e177470a8003291e00442b587670c121c8c392847f1d090146094808f00063b4400181290a9a177c2ec80250bb6385c2c481b5011e2bf457d85dd1c2a07cc1228bc309ae3864a2b80c100a210ec761874080a319c42b380510e1103062c481b515fa2bec0604129800600942ef85db0bb2385c2c481b5011e2bf457d812901830304300812f90061b22060c43b08c61652047c4eb000618cc31c85f9004a4fc404780030c6618e4060408f9df2022624d8ed880a3216c42b8766804b000c01287b100a204bc4138823104a1cd440b81fb1022176404785410a5614f40bb95dd0b2639e4094842508ea086410d86330fee3d4442f80890ad21124309825d04c22cb45718b31149e0e4c50c85c1040502262ec85dd198a022471e408f800600943d8812f011e215c3b386330c5a1c32047c003004a1ec4028812f104e20942ee85d903061fe42ea947710c21d143b385fd0c7213ac2c3847701160ee40a8808f1c4638e471e84d70d662f4c27480971a8d022e04585768307014401280032aca060c09486330fee571a0c1c02500a2559409780030c7252440c187670fee099a028c02504ea0cbc2ed85d90bba38dc1ca8827104a110c2b3856d00a2319417f82b0865f09d43c6812f004a209c00187351036176c0fd8209102217742ec8e370886159c2b684c318ca03cc07b80fb0f3a5a4c5ec84bb134204243b38915082221646fc4275804a000c2ed85d90f62390210ec21d073a0e64615421d98820e6c6c842038fd65464727412f8bb204bc2ed8025104a209c00187250bba022c71b412f804a208c41380030e4a04bcaee8e790b26083c101821b098607ec40885dd0bb2113409486ab0fee110ca678e231c7a33146e68bd30b7a55d2101c7550005)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c223f5c7350fd614f44d980d10482346c6658a11156a0e747ad4ccb884a109c91885b919960e743e087c70b1e289a68dc425084e295c2dc8ccb0f821f1c2c78b2293671fac29e8735084a109c697858f0b4234ac4f68d5128d225844b48983122a346c4d98c67073a289a695c7351a55351e2b38aba9a5f1cd43e08d2f2ada16846654ab58846109c3b78771156934be41787c1105a21142ec8423084a109c0d08219043615942628d2f0b72284452b8a3d1496291c11d83fd1a7b05943b7864a9a5f1f0439a8cca8c971b643254d2b884a109c66587c10f921f1c2c783df15a51fae39a853d0b6a1faca348cd48fd726a4422896112d2260c48a87eb04763354b7e8d1b98ce2c8a3f5c9a9144e1f1c3f54d19873a393a675c39d19ab0fac4f64ccb837a55c411d8a10998b283c5028b04996b1a1c1534c9f90a6211c5994c8f81e61312642cafd13922a92633c7c7108e1faa632c317017e39ca62cc77f071923ae1b988eb0969313e45f8b8a91d723ac9c28b8a9893094c01b80a12a4d310659985a9163d30fe4228d28986b211468d4c0981b2530a5e4c425084e208c42c858f164d2e2e326936a96132b2c6df8b1a95d316642dc859f161127b64f68c09140b108c2128dbc93db28144f68ae88e7310942138738940b28a45024ae5884612f24f6c4d713d928a621184251361034606894f71451168652f85a114b528a657289c9179118ee04c846081a328a40688b8b0c7530b60678d888c7718ec37180230c160edc616463b8c760fac52a84d914a130b670683df0426526a615c3eb147d305612395c2971728a40688b8b0c76272430785fd0c16181460a8c1d94de133cb954c15982a217c2fe860b0d12520260ac63b017e07040118017019e27242fe860b0d86305418d86b7230130562658b0097cb07042e84b8b87da28a25b8c423084e058c0b28b4b958236fc58a463b93fe2d2c503885f07d6008c305801713b2033c31d82c32956084c9f78b71100e3e525b8c35b1b1118ee31d896107d6275421384250dae27ec1f18a0f108a289231dc3eb13aa276421384250dae27ec0d3859927ee18ea5a5c9c9099a27c2596c6b52be118ee063863a962716cc2cd8b0993aa26a44fd40d194520fac0684adf95be2cbc4278b3495bf21244258b2a957f2c142638b3294d71ad46c540d19452008c00b80d114d516862d08b32956b28fc6df8a4a8b4316845934a7b884a109c78c4a6b8842109425585fd0c160fb43644a5f94be16b42dc8b1e94bf29442cf8a4c94532724502cadf099627b2500c1590a9d27263768423084a03f426249b18dc212f24d4c1b52ad925fe2dd85a3164d25764ae89d9061627724aec31714bd252e07e938e882b0cd415943b187621dfc1c78211082919be2fb86030cde027a283c76f073a5734283879c928334f49188c84927f18cc496493b90ae11a21d7c3af28a924e60d285b7018e009249bc7f30d8d24d634b8699107924ce0b1839b2b4d24c64a695e6925f1b8c393492da842184c34e830492530f9c36349238d2e1a74a6148c989a6135c2648bc2915f55ac60d88ae918f1ddc0b296b329e122be389830288f303dc23c4757991e327c92c861724ad1d363a687570c2522ae1098304913f1c0437f934690373b14ac04817a6722f94b3d9408902355ac38947d5a02e54acb3c47978936122499b476190b60222360c69d0d811d562658dde8e833b1406943338e320cca396c70d03aa1b24393c8570e211c2676280d68e0f082c61f46e9904a20cc38846c1acda0afc058830688f311e49c546bb8d363272340c0f1060d05b6079816c8ce31a7443440678e32019a334c7892da10bfe2c382fe8cc7110c08746538fb60f72031c02d00c518e6b1188ba8be3219472b45eb8b0e142a2efc281060d175e1cb95328b8f152413b458d8bc654ba2c5c55b0f15162639583448ad3151c2b1c639291d14d661d8c7289e7017c32680831f9255fa278c04328e113be1fd8163115513ae7168e0f09a22f32274c4e918da132462744e9898e437a105cc57041613545a543cf90260f3a26dc85f2871082e10583ed18b9082e60584db18b2082c18794f71839082e26d8c590d6a0fac5f9884329ee30743688c5707be16e41058c3489b7217cb7c433f857a02c419f44bb985a332a25cc42106123b3225bc4a1093e466a25ac127288d125e8d887992369118e34d848088bb1a1c38644498cea1a043094401ac0208aa1fac60d0bfe1b22158c2b1231612148c642b1893a122c98d4269893609a20e9c2b103a50cbe30d8cd48613182c2fe86c0856b097c18442b38efe0e3a0fdc3370715027ea2b870a80cb01948328fe9013e0b5c16583f51dad027e7f4806520ca07ec159809e83f710040fd409f9fd2019404f9029065e0ad402782270806101466c8373072e403460080a5017a53b221ac397181d0ad641d840507fe4f9415a872f272d0cbe0278401080610141ff8cdd19e20acc1b982bf057a40343048eec856b100c202971d07325bda04fc40100ca419404f81fba856585c76b84972099027e0328fe91f8a0acc1ae906506b63d7c4d483a080cb01947468fe92c620acc7e2804f044608542018405013e0b2416380a51ebe40341b3835b1e3a067c814818506e6305204fcfe9009e0194746805d2c620acc7e281fb06b63d7c018835d013e) (ReplayFast.packedGroup 6 0x133c2378a548dab08bc11b89d48da7108c213876f1365139e8b284e68d234a2491b82cf259117d62cf93e289db02fc1a444e7a51248dc1669174897308ec5c244b181e2177a237ca29148d002e2b8800b040229442378b1f0b8a26a2237c201001629445998b2f108228ac30785fd0c1618142bc8ceb188211bc66a840d2e56243435c937488df08e466a446d8ace2c52235c423084e1dbc3b88b4a870717742ed8b1084fb109425c420781c2037c642400b801608060e081ab8bfa182c21084250d920586b9a8ecc823f108c2138ab71b7e2bda016ca051441002e016884508de1084213800b142205642a785990b8a289c3e3811f098e288208fca310bb2183c2fe860b0c0a108c21289c9142e0ff42b38a05144627443b7823f292606ac4af400b805a11bc21084270016295c0ac854f0b321714591811f0ace2c6208fc23b108a524c4af816502c2207408f81cd898e2c0a08fc23b0bb227245028aad1416037c43981af023d058642294930f8e257c2ec8423084a058458189c9155a0ff40d5c96f0d9a12f20b0c8452926257c4a98fab023f0f9456c400b847600b4422846f0bb210842118425084e002c44988971292258ca4985990a9e056455a8a5f0dae55b42c7870f148608644168a472bf2159425895e71495002e11d802d108a11bc28784170842108c2128427039a36fc13e84e702b2153c2cc85c52926258c4af899b12a6002c3b5876d0ede270c588811f0f3e1cf40b095a7031600bc0d58889111a21944b5891d08d610bcb0f9332835705249d881ab2945047e3b7881304762114a49896113061e3c3f386b914e5002e11d88452926258c4cd894d0846109c6df8421084a1e8408f80050016095412c89c513860594ad495e72b4e0524444888d10ca247472b89b908ca4c0494183832635047e422823b2926258c4cd879d0e7a1cdc3d0895f12a6253420b8201102a190c0b095a7031600bc10395cd1622528c2c0811f08d6529c0a44207805e190c09193b11112219449e896b09da1b4c72b95e682c3105c0fe816502c22c44a5194d109da11ac2fa4201908a08eca49896313361e843ce895f12a625344b285d904021b54236818d040e059434846d584762114a49895f0bb2062cad482070d2357845884201ab9a2c443e394a3040225ca236c02f0e6e258c4a68965082e10842128123276222244468865127a247413384ed13721f1caf3897300be395c825846d10c5139e11d88450842108c2138ab514960594ad3818b00f610e609d854f0b32524c4b1899b2bbe1e8213ec02d08de17f4011860b073a03444f683eb147a09f44ea96f910be29541ef8a43058a28e436182af061e1ad4949427d947a008c30583df14860b1451c82af09b20c3452a92950f321a2494841cd839a0e6c6158a1a839b08ec42285d90a1e105c2108423084e09f42a785992926258c4af899b039a254c499818d147e27040af81fd040e05940b085c515762af42b287c729a2528c3b4896f08d610e43ce87a10c8613b439e85f484fb04ec0ac818b02c628fa0e6c23b108a176420b8421084e23d40e6843904fa058c3b8910d1f3a56e40c5879d04b2048430c864900ba04ec01793b10a9e22242cc88bf11d225aca498cbb09ce257c36a95f884fb21140e68439129a143c2108427147e05642a7859904fa048c01781491112219449e84ed2bce5c842638e5688731c6c39b879c84fb56a46a341cd91ea253411d95cd039a062c0b18d46839b08ec42285d90a1e1084213813b005e153c2cc949312be25a413e811f029222244748439039a06bc6a384e78ee24434199879c8873105c21284270dae171452189bf147e06b4a9895b884fb254c2cc802f0a1e109421394a3039a1b5c2e28a43156a28fcafc87a1221a13bcadc82ef0c86048402c827d0292223c46241cd8ace2c42016ca35167608ec425802d0b32524c4b1895f112e25340e68a5b0b8a2c9c3f58567146a2c2411d8b3b0bb22c6cae6869109ce2ac421c80d1073a3264ad347eb94b606bc1f28adc839b109421381cd034e069459386d715b9073651a823b1676212c01685992926258c4a6889712be073409e813f0ace10e651a8b09167608ec4e585d9082e2c6caf38691156227240688b0507ee0e7421c88732b4e038407292028d230ff443980df01d633120e6c23b10961664a2d9492805b28d45848b3b109608ec4e5846f0bb2105c2108423084e153c09d815914b629b44b18961112e25349fb87eb0d2207345e4818b03120e741cd802d01a22b2c5588dbf07fa2c6c69495cd01c6037c07384e710cd2c26211842702ca058c5844bc98fd6108c2128427164e33bcab6858f15ba086410d882d0f8220bc1fc94610aca13140688b1b160a34f455847eb8342069cab68b268d2316dc52d446f8e6a1fac51a8b3b0476212c348853d13522c9c237859d292511be4b1899b19d611ba348c7eb167628d439a8a5b0a7a212c11d85d90846109c66580d113da2ac41fe8d1b133e11bc1cd8acb1b7e2c6c0b28a6d12be2f2469480db01be03ac5078b0526de1a425e4c3fd164e2f24ab686910342283c06f887294db212c11d8a6c9a37212c11d8423084a109c4b28a25164e55b42c7870f034208644168b051e9615940b28b1a88df212c211842708dd332e425823b0846109c1ce94e508df1e7423789b38ee2)) (q (ReplayFast.packedGroup 6 0x1094213934f040e137c16e8af683ef00b45148a7b04fa009408f8005004e005c56b8b1f15fa07dc2088207162a0b762b683e902b90b162108425084e4cd49a7851726a909f6012811f000a16642d185bd02c229ec56983e9149908063b883990f3907de58f846515f906861f38766805b00b4595802d098e2c0450284b282c30fbc2dd83f914b500b6016811f09a62b5a016c02d02c206820d5c3e90b9906860d08427084a1b5c01280050c1e17f421087670ba624240f6827c8343109c21286d7004a001430785fd07ce1d9c4bf8421084e4bd4975851725a500b608f802d03420c6418780d113da0f8c54941a187ce2992016c1cd004a001430785fd084a109c3b3830903421b5c4bf85cb035600b435b8a8a805b1084213802c83571cfc6ec41a18c1e17f40028767039a009408f8421084a2b7439f86b326ae12149a541618bfa182c210842507d21b140b04025839a06ac4268005084e109408f8ad10dae2c1c53881a11492069c2d580c7004a2c2a0d0c00503422c3c08f83e915a106ae00281a1161e047c56883e313d906860d087df04010686002811f15a20f94524411f800a06ac0fb81cd1082047c58585b503421ae453841a19616292466a95f1294251a208fc1f70c1e17f4002811f0ece0f1c0e68027003a008c3058417084218142118425084e1cfc2dd81a1068a0b7406882c5051610ac0e681f70b76068416e89ed000a047c1f585d485bb11bc235884108de5c5c16e8ac088574d549ad9345269a4c4495492850e3e049c215842d0c9a1a5461341a1891e17244d481a08b93108c2138dbf03ee16ec0e6873f1082001408f85d50aee05bc1f589ed08de5c5c58a89ad133656941ca809b2381123e0fb85bb039a1cfc30785fd000a047c3b3860b084210942e49355268a123c36493608b93001408f85ca8afb0e6cba8446f8f9209044dd417789ca023c0bb43f98b3226a44bf41f7823e2ccc08f81ab14b611bc0e686d3000a2c3c1fc8423084a176442585c9164e166c0fb8b1b0afa257c4b786cd0d9e12f458246cf8b3607dc58d857d24c2257a2e4c11f0b92131c58245c9823e06ac52d8425084e3a144178ae48afb179c11d856d146911be21284270f821f347428b2687df17042de8b0e835707040d0c1ab023f047c2138f970046005c06b81a1023e3e4c39c41a18342109c08f8f9713aa294411f81cd109629ec2cc949312d2245442583ed13da4ed451c41a1839a0684426873683430fb44f6811f14f6166439c81a107de27fc49c89d887df183c2fe860b0c0a1354632972a840f10842128427266a4d3c28c920a823f081c08f8b1f07de13544fd43ef88463e6c2638af8823f081c1f787370b3a51a44af89531f5628a40e6800515ea07dc08f839927c50fbe103800507de073442680051616168c1e3860f0bfa008c305860514522bf47d5846f12b61b6448a8aa52e560b0c9da94bb13fd0fbe58585a3078e183c2fe80230c16181421280d113da0b145528a2915fa11941f7972b0b9a0abc95244e589be5b2a236c421084618ea103c20708da2cac259c4d5140d11b626984d713fd081e502820715be11b42378b1f09a62c82237c4c707f20734002846b1a3a2c2a236c6cf098e2caa103cafd09a62c020e6cb2f039a134c59a41cd965e081c2118f9b039910e647e8dc6840f10e45148207160510e659a8423084a10e46de84c9160510e659a84d71415104621284272be500b69ac93430a2e4d82002c005165e00b400284111606282c26c8a2916691046002802d040f282c2678b2e805b00145978005084610946de81cc800b159c0028207162e134c0164207805a001451484c715ed00b623680058ae20012005c423084a323a002c005005a28aa002c5c900161c6c210842702ca1d940028a4d045e081c449895f0822153c09d876a88231c6c2cc85e7163d081e005871b0b920014526822f02ca17744a4820708222be44e48aa107fa21cc0d283e715a5104638d84c7163d081eaf3800b0e36001406d8423084a12cc25f8af8800b002c0b280050e6e06be1ce9672800b06bc2e4876f0bba002c3ef850f082e081c449889711322524487899f2b9a579c272805f0822040439e843907ee21343ce87a10c32191c358874b131a264c4c7887d12ee020c1bb80050d9e25ac3e5897288232524ae684e52bce1dbc3ef850f0daa1cdc426839d08221e743d086190e96263c4bb8377063a27fa103c07b035e002c0b285c90bba11bc39b86d50eca108421383f7073a313409d854f0b3229444ff81a7040e22a49fb95ec88df172401180172a6d10e639b800a835f002c3b281650b921dbc2108423084e212c11d81af140a11bc04c873d0872062a237c23b109605942ee8893112e25244b195cd2bce179c512857d0eda291c25988a6835f172400581af027611ba3c7c3f907fa2a4a237c78f08de27523c7c23b109605945128963112e1dae39e818a835f08ec425876502ca177421084270a9e16642f38963129a579c0d7876b0846109406d84b3097e13544f841af92be27543b681af10e6038406f8a47139228f20d7c1af07ce290a3b6c3f707fa034451e476b9a520fdc1fc83fd01a227b41ef8a928e7b0e7439bc3ed13d91ac630c86b113391c6e2e18a7a8e1f2164a1c45c98016172421084270eca2802016c4d5098e00b44e8446f89b2) (q (ReplayFast.packedGroup 6 0x5caa002c0050aea002c0688a2a801700142b7811f005a27b4041801d0016005c4ff89f713e6213c1f581652912275200bc01d09b200142b78575005a27b404181830016009c011801716160fac06782dd14a103460418206805b0014345856f01a2020c0c181cd0059020e0688101030602640058423257e108495e8427258600143c691170066017c041887f124225f4b0a92c70f6a4b2c28b81ab8c4a10ba0c1c3bf0009034600e80050632060c00e830f06360c6406889dc81c30f0c34382a2803b0014345856f01c20efc00e802d9616002c002878d0842108c21392c7257a4afc9618dc50a32145c91b91d706da4b2a00ec005077e03842ba856f0d16047c016801d0c0a0bcc16280d113da0a2c0d542f3805a002c2128ac3162e2c34516816905e627b4429949f291216c42cd8a55166e44d459042f3945a2c3400283bf0016009c011801710ba5be41f58a071506033c52a82dd82ba050405f913e858b0b140e6c00b293e166426a8b1313e5038600280e1281e073407082c512b9073600280e10d1600b400e860501a227b414583c303570a8c97783692d7d03860708a0703560344554830d150506ae5038317150500b600283ab05ba073401681ab058b0b1400241ab800a1dfca8981ab12ba0bcc4ff800b000a527c2cc8ae91626283c3ac89f285e700143bf95130d0e10842118461047a2574005807b09aa28ac5b88e20805b0bcc16e81cd0846109c6df800b145a2c5c11c8165005a01ec04c818d140e225c18b890f27c22caa179ca8305ba0734002877f2a2606ac3438a732e62284c0b28239001601ec0c68897121e0264005860f0bfa182c302895d27c25caa16ec00513da0bcc16e83b085e71a2c00242dd93da001416e885d0efe1efc1ab82aa85bb00144f6885d0efe117c3df8353076109f63bb84e48017002c070c0e10009002e0028575001628ac103c4d513a107362ba80048357216c34387be830757544f6400b800a1a2c005842108461182005c0990015047e2b5800481d7215417940db8d160aa2005c00b072a008c30582c301d60344aa7839701b503ae002802d00160e540118423084a047c4f6885d27de08b41098247131206ac07584bf030503ae3c78005084610942b5856f097e073410389e913ee27fc4ea80eb034a17740b285b30282539a103c30d154a133c54d41cd953e0c344f941ab8046182c161817d000a009c00b8423084a15bc0ae84bf030607340d58a9f13e62b4405f81f7855e45820e6c9d5148e133c52841ab884610940a091db23ba44f425780bf13e1060e30785fd0c16181460e89d8823f0014016868b0016008c30582c3072a183c2fe8605072e257408f82a326d206ac2b781cd14ca29ccb958a710306519453a8a3913521664a2041cd839a27a426a8ad6839b0abc4ee84d5154906ae002878d0842108c946928b244e3714948411f800a1a2c147856f023e278426a8ac0823f2574002842108461094213877f03563164110835706aa12fc3df890915ea216c27584cf13e500b6002842108461a2c230400b823e0e5c005802d13c2036c5478ac10622109c21286d7157a00142b78ab90b36510206dc9c9156e27842678ac0805b047c1cb800b1582047c1cb800b140a2adc1ca802d03ee1334561402d800a0074302828b005a2b0c3439746805b281455b84cd1581002e002800b023e0fdc21384250dae0e542118415066a0f9c0af822118b20a040168c9f039a13141f280da839b001420a8219066a008c30582dc81b72be457e8d29148d00b61ca811f0016036c0028427084a1b5c01689fb01c31a2c236402d800a0f9c64f833518b20a04139841502be109c21286d7084636fc1c1823907ee0f1c2638b15154a271c59986d90f8e0f9452885a1034e09f443988a9115a00b418589a712aa236c3b98775276e5c444d240db800a0e5406d80e10016047c1ca8239099e00141f3841502be040421384250dae108c6df8383080e2c7c92e8b3304fa0f9452840e18016047c1ca80e1000a008c2118425082a0cd410c822118b2073410384c4839b001420a815f07ce109c21286d7084636fc1c1823915362be45828311039a09f61fb81a70df107361f28a468017047c1cb800b039a07dc56184d3158107dea078004839b047c1cb800b072a038600280db866a0a0462c400b872a073406d83e70015036e06d80050046182c211842501be038454d8415066a0c22005c1cd072a002c13e81f6858b1a1c236427d800a17f430586c908b903ae4ee80eb13e107de0e680db072a0014011860b084610940fb82c513ba105419a827d0613086426282dd905e535a162ca05154a09f60758afc801700140118ab1141e03ac20a8335160a08640058c5883ef07341ca8005004607dc2698aa9082a0cd4075821918b22c04005c00b040f20bc37783dc83ef101c9b38ae9288107362118425151e037c07589e11b7a2ada0d5c77f072105864229492823f0f7c4f6402d87fa192a012c7710af9001600280250356058430785fd0ece00b4514811f039a10842128427040e1b5c2e58abf058a1cfc2429344835700b4514811f000a109421381f7040e1b5c0d5420795ae131c56741f788421094a0e827d005a28a408f81f7098e2b3c103848523320fa4b9a420794f600b451481f7098e2be408f8acf04fa00940028027002e) (ReplayFast.packedGroup 6 0x4ddc204884d072a32d459c41ad964a29640d38a89017e22149fb81a98b560742085c0e1151205dc02b80df055e07340d281ad035229641f58aef0216220c36588d712220bd440793b482170fac5778057055e27340bb80df04a22cc4a5f890b121a235c46782f10186406c08582db006201743be41cd80ae0abc06f82410006015c1fe826104ba08340af81cd058a2b220e6c25d04be07340b1837506f628cc1de926e8483015c15788dd120a0bd440a9510839b015c1fe826104ba097c1e6926d120a08340b1837914660ef494b417780ae0c34188815589ca299a070c05701c2055418a830d06222a043b98a6682ab05541f5875882ab1f7c4eb83f502a90386070817714061f7c02b85ff0c1a097c4eb86c30d6a055494983e5055e27920bbc77313d6211c4fe82dd0b6a090448689832a2e05da070d3ed01c21f7c1fa805704be135453c876d15c61ae48b7823d2b360abc0e640e18fbe0fd43b080e110be4e82070c4d701c11df643788bb03f11dce9fd87608edb030c53c476b8d860552070c0e115011d863b0876b09aa2bea3b5c4cb0ec327bc26389fc8bd3058c0b285e88eb30c244eb474d8b5a4ca2353c0b90d4e0b0239ec0fb00511ce642386b92d451cde02f8109285a3a8222bc0af009a034c7a686350d361b2422b86c48e3f36747718e1a8e374fc436b466d8f8e167c4b7895f02c119ae41988270f7d17a6ae78b8a84fb19b42f4866a811f023c13e4005800a1d8237cc00512591bb6002893e8db300143a6466f800a19ba36ac0052add13c600284f08893001422446d3800a1df221dc0050875027e002809e818300140604089800a0222367c0051ba506ce00281b2836300140d84673800a19ca33fc0050cfd1b3600293a88d6f00149df46b3800a2e92356c0051135192e0028d4c8c27001444e460f800a2bca305c0051cbd181600295da8bfb0014adf45d9800a4f7a2e9c0052841172600290148b7f0014a2b45b3800a4e7a2d3c0051369168e002940a8b4300149fa457d800a4e0a0b9c00502e500a600280288a8b001430941bf921e242c47a88ff037d13ae9b882d305aa46d2272c3ed151112ce130825d07525152247c25b04be36ca23cc82f0e21105e11a841688df08d461a43418c220d0220ac3ab082911b637185de865f18a4197446b8c3a3eba0e2c241038907ee0b881fa88cb214c907442d815a4f4a215c6e508f1109e00282e500ae51aa212c54f1a95108e1fd9618884315146aa4417908a3e1a208c8451f010fe601f93ae87ef1e8c08743ef880e261a1e7c22f26c50eee1ce8d5c86831e0c1a043b9908a279a1d8c2570d590ebe1cb9598870752a45c4437d84b6097c913436d81e64e2a15aca19056a2b121aacacd034a2912184c05706160c344f542f39e1257ba16ed4bf26ee27f215ac397073228ba103c26104ba0ed462c41838d120a920aac25b0042097c00a8c2c80af015c15a956903060554267820714050b161d3838a82ab055412e825f27aa2bfa15ac057040e2ca4ab48182840f097412f93d482ef57c47bb8176839b2b5400b8b1c8307015c0aa81cd030627f20e6c05702aa13642688afa830713344f7417793f2005c4f2415581fa1bb415a408f811e4d9208fc77702ed015e02b8aa281c318342ff86c504b6097c9f68d8880af015c2698aa680af001452e80e1152a184412d85ff0c1a181c12f811f1b464fb40f88aa30482131c54c816d08ae015c55783f5002e1ae42da92a724ca2a441638154823f29740708a95023e0c5ca7089da823f001452e80e1152a18442ff860d0c0e060c1fa8aa310a6135426389db153205b422b80571476005c063811e8307297412d825f1b1105563e4951e81c329740e68a1501c22aac1f683eb155e28ec117815512c24d7c551415581c22aac1f68aaf1082060c54887c907d628ec1db8207151a073450a839b02aa096c48089832a461fa416782cb246d0386aea89db04b609740708aa7040e2a3413085ff0042183400a82c507da0fac55786c31476033c35a80bf22be0dcc8c342c584b609740708aa72baa0f0c2ff80210c1a097c00a83ed07d62abc36180cf14d5081e1d2826104ba04a61c6838b104a04a20e6c26104ba07341d78a8c839b0f141dc83eb1476060c54883ed155e1f24555824b1c1a2a9c424815504b617fc306825d14ba1b0c35a87e9134e23fcaec81cd244a0dcc92741cd9556092c1dc8e0d154e21240aa818315220fb455787c914ba1ad43f489a711fe17fc30686c307d6073452e81831522097451d95d92a460dcc163927a839b097c95082c7259105560aa83eb147505560aa83ed155d06fe1e7837c82ab060c548825b04ba05540e68a15045e081c09d8a5d058a517c45189af037e038455342c58b722a8a103c7350776098412d836e839b0f140aa41bf90862cb20aac73504c2096c555873f153a06fc50a815507720dba0dfc5c1045e2aac420818315221f240d2826104b60edc1b7813b14ba1ae43f6418387c20f8c52e825b04be368c1fa8d88802f06fc00b411f954628ec54885b71315034615786d1295a1c0a041c7a70f6220f2016c1ed015e53a2013c6290c364902011d03925ca1214969401d8b4e16fc2d98e42802f098412f87dd07b9002e2cb85910fa61752002c00b003a136400289d9140a1334537400b800a183c2fe860b0c0a)))) (q (q (ReplayFast.packedGroup 6 0x69c00081470a7614fc2298f131e923c9c790805f0c4a54920a3c185028e016c148822910720c1c1ad8835044a0e440fc837b05ba143c0d380010a76149c18a81d30d1214e47fc8fed0246071e312907c828f016c148822910720c1c1ad8835044a0e440fc837b05ba0214805856f03a61a2429c405b85ba143c04281a70002241c220805b0f3214ec293837c80b71104042883506b620a43df890706f60b742878225064e06140178331069e0e3c8138c3102420dcc0a3805b111621e40e3433186b611041938185005e241c30c942f2a6a016a193c90701ba021413882dd0a1e3acc30c841f00b6106c74183271d0e096438c8ff50cca263437886fd12d63f6c7564327920e0214759861901ba0b74287832706621c5c7fa8439a70e263a20fc907010a3acc30c80dd088220d41ad88290f7e07e4138837b05ba143c112827304aa0e440e983cd0662107c38b8ff50cca26344b5868d0d5e596c75643cd8e320dcc82c93911fe907e61ad81f886fb3acc83790c1024640821bdc2dd06b6069c000853f28750b761ad82250bc6085c18a82dd033e15da16ec315034e00042f082dd28690c561ad8085106a20a417ac68b0f7d0b760a885cc810b0c54042890706b60b72042c1a7000214f41ad8661088229fc19481a700020214b2e902a810b0d6c3308a7f08820ca417a81a7000214c4042967720ad02163308441024606140e8802f034e00042f0808510f622340a181c128a50bd61ad8661088229fc19481a705ea0002194c217044a067c06e81a7000214c42f1803d0c360c541bd8e9f0a320ca42bb437b807a085c112819f01ba178c0e885770f1a50a44bd887d123e02144dc81850a3240da0a4c123124222445f2814886f3069c7d6800086eb014c7c843558c4a3aa2198c5e30bc23a1c7f08e9e861300c4ae293ff06110cae9e5830886531e34aa6842e862b069c29e8000861300c402e808485eb5974748423d834e08f400042f197462ecc0478bb0847b14f411e42dd847a069cb37800085b724641cd8c4e858b041476a427984f200f40198e7084f33c840178e9084a30dcc25a42418e2e1c647ba90cf1eb1039e0738e0e847b089410b87b5286a117c0cf4233979616c45ee4205876e38320fcc829042e4fba0e6c6090bf61b120d4c8030d8d069e0d38487035207320d6ce15099238e20d4c459034e121c0d441a79faa069a0d4c1cd08b606a42508ee72a8a06b434e8fd104ae1a3448380dd1d3611342a085430a5241d48558979212a106c30c8717005e25b4492897710f23d920d6c1ad035207de31a86c4835b06b486141d180ba017c02d41ad890e17942f081ad08f611640e6c49920a106b624381ad0d36126482888391052116438841cb801e41120dfc7170e32415c8679010835b069c0d4c49f090e42920d3c5e10bca4ff424f84a11df505de11c83af1dc6058c13986612d8a06ba0aad6ab0502469c137827103f6174c36a410b8eee5b2a073c4cf09a238b2071c75d0e9e1512070d2ef0d0e5ce42df40df83ca1ee2062c4392c41005e314803f0a2e09e200ac05701c2005c50683ed07ce0fc44f589e513a6275c11981a50612005448289132966544200ac01701c228341f389e504c20974451894f018a0054194812713be19a4259820713ea273cae68a08818b005c0708a0d13ae0fb4184805707ce2794157826104be4a1a00ac251002e038450689d707e2274c12f825b04c226f40108015019e0fb44f5823300ae0f9c4f282af034a037c07380e302160554062886f11de231443188b304ba05dc0d38fa104d617b419881a91b160dcc93841a9802e038450683ed13ae0c2402b83e713ca0abc12f88032529069e00b80e1141a0fb44eb830900ae0f9c4f282af06f905de12d825d04be1aac16c9221091e0dcc3f2827e82ab45348b181cb027600ec090913110c645bc45981f88217015c06f80e301ce081400b80e1141a0fb44eb830907e2274c1f389e5034a0abc4f582330042005406789bd04b6094412f839506be0e9c20489df121a06fc46783290656042c8a681d1039645c416f803b10d64e52085c01701c228344eb83f1018e274a06fc01701c228341f689d706120fc44e983e713ca069402b82af13d608cc1fe824101be0e541de83a70812273c4ef890b02c6235c106881f05e9037e00b80e1141a0fc44e983e713ca06941f689d70612090402b82af13d608cc1fe826104ba097c06f89df021649b47df929706f20832085c05707fa097412f810b041a0dec1ba926e8217097412f8f8f06e63f0a06fc01701c228341f889d307ce27940d283ed13ae0c2412089eb0466015c1fe826104ba19a41c589f502be1774106401781c205dc02b80df0ec2008400a801707da0f9c1f880cf021605540d38a3714820abc0d493771216235ca098a5310ae030c80d86ab274106a61f88853149d069e0d386110bfe183430384d52e55069e00b83e7034e135456a41a7817e038400b83f100420054067817700ae097c0fb4155821605dc02b80df07fa098412e825f02aa0d545228acd017e0abc1208ec722c6456c106837b02be0b14559410b847a08c4522401781c2005c11e823115de0fac52c401781c22a240bb85ff0c1a042c56d801707ca0f7c3b58b2514b2069c54480bf15de015c06f81ad26f201ec0e68913114606a20e6c25b04ba) (q (ReplayFast.packedGroup 6 0xe645c044758182164a22bc215044e045a15ac2b515d628741cd8ab2888310ec2c74131826205ea21ccc3b185e14d220fcde3072e368219cc33925bd107691f928f059e4bca200c6271f5d06ee21d8594836f06ec0db802887b718acae343a983a2567a1d1d17709164b3a1c8c2710d910df632792e9090a4b5a1bdc2132a0d052e0a58153084d0de623a87d909fe131219fc3a923810cc631a86f8865701dc0398084865314cc81a43278c32221a18ac087074623ec43d430987b602120e1c4c903850bd6312948685e7148c4b3941703550b7616e82f3242614748ff42f38a22144c90342dd99ce486207ec0fd284d0b6e4258f9d274624ca0dec7c903790b161d3864a84f311fc23e86a30b25020e31585a726450006000808284db000449a42418002100211ec0010f55064e00081928457000419f422980021622112c001152d085e000872883f300049e641ed800244e20ebc001282907460008e0a837f000477041a780021caa0ccc0012b1905fe00085d882930004ad0406b800201aa0a3c00103ad051600089b68247000493141138002168a06ec00127250286000883c810b0004115406390825c5202dc0af08ae3b7201cc61908721d2200bc5432ced00361e983350aad0006050800100b600e2000c0a100c600340d38001010a005c75c84e100b61e34483844101ba31f475f4085810a028409184410225048e006829d02250286031803d034e00042f080a10936016c483861b093a10bc24290530a1e148c2e5909f214a200485540a1923625dc050411380c6121424d85e10bca3e147e58f6e8143018c00685e50132117c48380dd0c362324333408591e2018e031845b001902069dc959480c7020400684552092018c82884af0bca3fb405080851c31028600684552092018c82884af0102179426a84d301322f12042c70108be241a040c00d107220a4aa340639faa427c83484a31db5016e22f800d801a0c2200bc50f05b900360068063072a069c00085e10102173400b845903de05fa00bc081001a018c02d8031072a02846c288bb10fa005c089817d1d320212089c829106a048a00bc06300b623c42f081a7000202042e587df001a0e544148835002e148c089817d02470bd4a1a41139b0a22ec43e86290062069c00081491d323c2cb3581451e4d02862f081a7000202042e587df001a018c02d80310bc641bc0df862704d622ec45c887d13021d1c3c687990aee241c0be84531d324122040c00d00c6016c0d380010a1e14fc29d88f11e4241bc0c2805b0a1e23c40d380010c4e57940a4800903a2017cb0e8907289e113c2a48f26802f1c5c00b400d834e0004b3781a7000259740d3800100b6178400688f10a1e3bda006c05b00c60e54790823d030a003202dc05b1cee018c1ca81a7000208a411282170bca0204050813b030a067c091844d0a76582c9d38f691d7e044c9e38f6e82471e347b18279120e1ed47c582410cad0286040878d00b639dc78381470142241c3da84591f163d8c120851718c1020602d8123120e066478384591ec6127404041998246241c02d8e7700c60e540d38001044a178c10b813b030a067c11e85771f1614ec2938f6319e63dd2091c05b1cee018c1ca81a7000208942f182170142067c7838577030a14ec13c40a180b6198409d803901030b1475f406380b602040508f6308b2241c2268f6903da3afc73b83151f0a018c7aa40a183da016c040849d1d7d0206050849d03da020418480a102463ae482988f08247069c000966b1e5a0664af18eeb1e021e3428b871718c1028618480310102069c00080a10246241c4bc80dd03320b6caf141238f7a11640fc8f2081430c24018825303da016c0d380010bc217941368fcb062a3b6c828841d01420c9c29e852720de415c31381230652241c0e882f2865317942f08fcb20a21074229904900be58bc624432783da016c1bc826c862b069cb2f800084db069c00085e1062a143c29e853b0a4e3b6c834906f2806415c13681bf024622e4797898112ad0c560d393ab00010c260d3800106123a4429d93a71d360de42448eac861307b4735849109523a6c7ea8eac85bb069ca94800085b71e347d242c5834e3b240004279834e00047b1861b19723dd429890cf1f160d547ac41f9834e598400041ed834e000411482170232497a0a3c1a700023dd4b358f06810b42448378629029102060408e8b00b63d74042902b028e0214815813b047a410c29188f0828f04ec483832911e2143c0bf4085834e000422c844d2c16241c8188ed5020a367a040c05b1eba3a2c01881a70002178c78d853f010a15dc0be814720560204821800d08a640c474c8879116a36120a4c03119c90036483800d065657ba0a3cf1b034e000429f84592a5200e476a4081834e0004b3590370e2e14fc01885e10a2e06ac00b830912421f7c853887f0b9e017c0f682c5010102160d380011e3659ac81b80310f1a02143da8459208640ac38b8ca2810b00c448380dd1f49016e02d82dd034e149c000405b86b6016c81b81a700021784042835b00b6410c16e850f0e2e14ec81586250a7e09e40d5891d13021d2c3ef81491e35016e02d8291028e39ec0428eb305ba143c0d380010a76149c29f845304f23a4474f8e711d2e048c38b86250356512416d8656828f016c16e850f010a) (ReplayFast.packedGroup 6 0x19e460a84ea90e30edc0c844ff89fe0c0a3d9c43b01821652308cb61190d066e1618609068906460c882a30502066c09d8bc11fce1844252809b0efa1154ac887150e02220c3e94191877e06422f2c4d30f65066e2528611013606440cd85e503ca0a8c1418281008210142b587a995e2034c0bd82248bcb0b9402b84eb8eb2206a0cdc4a50c220104149965283231844252813b05ca015c20288170bca3f9c8ab87a905462f04140828305f21ddc3cc809109d6583c0c8819b010a0f5c0d883f32856201425547b389aa3b023d4c13b0bca3f9c3088701094a026c3be82932ad6205cb55886f2d3917960ea8611094a1792308c2ab077e129440b82a502761ea44388fe7050209cc15583bd0efa178430847a985560efc15282ab094a07547628817072a0a0413983bd0efa178406a83e507e216243d447ad97760c6c70347a988c2559ca368567107a2f3a3abd5b911e626646bf861124a11c56653831910f5129604c84a48b4b37047018df91bd21694a6d937b2af1193e99282d524991296a7b82e500ae1d6425281148abf1ea43d980a0894b3b14252804d0c9d13e67198cbf1c5a0d24713442198da108472444a585560d7c09d863f077a0d1c1ae83bf1d8a0e54152828305020a1417280570f5a00a423080cd0056530c216863f0eae530c1398101080a0b943e284a50cc6559c1b68577078e50fc769850f0e2a15e49f484f90b32157c16a826b11e222cc902934b24524c1c47483328abf543c2af926b0936496a2afc55f248e494c3c8894321a9157ea1281ab1242239c19193e3084231b2252d46d0e26157c2ac800b014221843ef84a505aa226c44988f1081e4cfa449c89305b9226e9a59357091a4d82449c5230a424d0a3d6c46129861f1468581390ab251b42bb836d09fa50fa325c345003e59b209dc13b08b6192a3a0c6c10605061e34e85448277192c3a0813b0f5a0a8c140828505ca015c2f6809b011a02642b788932b8630541f683df04260c1434e80e3030d224e3be86c707e20f9c2b584552b22093c44684e72d0a1f4c26a8ca6911b101417c88732cda0214443c01f02f5220e18b88d88b4f0be41728057080a0adc1f2800d0052093c06e836e8277220c325807b0132023404d874105460a1414096c10275063691782c922a9061eb14966d0bf6007c13b96c6827707541728057080a1df43bb84e70d3a0be42d38273102e178444295b911e6266447b88990ee2058c0ea818d179e04ec1b7800d2cda584c00f854f0452201c430413b827605645af8186831b5d040c68b5f046e0fc45dd4885972e0c6c6ca488383aa192c149830312521b0243dc31b176921e629091988e83192c04c809305ca015c43c83bf0bda1d0243cc64b0126026433cc1d50e81192e33c82ab077e192a3ddc2e500ae101434e82fb0f1d192e152828104e60aac32583b7077a205c3be87bb295229842f0c317063217823ddc6351e1919e615583b70cf1069e05083dd034e1e2a3d6c4050f5a1eec13689372e3e02820ccc19903c207642f1487387ae02d4b36486f862e0c640bb8b9c907b20f418d8dff2dda381a41ecbbb2dda2ed233cc2ab0cf20d7402a8347054a0a14230883d108f086c11084271afa01d241ec2ab077e07541de8847054a0a041428405060a21ac0e6824f08c221bc3f987fd107a0282437c8611f2a0f5c1ec808501421fdc3c5486b87e21b1a423c1150cf319e42d1884290831fcc3fe80a08cf319e44208843a1c61b1a420cec5298624a4b36483d8abe1e2a0cfc39b1885052e10982210296067a41cc0d92e9120d610a8227023103fe05880fe905320ac41d870a8e3f1c7c29c481f8d921f3c2a2481d90b6038c40ac6cd0f7d06560c781950109203e312805d0a465492033c7990c32019a3fbc56108c11fb66c18c911aa6105c6bd446f834a11ba3f5cb6917522f7c5f383b9171d1f9e5b48ba917be105c5f347d980964f6a3e9cb9d072e2eda3e6d42b1d991dce5ae80e103aa1c74388839d073620941c687728f9702dc76e47ab90a23d3a375c5ed06061e741f386c08bdb1bac2f647a3a9a65602397c66b0e5d1dce3b98b528f4336641cd8c468f3f0424879879921ed1e7631b96288f1f044c361477d8efa0c64a19477d968e0c6c622477788720c6c5a94773861a35021c4c273009e069c1c4826d0a891db694d8487253919ee2e885d5087619ea38fc43906321c7a005c5670ab2002c2e6476b830a2fda38fc4c5061e1c7a3b0c273009e02142be81ec8eb319e43764749a26e061490d47478e1a14e439484388e574cc4995852123f51ca618c830f265a357c38fc39b1a811bb60ea97390ba51b2e41688230f7d1abe02686e30cfb3b1432746698aea1e2a332cde9098e376a327c0d32176035a325c92303ed051e056814729d118463808109176d181e2ac946c8bdb20cc413867903aa1a5cba486d90f7d1796762908a8b4f101431986ed0b4e1b0a0bfc323075e09f20a3c0ad028e077c03b817e8bc705ec04245e1875e2e722eec6330cf9176631a86c882271b3408945a78fee07e22d1c9230d89162602680d28aaf1a249bf45358132232a299c30b175914c62b5844a8a2701743248e9c8a2318ac78644ff808242ca272c19103360212270c1230515134611280d2898b357c1878e04825b04b401444b38e3e377a247cb7316de))) (q (ReplayFast.packedGroup 6 0x109c09c837b108e15dc2a88501003a0b2416b92ab25464ab488992a10c32031200ec5cf026a007406382cb22d61dac87441358f0e1cac27c4133908e1182062c799018902d6182837b016902fe3ed8544816b0c1410d822102720c0c13994c305ca015c20285e10ad615bc05a83f3107a03ac089944b0b42085c80f86a8816b0d0c1ee87dd0a09023e04783eb011e0edc05a9353011e02d4a7d8823104a092c1ef83b7027609bc1b482e500ae09c41a7828f050a0a0c30982bb0a8a1ccc6dc80be823f2ef42668bcc817f559c4b840b5811e0f7ca1583b729ee04ec13787b9094a02d427582a8816b0a1409d828f011e0f7ca1583b729ee09bc3dc836907da09c41b3955f080e12941728057016a047c294853b088202fa063d1af22921dac87a40bf889a04cc09a82d7017e031c0618b3d07362d6a09ac7570236333424491a282674cb409982d701861f9a099d193231a124c8c7411f816a59dc09d40bf817e44dc08387e6817f040c3f38749062902d6141813b011e0f7ca1583b706d20fb4138834f06ce0b9402b80b52b8621749fc820f04221efc366877905761ab409c856f105a359428240b585f20a0c142813b011e0f7ca1594f704de1ee41b482e500ae09c437683ed069e0d9caaf84a5080a02fc00f82bb016a151408f82e500ae15dc3c084ab0b9e10ecb86411f823e19ec2a7411f842e13d420985e2817f0be414182850276023c1ef942b29ee09bc3dc82e500ae09c437683ed069e0d9caaf84a5080a4f4c35682c30c1202fc25595ad0ba102fe0998135010a04e4209858b0141023e252813b05ca015c13886ed023e0f9c1f8942b011e0a3c34087a309d5023e08f82e500ae04ec1ad815504e21bb413784a5055209cc14282f90b421e3c25d857102760d6c252827104de0b9402b86ed02aa047c154827305f20a142d0878f09760fc43dc83e728561014047948f09561ffc05082170ab619a2047c78f179e04ec1ad84a504e209bc17280570dda055408f82a904e60a0c17c82850b4212ec1f887b907ce0da4ad685750ada1c5440b86791afe023c24b82f1062e0c6c05f8cae85e30bc418c875e85e30bc444244978f3e125c37f8b692b7a2f6a047d32d27c6023a3e9c5190a4646aa25dc3f106d20d6c1b384050fa612ea41ec8550bc11f4e2b785e089771ee45e787d30ffe090c05084bb0ab6085c40dc149286112ee3dc8bcf0efa523c25d408f910a370c6f9808f1bf517863be85e1102d1f4e404872b10aa1dda25dcb65097606143e982d7240a484428b921e8fa745048a5851722851f363ff80a08f1f04ec08f83f104e20b9402b86ed0cfb19f408a4757a36a46848a490f5043e46c233ec26f0e11090e0f4824e81bf0b9402b8ec501be184a0b5c3d703ba0fca08fc2e500ae04ec1ad815506d209c4376826f069e0d9c252811f051e026404d956b2a121b5418387ad044204e40b582430cfa15bc22d85d507ca1f3233ec8170eee599c39f8bcf09f614bca3c936c848707c440d416baad6116c8598870823f0b9402b813b06b6055413886ed04de129420282a904e60a0c17c867d02d616643c787ad048615d42b7877d179e15ac38a887b08ca08ec1f281b103d2524ca15808512c625840bd88f51306007c0a493d31d0a1d5c08f831706321f4a08fc885023e0c6cacb8bb28eaf4f8c44295d7265a37ca121c13b05ca015c13886ed0cfa05ac3c7835b055209cc0aa8817048615c43be85e18eee1d5a121c13b05ca015c13886ed0cfa05ac3c78bcf102e1eb42cc835b05520a0c142827302aa0da413784a5080a218438a85e10baa090c1f2861328560aec2a28217112625844c18063107a1f0474248938e7e51a4b41823f24662eda41ec73f00c63ee46e847ad8f5a0c5c18c8be68bc3205c3be87770bc220f23c7c35b05520be4141828520c61e3c2b785d482d719f409d835b055209bc13884a502d615d42b7811510f60f94a15948f095521ee17c8283050a0da4138834f05ca015c20283f3049e0ae415b83d707b202142a286cd0d5a04cc39948718e2612aa0b5c67d02760d6c15482f905060a1413982e500ae05541b482710dda0d3c1b384a5080a1e3c40b88710eee50f42b6886102d61ab415b83f3048607ca0b5c01f02d64f4c09c80a1042e1e2a438c72b179e15c43be87578bc22214adc88f711321c543ab89328e571cac16b9195227e14848c7478f84e20d3c1b382e500ae10147a78d4520c621841f982b9056e151435682170271047e6e18df3023e37ea33ec13b05ca015c13886ed04de19f22d8c8ab27dd00763c787bb10e200742d847bb8f7621ea27cc70109f1220e87882c9222121ee8e782c9228d21c67178e350b7233023ddcb630f320b248a545b199ae16c4668478fa28a0b248e64787a53e0b248c846eba53a0b248c745eda27e0b248e544a5827612941728057051e0a6437544a5894a0aa414282e500ae17b409d83670c6e10141a7826f0f0e1eec2b7878f060a182434d86990ad6086c1108427027214149de85948f0f04ec137834f094a0aa4140828505ca015c2f683670f0e0c1410d8221084e04e436384050fe61ff405082170b151e1e09d87838c6e3c3233cccab06323322252c35b027506463c387830a8904ee438813b094a0aac0c883df22ae50ac275c45b1d99129643882ab0126064425282e500ae) (q (ReplayFast.packedGroup 6 0x454465407780ee05ae8ef82a480ef00747a1860102d6585c465828b00ee0ea2191c6bd10ae1afc3f9819101410c5606c83f285e30fcc2ea85d10a4e1b5a08bc245022d09f63bf83ab01d5075e42a81d6840b04244994161999a05844b089832af2131c6ee402b9c06131c6f2402588c210dc18f8cb3188e382470187c30b6e37bca49856712c624c46fb401d803a00aca558213040a0092062d1532455009600e870d004a026c00e802b27aa0a0401280c5295603d4a5d940f0526024c06984e716a60c5c26a819e8467147c16e41cf85ba148ca264025803a24bc012419b86ce05261ae82aa804b007401594ab04360b9402b819b07e61adc5a4822127aa01cc07a80250d5a04e4137814b003a0b9402b802b2956066c1f986b701ea084c10d94bb281e04ce06981f30a4e15dc28085ca804b066c1f982e500ae007401594ab0d6e084c10d81cf03e61664155835f22b20efc1ca8b4902964f541408285297652a4099853b041e00940a4420f820e042487382c721d1009601293e3178e1cfc5f141cf803a00aca5580f5297652a42c4964903360fcc0f8801d0dc60aac1af83bf072a0b9402b802b29561adc0a593d50502086ca5d94a90e22118413e883f104615642b38595041e46f45b282c7021200940e2823283370074386819b003a00ac9ea8285295603d410d86e305ca015c04986cf0b920cec1ee414b877a052a0cdc19b003a00ac9ea82852956086c17280570c6e073c284419b803a00ac9ea82852956086c17280570556066c0e782e1868e0f720e7c6990fae15120cdc01d0c6a0aac01593d5050a52aca5d83e506ba0d1c06a813380aa04ca015c02b125e0072067c58d0f0a1512015c01d0dc6547400e870d019e00aa063c00d033500ae00e870d05c200ac049801d0dc6026c04680992d56031c15182851e2a17ec319836f0b4e192a09ac7a11c11031e015809901265aac17088730d560074371809b011a01ec1728057072a0a4c1a383bf2ad64e7436086d504420f9409c813509ee13ec23480c7107e073c18b84d51c0632b43a68df8839f099c09d8b4f2df62f4a09ac87305c20d1c00e802b05264e7411082e500ae024c37186d502721b041ec83e501ea0efc1ca96ab0d3a04d436488af1aca17ec282413585ca015c049801d0dc61b5404d80990a021b8c18f956b0e2220fc0e78149026a0c5c6548de709da37a20e7c2f1062e04ec5a781cf16cd0bc601284d51886380c6568d930dee3802170c405005602641ae82a305f20a04142887301260074371809b011a0dac2d383f303c20664042855d06ba007420282a3050200ac04682f901360a1404986e301320dac2d383f3033215ac0f781592856051c43986ab055a164415d8711107e0ac45a9831709aa1692015c01d125e0074015870c833f364c0cf8e00805700ac067c2711e2900ae00e870d00560fc406782bb8c6a3c52067c02b07ca19c4155835d10e60a9417c83b7077e0ef41af966d0022033c2b3827d88c2559ca3640cfa8e6033a119c025081a242c47f823317b2536c5d34233a7c608cc2cd859f17a100965da8baf172e2ee45a38025177509ae11d8b4684cf2eb42638bb4819f418c20284612ace15dc2ac87f7010a07a4067820f82920c5c3324149979a131c5de40cfa37a0b7416987d310f24672015c01d0e1a0aac01586350d3a0efc396801c805721cc20282a505f20aac1de83b70056093c04282670a1e09ac1ae820f21ca0d7c14182810ace22340bd83c70292153c2cc82ab076e0ef418f835f077e0d1c1ca82a505020a14139801d0dc61bc417280570e22118441f8825086e1ccc37c8615019e09f418b82bb09aa310a15dc3170576253415b8df529e6365a15dc31712c6524c6f88d930212231a15bc94d11ea579c5fc427d86464f8c5a78be102ee2e6a133c2ab00560ef41df83b7054a0be4127826684d71fcc1ec8f9484cf21cc20280850fee15da107c0d500570074a6f802b022905fe10b854e818f0b9402b8405056e0f6401480a1027213dc27e878a80571a7415686710056031a09dcccd27c500ae28783e7078e007435780bd0d560aac1db83bd063e04041af83bf068e0d741ca82a505021b8c37882e5291a159c230872d0e1220fc21b946d0c2a00ac0b685370af2033c191840d121e24344a688cf05c223c413588b3117622e445a893d10fa26044bb817f02761e44984912723d22fbc133813d010d04ee2a9813b17ea318c9188c5e82ff09f49a495fd260904ee0bb95cd1b5a36bc9188c96819f237c47288e111d2247c45a842f04d6496c923907b2495031e338869d07ce007435780bd05560edc1de831f02020d7c1df835d072a0a9414082730de20b9423085d50aee110c2ac871b018e04d40678c5517ee1c1c39c8c5c826b38a46f68e470e7238d2067c5d5019e33349f18de7069232a2067cda5075e1092063d1bd05ba2d946cd95ef117622dc45a887d11c625dc043817f04fa050465096ed1935023e2b3838308c1007609d808f018a0074172805706ce0d3c138826f07d61bb41ad815529860c0c1828273050a0dec2f088470ade523c23040c585ca015c1478759060502d636c866a803b023c252813b05ca015c1b3834f04e209bc376835b06d20554a618303060a0a141098427016a0fb4ae180f5019e086c1108427027204cc294821b0442) (ReplayFast.packedGroup 6 0x1c4c274801d0cc2083c3278a61062e0c649dc88532712068a107c4f7087106e600e868b05a606e40ea801d08a6043c53084c709a6083a1a4c2fb05410c6e2208077030a18420d3c3d307ce0f5419a8861034d0c5e21084b30dfe12bc993430b8f120b1216ac7d70fb61122169c68900390b1e3eb83dc857712148d142b184da1b0a0c6c057061e0632107c30b1ad106e6ac48319061e356a0d9c0cb0365066e5fd8c39184231b41dc8c74831b015c1858ae682c31f74b2a402b898a0d2418584a4803b00ac386801c818b215c385401d862e00ac386801c80ef01dc95082c7249d01de16a9674803b01dc00e853507d60f7c00e819b061900ae01583ed02c201dc0468093013600ac40187fd0336005400e88cb0d7e1af4a71856b0d9a1efc22d839506b60ed438884fd107606340628a63041e0fa412740c5818a1354263849927c62eb20c6c13301a9058601583ed03aa00ac3fe819b003a1c44465413383ca1ea2015c6c705a604cc0cd801d0d8e0754a8e871d09fa01dc04d8b5d01261aac00a8455005605840c6828f0c6e0d3c1c887730d36116c158418d831a139c39a839d09aa10445dd41618a0a13f2015c01d0d8e54740cd807708aa13f404d8b5d04761c4441f82c90d561a9cac588730d3a0aec15f84bd05620f941ce82f10b2a0584015413380ee00740cd86c703aa547404d8b5d011a024c27e871d0e2220ac164801500f60d741a3831b036213e422a84c3097a084c11080f70d361204014813303710c6e00a8f950636093c35388730d3a5c24042938b02be06bc133c4d504cd0c6e0db83dc862f01dc00e83ed0a690b4e42d83a481af089406b419b813201de03b819b0e19083e43988cd2db65c241078019003e0214050817b0aba182a165c019110d06368ac818d0f32139a0cdc07703360fb427540c5818a0b1c1699166841f0f6415f418d831a0b1c169916c833705ac139804f00ee066c42b87f302460c6c00a86bd041e18dc1ad881d0e59066e107826f0c6e0d6c1b4816b03362d241fa831b002a01dc00e80e103aa1c7438884fd104a0e4478a869b059613d423084bd2cee0dd42b8852916ba11cc29985b50b3a00ac18b8bdc8a67220c0c286ea89eb01e47c685fd276610aca36420f80ee0aac1df81d50e4e007418d8077055613f40b583a71f1a0fd4230846905760a2ca9e820f2dca131c29943f58636438c1fa836906b613d433581d489eb007418d807709fa00545a4816b21c60fd4025835b09ea1416b2684bd09f113f6b8c83172dcd13e626a96e50616099a27ac0791f1a4ecca3694e3295e20942fe43f5803a0c6c06a846903ca077427a431b80ee1c3408a831b07e2091403b801d019603340ee846907ea13e41a7835b055209cc3b0804f044203bca118825074b0e9438844f986360fc4122801d03ba11a427ac16b055609cc1d3804f03d913ae42f951d074b4df45d5431b80ee0e9418d847990ae036438843a5822a007403b959f29be0f9c0b58b492b1611a414583a70556012c1c895bb0d320f7218dc3f31f2a136a164c82308f101de03b83eb059213ac03b801d07da0f7c36383a5061b0c6c35c830c874b0e941ef83ff049a3514a1c822b104a59a48ab431bacc60c6c1878b9285af156c2bb42c980ee0fb416484eb02290b2e3dd85ec8593007403b83b705520f7c6b08f8d033613ac18686ab05ae0b2c164913b22d243a430b802f0e6d0c3627a87eb061a1fb227ac31b061e2d645c98b87082e2e32164c2c918f246c2164c2c905ae4aaa1d6c3ad055513ae275965100ed13ae27584ed00ed0d266bd8c911af20d246c044ed809609341ff8d0b044a5722275d64300ed131618c830f09d613146ad83491ab112ae0ea849790c202820e8c12303d901de00e88cb022a00740e882710956096c27682a909ea0a242d08b49276609f402583f101ae02bc465959f01b202f403b8d0b295e470ca36854508c21aa41ba87b309ee1294185849689ef0c6453044f589560fc4acf801d03a209c446580d909da0aa4139804f0516180432e86c501d60eac00e84ed05523e340e8804b01ae02bc465825b11821814add8273095601dca3e84610e8e59dc996876d0a52108416593991aae4caa276c35b03a113ae18c830f191112ae0e8801d11962d240cd835b055209cc02784ab048a032c0ee94f906561ab427693b328da13aa276c01d0336232c0e8835b09560aa40ee8273009e091419580cb0d5a2d247c684eb9a16118409c84bb8a5259da255c01d03a20d6c15482711692232c36383690096096c05e807707e621441ee882d10461f6c3eb87dd0f7e151414488c10c0a00741548273119651f429c871f0e52108409d84a483a30aac1d381d0894b591c26241d1803a0a947c688cb03a20364465810f14c20c2c18c8497972235ea220ca8705aa44120e8c441009a007415583a703362d241528273009e09744658d0b0f8a125c12280cb03a207b401485f71b7204e224bc01d11961f1415583a7077e2d2403b83f307ba1f7400e88cb054a3e340ea810f05560e54530830b063204ec6bd4441803a0a9415583a7081b3e3423043ab8fea1f3215ed63d0426103203bc01d1196045403b801d015a0f9c15e4077803a01dc1d580ad057a104c025922c884b408c2824413874e0aaa03bc01d119601dc08a440dae1218040f643ab803a))))) (q (q (q (ReplayFast.packedGroup 6 0x10dc1fa83e308220adcb24946d0ace15642cb813a856f102c1398395004a198c1f48d15056e258c25c43e9875e0fa2208c9411a2507e620582931a161f1408a81f929bd102e344816a87eb0fd460644098e1a1aac0128fb7011220fc2048d371902572c68144098812345463d84171a01102620484c71a3d10269188b7482d702640b543f5980e304c9188bea87d35d9467f43e39a1e34d40bb8cf8868b0dbc1f3834487c302dc23e43d98196033401443d794ee343a1eacd271a410f066098c0508de2faa1ddc5b518250ee60a6815700510ed6426840a836f52dc35441b1836206da075c67f0ef603aa071c6dd0dbe038c3354123809e048a09dc3b5027634dc6068d351a422d1464043b59a1e344c6038d152dda34221d2c6190a250866a0e91988177086405d857c8633007c05b8318848306c412043a38c661d9a195c36b07410306060865a800b216c37480050c661efa18dc4a1090e12648cb431980d6178a187c00f061e0caa18bc01908950c3eadd8f4e859b460c92282cd25290c368ba849d25790b8624292c085bf1b9c91c42db87e60cd41ee42d989124692167c2cf05b245b20dbc1b707e50b4e2fb86030ecd0b461f9834702c106ee00e81ba852f216c33795e90e161efc36e80e2848f4554168922e84570d3c1ad838e837706ec96b4217803a2282041c249010646fa0b6d2f1258a1e6497a40e1a9f205b412294b6804b085c12d802508ba18dc07042238fe61a643644217804a216c34394e101320aac15283b504e6013c3e28d0b291a0b241d484e0804b538401294bb0132085c12d804b0d1256ec41a8d0b0e1a0ea431b835b169211e41c884690c1200ac4128088842f0264a70802529761a2415582a50f8a342c386847903f309cc02783a908d25a620ddc01d0b0906e600e86908347215c35f808883370e8c24e848522f503e67448086818f186c30b92d6804b007415694df0d5658c443994e1017a562c16f80f128c6234446a88d3129a25944888099018e0a540c983950d5e03c400e93f3125e046485d948d045a20fc2048461004a10dc07c964927025c2c6218e012bce37c207cc01d05e2008a063d4e129be562c04c869d0d120aac497839080573434155401d803a117c00e868b034606e401581d502960c12015c2d3003a031c315868b03aa00ac07c819b052a0c0c3a083e32c51066e01580f9003a1a2c0ea81b9060a084c9f7885905a61b1c06340f985a6066c015c01d0d160754169802b119606e407c83028373031c00e82d30a21069e0c894ea834318ac364417f8a120fca07ac5450b1a05fc2bb40df844608541d0835b2c81031e00e868b018e0ef406383b7003a00ac0d180c7052a55ac14d82d3102e1c543be83a700560074330886f110a0b6c0848bad099a2eda063c0f501be455c06381b90039037e0159651018f037c04d80df01ea031c8ab82d303aa068c202801d0542195417c86830ada15c422c8ecd28560f5c0d381a1032a0dba06fc2d301ea068c00e80f923a1031e07a81d503460b4c015801d0376026c7628fcd080a0a840a5865505020a0c18280df0026031c1b7862d0ae2068443486092e8603520d0c3e7034221840fc41bb81ea07540d182d3005603e427f82a081f300ac13982810bc103d601581a3003a0a4407a80f903aa0c0c0dcc3df2856116476640f987d61f6207ac01d053a0d9c0d181d505220c1c1bd82d30372068c0ea801d05220c1c07c80f504420c0ca84863106ce0d3c35681390cee1164281943f1d9906e60158715102e007414e836703aa0a44183837b0efa03d418193d301f20884a848405002a012c3ec81b9069e0f941f881fb027221a425588610f5a1ddc10b86012dda1e2c9ee8bce83470b4c015937f03370fac015937f07be0fb4186417f83f205fa0c7c2471c19054e0a982a0831b0b841f94077a9b203bc076808306f500ae015819b031e0072015c02b0e1e0934706801d2baa07540cd818d00ee02646a286c707fe0d9c1ef822b22ad066e03b835d005601dc02481eb29ee0d4400e8367049a0ffca1c882501321eac15081531a160e3a0c7c29f022901de03b94e0831b4f5c14b868080ef00ac03b80950782063203bc02b076e01da0b3c6250c52059c93540bf87ba1f5c05f4077803a01dc01595d503aa1a0414b93f280ef0264015870f049a383400e8d0703460a8432a8077019607741f080cd0d8e58943b0831b01e613a203bc1a3005650e441f870f049a383405e80772c4a063c363831a80ef00ac387824d1c1a1b1c01581a3054209347069439104a09341ff801d0f8a342c6378153071e0f4c03b84410c220614274418f8336063c1878c1f184a305c11a95c0834713b4015418f83360c3c5f6402b80565c3c01583bd005602540d18367054209cc02781eb009209240c780d6834700ac04a818d86f651f20a9c65503d9020e0a986128057026408a81a3003a18ac16985a301320c5c00e81a30c560b4c01587bd054209cc041804f19b608f2015c2d3034602f400e862b031a075433b84530f8a043cb2486c7100e06ec1f8802a862f007434582d30346007431586bb10720a7429c866121b220d41b686c70d8a1ff4136876907762982107c18524d1068e04c801d0d16068a0dcc29129a61ab20d1c01d037207543408281052a0a4413994c305a642ec18f84532b22) (q (ReplayFast.packedGroup 6 0x31fa1b1c4ab247247641b192b0895723c42559244830f23c491f408f8c66061c04787668cf3303426a8b3e8cc7198c97a42d185a21742255c8f1095646e232fc79518790be632f82f908c119be15582a3011a048c145466d889a12fa2d5c45f0b1503de07b942688770a4c2bf8fb30cb50b4e1699639087516a62d58ccd19a616a4663459d8b3a56e4aeb8b4c8b3b2f5caeb8b9e861f16745ec85a917c5025604a830e8cd318ec5e684cb1c1d18ee26384d517790c46b6c831104cd078631d81e08b3b16d42ce8bdc85f30e0c32d40ff85f203fa327c6cd0275151e2a39476897312e483b45c98b3a16d471543a98752072a20fc64f083d16ae2db85aa8967252c2e442fd87d212ca0aac3e902a903ee07d953e857b086c15e425f8d420bf2096c2610259061e12f81868ccb00540128a808bb7176c3364005800a1c321c4c2610711068e00e94c0823f068c38640e7804a438a030c06101ce047a32fc67708c2197c1524663a5a6478417992b48cb710341524447888e142a327c39d17f915f62be85e681cf1364073464b88aa186a223d42b01721a9caee84830052111cac8463b8212041c878461b88a60aaa30ac1790e824dfa2d3cb7d1a660c74687457d847615f2231c8110d4d0bf617e97088613169c184846289af135c26984d516fd135e5be84d71a650c9e3cc83268c27067c26a8b528c23474415145b3904a16ca305c45908b60aaa0c8c1910d651706906848b229516ae2e085aa8c071c6435845e58bc2183c9c545c9897a12fc039857e858f116c15241e1a23e04148be419d820a460c8b9917f229e0674af741d988220c0410d82c680d707840ec806a865f1724197925b0c32495a2f1c5e309a613545f343438bc2130a120c411068609022d5c5ab1c850906213830082af055c120450b8a161182264c5e5099117f61d38f8c8bf7373c250849922ed17b6139804e8bd7109c182451581663b72264c5151786132476045e397c6135c72545e181ee1cf20f1c4c301ee118a0edc1e303b602122e4c32f0c4e18749a445bd801e3faa2d9c82d106620dc06745a78d36196a2d2c4630b9a01ba2cbc6a327e1077e06a815703be134221dc43b0b2d168e08192ba8b431ae43a5459f99ba0e6466c459b82c21a9c36b431788560c5a2cacda9072e37b2099c39b073a363200cc0d501a6006409941d183a2380a2c6cc0d1a1e0e5c67c458b8d120aa22afc55f06ed0fbe1f78c9317e20e6c65844818166120205dc38d07160644110869b017516165b98b81073a2cfa184c0b3010904c60988308846308c45a7457d847e08d459e455fa93225f2220c6e308810ba617490ff2641154ea77840a8a7323c4883423384664af229bc3df29ee589229ac60f06d914ce30784bc896f14f42ea426984d212da28ac4d724a9099e1338755176912de25b934309464662289c4c91c1d144616885ce8a171304a3641e58df64bca0eec1e503ba02120b9c17308aa1592284c0250d8d0b7622a8dbe846723c491b408381060b7429082328a0f20dc41587be8a0b007443a45039e7e18242f544ff8c9249da273c8550f7d0ece27383b289fb210485044f98d4a1a842af44f7ab2211fa276c4ed0d4d13d642a881485ff15dc9d982ff1b7d13b6ac8871289d720bc06c818c89b720cc41787330c1d133e2dc8bf2898b4b2c8eb8523257912e63d387b104da3d42259c5d3060d12ae1799234895317546e544a581b2210223ccd2116ee133c68b4147ac7a051a198c3e90661107600e841c8673007419c4155874e0552239c3e90df111c600e880a857b0be415e446f804a20e2179c03d05e50806426820088bb21342834441abea1b5221bc01d27c9108600e946488230fa42d942e3803a0b8a192c01d06490c8600e8320881708d4a0843798dca0de219fc16f067d102601f95c487d355a400a43e38b0e14bc2fc8481003e17ec28543d78126023404c801500510f0635f86bd004a00542a2412384e6048a068c01d01a10ece8eb92bd246e4804965431badde0b6a0bcc01d02f1025666180950b76334a187ccc3012a32f2174c49b090a4c9a15dc85f28b10ade1c797450af901be18d806e846714541199340850f0a1ca5a9180850f128c24e92d68433540c0d78c8a833f11c40cf41d198e20e5c6dd41cf872e36920a2c4a91d9504ee42d87be812b16f42e08e30810751340e7933b05b901be10c941d057500963448025027602547ab82a9004a092409d947d1a1601bc0768082804b1a2423c802481c31a1c7ab80eb1eae215c41495e90cde1cbc0a286d8804b1a2401280f12ad21c344918fb708d21b24198870d0c6e04ecb6b863a8057303469a839d1a1d0096344830f0e1a1ba415b8273009e09740e8813b09b6009404c8289050e342c1558115005618dc05e804b066e0cd407082c507b20894116840907660ba41ce83d687670f04606430f856e1c34139804f0132342c08a87c508d20ea414542b782765d1a0fccfb70009074609d868501c7216c3888f5701c5033e06780a08277102c139804f027609240378293052a0ecca3e87c50e1a0b2407884e1127607b2037c273009e01bc187413b881609cc027813b10be0934149828d052a0eb4a8a87c50592074209dc40b02760a5423c413b88160e5401283bf05260a341d3829529be04543e282c903f21b8c85d86af08c2) (ReplayFast.packedGroup 6 0xdc01890ea87574ff41f081f28483059c2f682a483b318dc0ec8a850e81076631b8241008a0d6c1a783e70b161e740ec42418c6e090434e83e707210ce61d5833907eb0f9c33843ab809618dc1d58ec50d8e009406943ab8dc65d2219cc04b0c6e30245788a850bd509f619c8c808123024421341d783ae1f3c3e8844904f90e1e04c81668673134c26a8c83004a2d5a189c077004a249a064c339062603221b1cd11067301dc012843519f50c261b9899485bf0f54286814108750b5e01196490bf5080e3268202857312f4261822106110a7e148829d0b15092663592d6830f013438440a181420e1c270416786ba002a05fc01d1a1e5a54699400b822a002c3e2829b052a0efc1db80bf08b2036434083e72c4a0fc403b810108a60a7c61b81670a1e242416b8248817f02fc08a41678a7215ec0c382de817f002c33b8683068e0edc14d80250d8e11640b382b908a602fc0e081f11b960d8a05fc7c5004a1b1c1f98da3017e13b41be42b98016114c0bc829f821e0ae20f2c6c50d3614d207ac70103c9002e005835b054a17f468587c5022a0e9c01283a90afe0a2c27e810f0c024fc47a180f5020200742388339042e152c6cf8489247903d615283a70bfa15fc08780250385002e07a835b054a0a0c14290bb0f8a04541f483b7077e0e9c46084eb009a0a7c1f380d90756559ca61871310d218243c5800b08c10a7e012859921760e5436385d50a1e0a7c11882f902361bec9f18b991a210a7e01286c700ee007414f83f51a2234e464182ed1a6503d608a80250b3a03d22a5c54b248503d61ad82a505060a1485d811507d20edc1df88c109d6013431f80f507ce0364ab394c30e2610b601182b9804a00740e140f5822a10b485d87c507d201dc01283f3031a218415c82fb01e9169629d84608b3b167436344fd8afe0a2c32e84fc8b3b0f9c06c8671298513aeadd83d900521c2405684ea8a97448c6cf92de885b20bc21694c28a5b1c04726443b803a10ec63d43a5805e0e92223c025088d14462ae881a8a1b007403b80251685088e66d86c7039a1b1411188410d36156c28644ff805e50ba268c41b00be219a101c2e700d2080a255c61f0c2e4be223cc64904fd0f5600e83d4888f00740bc8d091a461a041898ce0877738442638e2c81030204ac340978b9a16941344077812e01da0a9c153055509266e584eb077501de12483bd1a0e01da21dcc7719050f566768d2282cf059ca0143bb875614421a1c5b919290cbe8169040816f02dc23f42d184e6013c9b9943d03d90b3e2dd83d4848f35ac66742378c4a21b20e2c731048e0b3c39841c383865ae2047c1c5011d03f60e280fd046e2ed214fd50f11e2227a118d2d711e2490a0bdc22102721782098c22f046103f60e2808f188501d624c92d680c3009c03a856b0ace42dc03a856700aa115407e802705320a4c14f83b7068e0d7403093bd1b95018603082f105f212b436387df100e05ec24c92cd24ea4ac4034860281fb01540138293076e24a430a402780aa0a7c14c80fd004e0a4c03a86f10aa211540984027804e48e430e92d482630cbc1688d85116622d4432897702624b749e8927885a30b44920432fa59a49d49e8892b12f60ddc96a4311a3ea490207ec055013605e4977832f053e0e9c38888571056547437482c900ea024c1498395002a115407e8343178e0c449ce84410e824f3c10d8af107ca53d42e8806e868726c4a13808b0686084c110850106110c4600e8267062207145be8b6f2c1a2e0a07ec01d0956348407e863a865f159c03a42d1a4760b4491142f9a48223c496a42f1a5b223c492242d18a960dda0cec01d19bd01d61df80750be6015203ac56f00ea0b441db83e707e2201c06a819d0bf50b4603a8055053e1afc35e872d01ce0b0e40385fa80eb1b1c1af80748263199c1bb84fe80eb015414f84550532024c04d807b076e0e9c1a3835d0a1e01d41ca82c3003204c42fd42c3865e143c1ca813106c6070417884ed05a104c600e81790e2220fc33c95a32a0604c468741e781aa079c268426b82f2177c9bf421982f24dfc20280a0830f15ec7794055830e01541f3835b074e005426495670cb6114c34181cd27ce14ca0ced37f2ace13220c3c0550d8d05ee5e7818682b70eec606413189aa2dca047c23f04d501d603288f1093a01fa02ac3bf00aa1afc35e8689002a0e9c1de807506b60a94139804f011e15dc2d98840811f1a24371843a80eb015442b94e30d12159c1ad96ac80ab1a2433f8823104e20ac02a846108d20e9c1de85770fee110c2ac807506b60a9433d8eaf004501d61d38fb708d200741ad82a50cb619ec0478eaf00de077c041847880ab159c3448015074e0154296853f06c2056c0a782a50cb6111c17c4055874e159c2b8850f0d1219fc230882b107e0edc7db8469072a00541ad82a50cb60be413980790a16023c03a869d01720b0c76982190a7204c42a784fb005205ec02a81dd01a9061e0c392d282630f1c00a85990b8a035418f824f00aa04c4014811d033a167229cc539223116762ce8be1176a2e6c1d78b4e8b3b527ca498b9712c623d42ce421987ca00741fa95a30d0a007426a81090432343a342cb6f17020ebc5b9467f9f6e1a2400a846101121c4431b86e30bfa0a922ddcd270b7634da33dd3cf0d362b8423f44ab803a))) (q (ReplayFast.packedGroup 6 0x1c6dc85a5095a09e202ad54500aa0674226920880ab04a402a419d803a04a4b4591c506721b1c00583ed086e2dfa0b7c0bd0b82128c90f81f7025305bc903845902521c320b7c1290936487a094c689243a479c00e8045220600943788129238a0aac0d39209089a009a094c12923ce1a240229103021205ba094c689008a04a4152416f851a47f48f38179003a009437492d12a3a123c2c2816f045504a68ef8045a3ce09ec4ba886508be48740ce920708a248243238099008a47143ea86452296001c257812884f7117c90e819d240e11449048647008a471480b91e6833b117c90e8045238a00fc22a92090c8e0d8a094c36b2419011614780450252118c2e08099216504a614791c9053247f48f38179003a117c90e91d306060b9c04d8099180225641a7837304f633644619133025231644768ce319ba067425a845c86d70104b2643638c8a479a1b0c48527ce4832197c80710ae0cbc07386890e220d1e0bc85fa865f1a2435f8529065e215c01280150c160224388834f14f90cbe42b8025002a0224388834714f90c8e9d9838922650c26392851080674af401992ca85eb36ac1cb8dee84ab14fc13b4251817a0954128836700fd09460f5825100ee0352128c0bd04aa02940328d851176247c45988e903d60dac0248409009e143c70f815d06ba0cbc08e82f5005a094485e42f5807e013c28b83092031095612a836108b20b1e0278273058d095622d804f04e611641544071804a0d8a019c29d222e00cc312841906ce475c29182f512322484448829124e6095402e8ef3020243b4025834f255e04844b3807110c50c7e026964c85a35b54b6f425f897a097c25f42418c423bca111d4e10017002c2a183f1118200940e6822301320b44201831f04820d1218fc3f1004a100cacf9659080a0a2c111809923bd0b4600583f107da01dc18f8025039a18d4362860d03ca02f4355832304c615bc53082d1109a0202191c22301320a9e0b382aa801702f404c82a706ba0d6c1d0800a854f088c04c80252cb20734191856708c23294153863703ca0fc4acf844a8647159c111809908c2097401281cd044651b40f2863728010b460e181a314c1088e04c81150446026441a4223804a0b4404c8167100e0a841b3826f07e256ec460862b08b2088c2a7430580ee00940cf843907de213cade821d1b6a37f41cb8c6885a300940e6862b04ba19542a2869b0a6a201c22c842c849701dc01284e914c20e7404041e5804a07920fbc69b03ed034635a88490da21f24125879301a1092e3e488492bf226144d387030f321fa2104c8010a7a17747db84690d2e51dc000c633040600020f1c1e31f95080e34c881e80fb002403e935c8393148c17a410388d606149e580868163010c0cb8c5080ab0404421402d80aa040405892492576040c98b81c92612041c8c4850509321214988930d005a1a6c4d582088393015495d81090405040e02a81010162492495d8103262a00740e4824b2616041c75d9189007612248f6930d03d60272125c1c900aa4aec08484512251072624d930880ab0724984805522520264049849d090a4624b26930c80ab02c408181c92612409403d82ab02ce015424d931683930724101c45b2251072605892492576040c98a801d2d1610d2081d2bb08be44a408180b1249200743148453261604246b141a78c3a157a0adc77f09cd040e22c9308816302c498b810309464622081c0b1262e0d6c97f8103004a01dc0ad8291051e4aec98a9129003a1bf4607818512b1056e4ac927d02060d6c97f92bb02f21a040ad8185013244a20adc01d00ee143460085370875040e02580b1262e497c0699311015e124c98640b181624624025810322520a7414792bb06724c5493e801d2b164a64173815b004a07220adc01d2c9a4c3434a80a704061154985410392b202c48c4863706b64bfc12d818502064c24aa2805b0ae2056c36381cd07e2035429a84e882b702c48c48103261255142b8895906b64bfc0c280e12622039c238815a820702c48c480e12622012c0d386c7004a593408141a781624624070931100960fc4a5b8103891a4c32070d25f100e1422058c471257603840bc81a701624a641ad92ff06ce2564191912902060dd41bd830526fe2db41f6824b05ce4284168927c86470a74147931524fa076415dc2e703931c0467441a781c202c431b835b25fe11bc95d94c312b202648948185277a143498883eb039209f2070c0b1017a18dc1ad825b01c2069c022828f0175069e95d81790576038401280b10c6e0d6c97f825b204a44a41b3895906460dd40d3833f287a1a6416d42bb81c200941ad92ff25760aec0948959051e0dd489440e1804a0d6c97f80e110be4aec15d817912b20dd4894829d0e210dd6081963a81c3038431b835b04b61a1c327869b261a124424a930906ea4c42070c02501624a641ad92ff091e168c894828f257649f417381d90b3e0672058c69d07221e0c01284e10162007c1ad92ff08e209bc1f3952108da110495d83ed01c20a3c24781032251138634e8c9d2cda23341ad92ff08e21a7431b825b004a4aec0ec828f050a0a041489129103a040c1ef848e88e3007495d443b85ce4a6221ac44d2615109e14c8166853f1784a65429b85360a7a1f0c8090ce60f82042c51101090f863658808806f) (q (ReplayFast.packedGroup 6 0x11c12c85ef25664adc07e9114808f011c07c91232236449488a84ab1d4a106c8414047a5ee4be402391e325ba4adc25590590836049207cc0f90956186497d40f981fa4b7c95f91db0df6061407c40fd81fa4b2497d91e5030a1e6427f40fd8df63fc4b508975005e23a4003938d23a902967a1811d0149037e004836905220d6c08e821304360af40f68f8d0c0219041b3834f014b029489191212236449488a910f09561a4c20d8ea504b2420a053c52300b2071c96440a5a7e2029497391e325ba4a44053802f04ae1342052c0a50df64b2497d91e5043e4b7a052c0df014a432206fd2fb23ca4b7c30c8012814b12ac7f880f912ea061443291dd1846476a03fc03f06d200fc086806508b200fc086835b00ca0074019807f06ce00fa03fc10d00fe00fc1ad825b009618140fd821b044203b406d801d0272029406884fb0a4e57240798213017a0c141d5837c81a301dc2bb40c9819204cc61483990e0d03262ca8c5a814b086c1108139003a03cc01285670a0202946e580c91c2638cc2668e2e819300740528dcb000603c403b8025017a03240cf83051afe0874ade83f101fa198a064c01d00ee0094387820b07be0e6c6c38da71a8603446d540a5817a07c42e7870f060901fe1a7803e80cb002421382a8807f0024086803f05420d7c0b3403f80ca00fc07882950d4e0074305837c80cb00fc08680650549019e311861d25ed019620982bc809f113496f403f821a085c00e80f301da04041a6803f009e06ec1be849b093211f492191e5083a18a42c392ed0a32083c77981b900ba0a5493d404f88b200fe004810d05560d7c1534039883e197c6294009844e0854aa48009107620ac20283ff29fa4dfa004c0391fca0d6c01f82c7001100e601c9001007f11640044039807e3f8c1a9803f1fc60d44788962d1fee013c32490090f321c5c28d8038807f013c032803f00ce4022032c04f0cc20e54a9a403fac1e00260278065007e01fc0648fe5028a029476580091fc60944788820d06d24022064c07f00ca0d6c064849d1d95032605e81c480ff01fc05e825107420d6c01f8661106220ac41b83ff01923a4c10c40c9804a01fc05e82510742585c00e803f0cc2013c20280c905763f0203fc831105620dc1ff807f08ae0862064c3ff080a143403b801d009e100c11781d30192141c66e835705ce3ef203fc03f0cc23a4a01fc0df00fe00fc20283ff04fe0e8405e84570aad09fe01f80df106220ac41b83ff053a0a6c41a8218845f0ffc202850d003a013c2018373019233c206fc07f007e0194788803d028a3b2c05283a12c2e3f8c1b4835b1f76402414e80df1fca18942919475186639fa0a2c49d00c901fe01f825100fe3b2c0a290050d12019425384911ff63fcc40383da828b019401f807f04a2051203fc25108ae20c4415883707fe0864027827306ba16aa01fc03f00fe0d9c7be407f807e013c1398263072500fe800801d00ca3cec01f8f7d00fe480486d407f807e013c139835f054500fe800801d009e09cc20183ff06b640f415483690a0e026c0e94009809e192403280a5065601fc1d0803f132209444598efd1d9e22fc1b98008841b148c1e641c584a20e820d5c55904c906963cc8dc680b3187c38c802f0356072432b87e30fc2246402c891a81cb00f429181aa8147012cad7405985e60d5411788e920f6069482c871902420964291803d083203941e8869312d601640e286430845016602c80a310c503963b883fb02c6048412c803d0832240c482890111ea266c10688211fbe3e7407286430de61a3c17786da846f04140849182840f1c64a4541c589de26847ce41ab846e06aa093c02505bd011e97c8719256d004e01796a080132654004827e8023128c00891552cee14ec24f91ac8023081c24f91ad008e46a41f1852f291e00440098502808f049c8a3849f235a07148d98569008e43cc311844d233e017c73e835f2321071609391470076127c8d6862304c6081c35582d90a3615e476981c5132e22ec45c8339111e26049d88e671149049e24f91ad040e15342a49495236617dc2fc83e323520d448c2812703de11348cf845b06ba43cc8c8803100be57944ca88eb02fa0dc48ae85c70b7a13dc14541c38386009416840b38166178423f43399172260438b93950a7646b2181c0ad278509ee0c28142840f09ec10342d98c3e1c5c28d8275128a24f445e898d0b42265a13dc489093e4d443cb827b0a76580cb3b809921360a9a13dc489093e497c9a8420789460b620efc20704f504c612881de81fb16bc2e4408f811e03f207fc235026101ce03980fe82df00940b7415788520df20a8c15102ad06ce12281b2851b21142ed427b8efe0b1204fd31d004a005442b88090ea2027a013c6dd004a176401342478c561a6c34486c484570eec2698512833b091c26984c7196d05bea7083f50d8d04a63b2800a808b18d41e54007808a487c003849b240d01160228007240e04a41b04045808a06740b782aa833b3d141c3800700c105be31b8007240e04a436386c50d36483424688072431001e22c800680ab4fa43694007800e116c8814007a3ce042490e816f2296015490f800702521bf400e8b7e800f48740b7914b00aa487c37e8617009a007403d87c5089a4824933968b06ee12248e28975241a18f443280af291e) (ReplayFast.packedGroup 6 0x63c01280050c2503161ca818f000a03140128612818b03140ac839506b20014bb140c58d121c3406283530d120e5401280150dd20e3c0fd8e54818b0e5434483690556009402080d30d1207c400283f1015e1c3401286331f6e1b243b3842b018a007416840c58a82008a002c3f1018a3edc3448025002a0e5400241bb8d6e11ca062c689004a00541ca8296813f1a2419780c50f6e027a088c689065e04420dac54710023eda0d0c16f2985062e1978fb6826f43bc083911c807700ec20088bb111e22cc49e840f04ea16b49d8412fa0665cf202cc025002a16fa001c00300b104b68f2851f25e501d6096807525e504b624d849f25a5030609682b6816f21541f040b3a8f60182045c01d05990216045802503160dac05b801508aa078c04281b5016654f423b84c304260ee40f940b383160094045836b008a070c00e85fa810b00940c5808b0d36068405b80152a3a026c127808d0d36024c06083f3013611542768fb7025e1f740b0831b2bba04dc1eb80b30416159c042408b83161a6c01281a1016e005445881bb08aa13b4045951d0136024c1f982db04860f7419d83d70166082c2b385d48117062c22a869b004a011403086c90c6e068423480b703d204bc2c385c50dd24b4422a809b0c22022c17f867a83771a6c0d082c883171a6c36481a1004a047205bc69b004a1b84382847b18361c4c05b93f10a2a062c2c38045021a1b2431b811d0e0a0094030866b02f21b840dd820103df07bc12a420192120be417881ed0f320eca0f6c025178d062e34d86e127e201141a3412f83da3f2a086c633025d037e59f810d0316258c06f83ed1705037e20580de831704343b8839b02c6212c44b88f51336569c1bf8f9d00f609cc33083b7055104363b8839b02c6212c11d8b73043a086410f889711ea266c086818b221a0dfc1008f9d00ba00bc38c85210c321d2cafd8992843f2dcc11d890f1a3108761cd821d0bea2dea10ec39b04761dc45ff8b77043a000c3b8839b02c60fec425823b0f82245ca818ee311020ebc487890b112e25bc0c586f507490876918827d0b8a06d42c98ec309ba2de4ae6948312a108661cd93e2842f2df403b8c0c841f14ac13241cf838e0fca0d5c52b035506ce2a085628017002caa24133838a1b1a089c4592201044698e93c0819312bc10740a7807e046202bc21700ae087405380c9003a05e4a61816f080e111c1408cf500ee08941398c0b004a348c6908fa71a4a1a2c1df932c81930d7c06440ef8366418a064c099019203c4080911702220c04077927302de59dc02e92c904824af2088c09901925cc414884590465032604c80c902260442064c219072a101c03b80c90e9e1d743ad813301f9044e1ca8077048a268c20381cf019252fc3ad821e814f538410b821d022601dc012809902ce089c1398281014e00740bc8d23181634841128cf529863e9c0b78d250d164cb210fc913043e5272053c11300ee2e5401280a7045652a41e99566814f01dc0b38113044e0a04001822929521304ab3816f1e9a08bc95792cb23ae445c95e8121014d08be0e783e7043e5102114c0250455089e0b380f10602028c077422599ea0e5c6054113813242ea05ac0b5022503be078868101de0c0210fc407043e0e5c1a182f4843f133c62e41cf839e315a10ec0251ae2134c6b74217842e0094a7b8d71076e33841f5870f191a35bc6b983df0d6a105c6a7421981e20a048d383a702aa1a0418082fd013218c41a44217804a37ac2698de8842b0d7c0b3420f9cae017c7874031abde00c431c4007800e1e648f1400980120c22106c0092d69082e004831884130024153406b801201aa0fdc00904110006004800082cf00240b341ed80120ae2050c0090141054e004815283cf00240f34019801200620eec00909710546004815083b700240ed41b3801206ca0ecc00909f1071e00481dc838b002442041bf80121292067c009019d035e00480d6833300240cc4195801206520ddc00909c9044e0048112837300241d441938012064a0d7c009045106060048224828b00246374139801206fa06ec00901b90216004808482675cc43da80090d121fec3908723202602b41b4886905820d241ef8496824b0a3c0ec411d8c6e18d403082aa821b08e42eb40fd8ba6530a07cd123030a4792079c009047903be04c834881db1d4c3b1854481230c1c0fd809081bf0fac13e40db8e1a1322052c0090c561ebc3d2867504da1b64158407fab221a9c12f406d81321144030404786b60d9c12d804b0c0a086c110834f027212ec02580ed2b9208841a7804705220e2c1b38369007e04340788453052201dc036807f0cc2143401280db014a44bc895910b0dfe17a468881af1a7102960128101014a49fc98c91ef264200bc0c086ff09e634447718d38814b126c99891fb101e4a0203fc07713c601b606d81d2808f04341548047021a03c4206404784b6012c30280ef021a03cc07681fb05120c2c036403f820203c4079810d003a00fc12d804b0c0a01fc06f80ed008e0c2ca36404781da0d34110810101e203cc086801d007e096c025860500fe037c1ad8291066e0acc1b88369008e029489086472235029608080a525f2478c96e92b7005e416402f974c814b01dc012864725be4afc97091db0df606143cc8c72808f0a441ad80a50d1a)))) (q (q (ReplayFast.packedGroup 6 0x12601d8049077e205a024c01d007601241de83a706b6015c03880df02ee13646884071803a03145b74057803a52146074049803a169a01dc1790d0201241498167003a015c14294c30ec61d4ca1f803a809305e4258868100e202640d094c3050a015c03b801d0e1e074c02480b7013a0aac3418753287e0ba204ec3f1013902de0248057016e1d94b3b40b782f212c4038809900ee007402b870f03a60fc40d082ab030e044a024c179096201c403b801d00ae1c3c0e983f1034202dc0898ec52a5a01c403b81790962007402b870f03a61a0405b82910342044c1f894c30e12012417481f52855027604c809c816f05e404c82ab00ae0fc433e409d81460452038c05702f21a0414294c303420fa404c868b00e20aac3ad80b7275a05e4a618681050a0fa402b809900e21a2c42a856b05561d6c3df877904e250fc285407182ce076436c4057a9ee026410a8099022a42ec0bc84b100ae00740389633298606840c380a305d2192c2764071813253dc02b801d00ee045405e80c918221dc40bc868104e612c408081d32176301c609827d2aba243c48988f511460dfc0fe8fb5042d015e03b801d00ae303401284d3181d015e2b781790d020a0c07884b107d2015c038824502a202640774071813205e4aea83e900ae0efcad8809d07e5015e17280570192058c0bc84b10342026485d801d059e09f40a095d5004a175490b811b0d16119490a94890dfa01c2064c179096201dc00e80c919fa5754069858d02f212c400e802509a633ea069c01d02f212c40648cfd0d1600740bc84b1019233f41df802519f6068499640c9a9ee00740bc84b1004a33ec67c80c919ee4e04b5440c9803a05e42588077180633c411c8fef004a33ec3b787011acd0316678831d19f502ee3da88050ff500161f880050d8d029640080a50a7a41da059c60d0bfe1b12055c50901650226230850b1f19016e03b80250175015604c81e50886378201dc36d03850066044853b0a52113422c843308620064a1389b10dc2086c01d81e30e1900eea9e8025002a11d49cc805508d24c7200cc44d0a5214ec044845900b6022422c870d0016150429485430a760064044845b08b215bc2b884310a1e044401280151f6e16fc0e18fcb0d562f1ca8e808f04ce2bb4055830f01b603148c1913d0076068a062c105092a04da055d17d09164b92044c44d009a1324054800b0a8214a42a184330862005426b807f1b120224261821b069e05ea044c4c9002a0222054c1f71ada12f2026c00b08b6045200cc019009a0fc400e844d08b2082c0e1404d88b214ec294844d009a016c00cc01d00160062044c34f09b5016e38682c90b1e164c10d94270f95013600e844d009a016c38681790386011425e405b809a16a429d800b089a116c2b3856f0ae204540f095850992178c36395910a5a2da45a880ff17b62f545ef8b8f02ca1dbc1fe8c3f05d60a32026c01d0a76150400581110033116c08a84d68017116c005401781ea4bc2005c00b002a006422c80bd089a005c38686ab0c6a551402d8571136203541f8818f1f6e023c044883f0556098c00fc26703460b4200bc00b063e002c00a801908b2013422682ab055218f4264866d0a6612cc05483408017002c00c8459089a342c3e280ab002e59dc9d684bb0ade007c1fb80c50192013406b824d0495032606287c5003e0fdc9fe8077004a040402084e9033a070c09f801d25824b1c95f80c9222d031612280af808e0462055c459009a06cc104400b809a06cc005401f8b26164441780af021e09e200cc04d0366059c1ad804d01a6007c02680ab0152064c062801881b7121c97140c588b2007c05580a90326031410883ad01b5007e00f858881b7071c127401f815e007c22c8015009a159caa2829f01b503160c08385059502ee21c84d3033d02863fe80a0801b05fc1f982a1001a0f72005c02500161b1a04ec2d501e5022e43b88bf11d21f94abf4041811647bc22c91d7011601048f7408b8116126c8fd408b893a44fc24c80e123ed0106020845b21f9010604591fb093e128c8fb913f0a760102045c01d23f21c0422691f1034e46ec9d691f70942121c89f805b23e5010687c862f2cee07c424491f32802027201ac04d060500b61e08084805744cc1448322800b00941ca818f000a001c2c284d50055001e344870d018a007434480f703d20f940aa8371004a0704355952103f6080497c879b006a02f40f58007008200741ca82ab224a098c1a78185005e0b8c01688d3024224440a18889111623a447c832d073e0abc9da8b40806b007406282010d1203dc0f4839507ca0554a9081fb06e2009400a81c1143e022c137827106ce0d3c00380bb005a00d41478121224a06140a1888911d20cb415782371681080634481e9072a03141f281552a4203dc00e8371004a00540e087990402287c188826f04e20d9c1a78007256e02ec01a812120b20a3c4779121111e09ea100c689003a03dc3cc80c5072a07a41b881c103d607c400392f10a4201041559121069e00bc10392b6808307c400e80250082116cb26802283db4bec3cc92f681ef1a240f48395000a08041558093004a005437482c50c9603dc0f642018d1207a41f880050401082e4d880850e1908061378025002a1ba438682c5072210ac5e341fba5221e6494a41e9872a) (q (ReplayFast.packedGroup 6 0xfe75a80430b95008e229845908be0034038802300c60df4143803f021e342c3e2814507ee20cc34f824d0b0e159403580830ade1a0c0b389e31a0e064402d4083801a1164011845f007e114c0878d0b0f8a083421e406b8a7a1ed42bb403f88b201aa006c459001a0b5c03a400d80e6117c08a845900360df49f88c190b2e03cc3048453001a14f405d400d9a1604543e281b900360df49fe816713c6020c0e1800d007e0142006c077004a00e40b393f10c021c4c9fe8c190b2e01dc17f81c30b8a00fc006408380ee009438785c305fe00e2039c689099101c622c807700d7008c031925f050d018e34493bc804701d4123802280c3006c03040558dfa007402b401b803600940d4401b804a1b1c035801b0056009405980550d960734363880710aa4fe4031869b084a17e40ad9659013205bc38780ad05560d9cb3b808307aa3dc403982a880c7009436383f10132009436396590166015400d802b02b602d431b8115039a02f4460834480ab00ac01286c70e1e073403b85770036015411584e907e229840ce8b6b010100ae04c82148037006c1af801b0132059a00dc50901b2006c079882d0389006e28488030a12018c403806b0056036404c802527ce0db422c802507ce0fc406c88250342194403b801b06ce15dc2ad80830455006e150828b003616f40384063837e1422015c5090ffa142406c862b005601ac06840579a66018c02b827d07d6344406080911a72025c67d83970ae6303a04bc0911a72015c13e83eb012e05e43bf955126fe032406680cb03bd032602b827d07d605e404b80911a721dfcaa894e126fd024602b827d07d63444060809702f20e740648399181e33ec1408091067d015e02b8097872a0304b484057812e2dfc01d8ce900ee303c11a80d3080e015c38783251a76237c20585b911d2258c4af896111ea23fc9fb83df1a0a548ca2f81bd2bb20b9c09e95b901d1034e04b8b7f0076018c68880c92e49025e04b8c0f0ae2018a04bc5b702fa04040e080d71a7215f44b48915012e34441f68d3b0aa6034a06bc56f00c7348c2d780630f1a035c02b95c3078a30545bf822d181e09f42b58d2d02ca04240a08189020e225206bc0630aea34440608d230b5e018c06b81790cca303c1cb8cfb28d21dfc0ba896312be2584aa8894d11ae254c9fb937f03ae34ec06d873b0e860374682946704fa037c19b83d929c1037e3bf8175071e08840b883d9022d0376674877f078e1054b69833502be34b41c6827301ba037c2aa88190eea0384698816107ca0ab413e82f703fe0f3a070c5830b0207fc1d882f681bf137426f859b1a61037640987c70aaa34c426e859a81b719940bc80631a2203041cb8cfb03ae34ec69185af01ae1dfcaa8937f28d2258c4a38fb101b61f2426e8d050a4a0f9409340dba8d225844c18fb118ce1f246988d05066a166a06bc39507864f8c68840639a4616bc031839527c65a42031cd3900c6032468880db1a72018c0648d111a46303c11d80dd16fe1c3c06b40dd9a4634e42d78c0f0476179c03180c91a220fac1ef83ed04fa3414a778d3a81b7348c03b94fb16fe216411f80d79a7626ec3e480d387be3412064c40701824dfc1ce808c80c734e4691803b00c6101c060839d0732303c67d809b029609aa031c5af00762dfc11f85e712c2260c4b188f5129a225c1728d110642557c46f8cfb117e23a40318205181d018e3b894fb0ada21646968d3b021605a4a79806309c63cd47b5838081834f8c06085b704f903061f885b51a7502f603b8129172902e60058460816f180418b408ba07e04841b9808a803f1a243868637001602dc02582630e22215c41f80250e1a5934355951d017a005457881cb08d23edc2f2801f011e026c4b840b7a9be1b74073839081632fa45aa8177174102b61f480fc813f18640d2409784723462004c52b0011023601d850c80e702dc5df406b9006088a021c74505a5002611080088053005405c8043032e01cc1f8814d00d607ac01486c7010a035a039c197011a030405c804301620574097827708be04ac03980e30d8e201c9cc809680e7010c0cb808d02ba04ac1b380c10c22115413b812f0b7a02c400a80b9013e01cc40387f30ffa4e6409180ad05160c2c2bb40adab22120c037409f88be0d9c021819707be15dcb36817305ba209441688330b6219ba039c043032e02340ae812b06ce030422f84550172027c056807f00e5027e1f9835107ba20b441782c90265023606495f70a7e02e4021808d08be0d1c0ac814f06a217ac069809f07da4dfc2fd40d3802a1b1c9cd82c907e606c41ee40c986ce030405c80ad08aa117c03f80732a3a5b02060c0610173150cb1340ad815a233409286ef0c2102b622d8061015a0bec0928610815b1a7415f819708aa01fc22d806108be02b405c882f104e20cc1b383d30c2219bc32c93b3021a04ec064857680e7065c0698825011a01843088073028e030405c80d681830054021802909e2030406e81730332093a069c69d032e034cb3688692856035e0f7806e81a753f449440c98a7e01ba000c1dd004a005431984690d92000480940a7814e0452062d17b21d645fc8bc91830c320ddc47e8c22816f0094435409d84d2571c037404980924dfa038c1af06dd005e29680168073067c01c84cd0871015e01295d51a71) (ReplayFast.packedGroup 6 0x5e001925e80270354001c02b0005003e0078074801b1bec00840038006538400c80990026003400d80b907ee043c03f86830c1e005c19e83148037026430d400d8026003400d801700ee009453081c309d20674040824b003a0ed45b582ed121e08ac4cd801f2802113c4f1401f804a005c00680811afe092ca70809901721984b9085670359004e122801b0132004a00cc01b002e026403b825d004217fc1308ca50d1600641a68d4507160ad4880949500c1006604c8ca504b6008c130836e801b026400640178132093438780050027342c3e280a7028a070a006c68b00060aaa003c37300d211e2001c01b01320454006835b0e1e0da400987df004a0d9c1a780d90006001c020801f255e4b2c38c80e500164af2003c01b0026026408a8369001a0d6c3878367069e036400183e700960fc412d827100ca1c2400b400381320d6c14884590d02000c00380270032479495c80f906aa4b5a00cc0270132187c00c91d9238e00b487d40198132040424d911924ea022c9584003804a000c020401780ee00947c68d61021e00e404181b709e9005600c96768027003404c81151a160fc4025835b069e03649d9838b052252dc1b6946d013202e2006c099022a006c0238369001a0d6c00a8099004a342c0e783c706ce0d3c0148013003a015c90d9137030a0232009c01b002a0d6c0068369008e026468581cf078e071c1b3834f00521f14025810104b605ac1388017002606440518652802f479489192b925f603e409083332e96021a009c09900ee0094255806b00260fbc0e9843900b64c4c37d86b523c64be409a802f084251d2009c4ab01321f1408086cb07ba00cc7a68035299a11342d491e1002e4b6c88f801325e100ce04c856b296e0222014c0991a160a4422c838b000e009c0148625006600b424d91228067126c93d402d8202017424d82491de500a604c81012562446493a91d902420cccba5903e804f4bec24d92d8800f01dc00e8006801b0d6c00a801b004a00341b48367069e11640208029000700b40019331004e4b2a016d321004e4af2001c099004a000c00e805709a602fa001c52325924abc0019116805300ec019400d809a0d3c012801b003e0da41b3804125921314006401f803a4cb402b400d81320094006805525964abc88b80032579005600d8099049a02bca70400da25a4bf49978003263d001e34581d280030004a6f40058d8e00060038045003e0004028800f002a15c400292bd07e21b2434d82e0800f007c0008051002a15c4002850f008a003c31b82328003007c028800d003e01440008045002a001c012800f08c219a4014809b000a1312000c01507e23edc319805900010056016806f008600b43828015000e118404d8070802b009400a800f01d607e2038c025000e00b438284610052209c037807102f215dc0398fb7100624244068dca80e70094003802d0e0a1184014882700de01c40bc8015023e0e8c254406f82f21c1400f8025001e143c00c856f178e062c02c86370c660be41788799046500b601280d5003e0144a7e885700de00642348fb7005a066a037d4fd10ae009400f92ef178e1a24028800f0002175404a816c803f001c37089b10d121c4442b8084800f003c0398469011e1154226858b00f2114c048801f0baa3edc29883a328da15844b88607004a19a40e1801d1212001c098830c803f01cc2298455089a009408e800f0d921a6c155801f00dd024622a96ff0b15023e22a8365104a003c2c584450886114c0398025002a04741558f150d920e0c05b8f8d04de0b12039c85729c6003c03984550b1501ce35e88570d7e009400a8079189651b406785610dc606442bf406da5be10fc93d406b80ee163403b83130d6a0742031c5512c41018603084a309424caa030d193093e463a022c019008759dc22d800f1e5100fe1bb96a112ea132c2f8402388a6010c00a80450a7a018401f8023096e17343f887f90b0e0de409c80ec8047114c030959100860fac011403f808a14f431687b5007d01860218072808b010c344804508a6008cac884c8808b1164022862d0d1202740219650808b010c22c806321c609a2011c5570045010e22987b5008a010c01140458f6a0114330802500ee018201fc805007d018639a84e914c208e4040839d1b1e014600e81c2808b117c9f9801b00a2538468587c5076e09349f78353008e20941c78152804f007437f8056801f01b400783f100c211a41ad8027074e116c00c81832e3601aa013c061004e01b400783f101220ef40128689076e023c1d3804506b618d400a86f1072a1aac2348fb71e2a06ec20883310526086c10986af03e606d413381c3178e393c00e890d089a00644c180c50cd21fbc06180b0812318d478a94a8804f503c036400f80da025c00780272735003e030835b00da003c22d8182801f0e9c0308019012e11a403086351e2a01b405586890592009406a948f0baa003c048828a812f01841ad806d0c6a0cbc42b948f001e024c0c194fd29fe34fa036c06100360d6c0fb8635002a132436396591ada080c05480fb0982113c03680a105490246a55821b042607cc0c640838fa21f3c22486ca80e30094a71866880d751cc03040638d12006c42186890cee006c00a80a508b2006c00a86c701da1a6c037405b958e4482021c1d5021d))) (q (ReplayFast.packedGroup 4 0x1c6422d92d707f223c4432896b0a2e147403692ed25e6003c23392e88037001c891845525be00649218dc50035001e003801986ce000a003c01900f60524001c007003e000c1434007803e0d6c003924308b2019c97b91e5224600bc4c888b3117622d4432887d12ee3d94027401988b2006200fc01f25920064010845925ed008602991e5000e448c0c2802f089a4b7c74c887f12fa027c0d992fa803f4794003912325920614921801f25ee019c2358103006239f403e92df03821134003912325ae0a1c4608020803f001c89191e5030a008c97d95e500be114c96f400788b6001a00dc45b25ad002622f92f6800f001c96b91e508be4bdc01292fb046204b428c92ed0012024c00d8286800f4b5c8f2845f25ee031c01292fb007a0a6414792c924f6115496f8007118a247c00f842e800f001c1ab92b8804b0724490891b117a25dc200924305320a3c964832724f5008645d891f116621948f289b918d6146497681ab041e018c96f401f8a1e4b5c143815700ea007c02591e5296e14641f892ed0b0e172a00cc287002e01d2000c001003100261088008801f161c1e483290c1215744588f3f0902076c0ca8254800700040108003001d00861f58012801f004c00581f1001d000e0018048803f000cafb401b8006079a00cc00309ad) (q (ReplayFast.packedGroup 2 0x1e1f8801d008a004c1614003800e011400140078946116400580070c2e0054226845b229e45e48758037001a00fa003c4590021000e00492fb000e448c001960f25ae1214974828714d201d2004c0072246002400c92430c4e1cd400391230006115496f841b04a61984323801b03da4b24149834b2572) (ReplayFast.packedGroup 1 0x400380050006005c001800b003a01d2001c01d0005001e00383f1003a004c001c003050d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40379 : (runProg 6 (evenMask 217) (s40379,get4 s40379 0) p40379).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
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
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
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
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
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
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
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
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h40 h84 h86 h88 h90 h94 h100 h102 h104 h108 h112
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s40379 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3220,(R Z6390 u88 88),(R u1 Z3 1)⟩,⟨(R u15 Z733 15),Z4037,Z7133,(R u15 Z733 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z4937 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2530 113),(R Z5748 u112 112),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R Z163 u36 36),Z3378,Z6588,(R Z163 u36 36)⟩,⟨(R u84 Z948 84),(R Z4302 u86 86),Z7341,(R u84 Z948 84)⟩,⟨(R Z1922 u102 102),(R (R Z5084 u86 86) u112 112),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u84 Z2688 84),(R Z5975 u88 88),(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨Z353,Z3591,Z6742,Z353⟩,⟨(R Z1176 u88 88),Z4640,Z7589,(R Z1176 u88 88)⟩,⟨Z2122,(R Z5352 u86 86),Z2122,Z2122⟩,⟨(R u40 Z2878 40),Z6100,(R u40 Z2878 40),(R u40 Z2878 40)⟩⟩,⟨⟨Z576,Z3820,(R Z6957 u88 88),Z576⟩,⟨Z1367,(R Z4797 u86 86),Z1367,Z1367⟩,⟨Z2316,Z5506,Z2316,Z2316⟩,⟨(R u127 Z3056 127),Z6226,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u63 Z3247 63),Z6442,(R u65 Z29 65)⟩,⟨(R u79 Z751 79),Z4092,Z7173,(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z4963,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2547 49),Z5836,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3455,Z6622,(R u1 Z201 1)⟩,⟨(R (R u84 Z1017 84) u88 88),Z4352,Z7432,(R (R u84 Z1017 84) u88 88)⟩,⟨(R u40 (R u38 Z1939 38) 40),Z5126,(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,⟨(R u113 Z2739 113),Z6014,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3641,(R Z6803 u88 88),(R u1 Z414 1)⟩,⟨(R Z1204 u20 20),Z4700,Z7650,(R Z1204 u20 20)⟩,⟨Z2155,(R (R Z5399 u86 86) u112 112),Z2155,Z2155⟩,⟨(R u113 Z2940 113),Z6132,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z618,Z3864,Z7007,Z618⟩,⟨(R (R Z1418 u20 20) u26 26),Z4837,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2352,Z5630,Z2352,Z2352⟩,⟨(R Z3096 u44 44),Z6258,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u63 Z3265 63),Z6490,(R u65 Z62 65)⟩,⟨(R u15 Z768 15),Z4142,(R Z7212 u88 88),(R u15 Z768 15)⟩,⟨(R Z1789 u36 36),Z5007,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2594,(R Z5864 u112 112),Z2594,Z2594⟩⟩,⟨⟨(R u38 Z262 38),Z3500,Z6672,(R u38 Z262 38)⟩,⟨(R Z1072 u86 86),(R Z4456 u112 112),(R Z7504 u88 88),(R Z1072 u86 86)⟩,⟨(R Z2027 u104 104),Z5176,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2800 u102 102),Z6038,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z472,Z3703,Z6891,Z472⟩,⟨Z1277,Z4736,Z7758,Z1277⟩,⟨(R u108 Z2176 108),Z5432,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2979,Z6163,Z2979,Z2979⟩⟩,⟨⟨Z671,Z3922,Z7049,Z671⟩,⟨(R u84 Z1437 84),Z4878,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u38 Z2368 38),(R Z5659 u112 112),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3124,Z6302,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3316 u112 112),Z6559,(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4262 u86 86),Z7270,(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R u100 Z1867 100) u104 104),Z5044,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2647,Z5938,Z2647,Z2647⟩⟩,⟨⟨(R u15 Z309 15),Z3546,Z6711,(R u15 Z309 15)⟩,⟨(R Z1101 u30 30),Z4527,(R Z7538 u88 88),(R Z1101 u30 30)⟩,⟨Z2086,(R Z5320 u86 86),Z2086,Z2086⟩,⟨(R u127 Z2840 127),Z6068,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z513 15),Z3759,(R Z6932 u88 88),(R u15 Z513 15)⟩,⟨(R u90 Z1328 90),Z4760,Z7851,(R u90 Z1328 90)⟩,⟨(R u108 Z2224 108),Z5463,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3008,Z6195,Z3008,Z3008⟩⟩,⟨⟨(R u94 Z709 94),Z4000,(R Z7091 u88 88),(R u94 Z709 94)⟩,⟨(R u94 Z1529 94),(R Z4899 u112 112),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5729,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3182,Z6346,Z3182,Z3182⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3224,(R Z6398 u88 88),(R u1 Z9 1)⟩,⟨(R u15 Z737 15),Z4042,Z7144,(R u15 Z737 15)⟩,⟨(R Z1627 u30 30),(R Z4944 u86 86),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u113 Z2534 113),Z5752,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3412,Z6595,(R (R Z167 u20 20) u36 36)⟩,⟨(R u84 Z952 84),(R Z4310 u86 86),(R Z7399 u88 88),(R u84 Z952 84)⟩,⟨(R u40 (R u38 Z1927 38) 40),Z5091,(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨(R u100 (R u84 Z2692 84) 100),Z5982,(R u100 (R u84 Z2692 84) 100),(R u100 (R u84 Z2692 84) 100)⟩⟩,⟨⟨(R u40 Z372 40),Z3613,Z6762,(R u40 Z372 40)⟩,⟨Z1181,(R Z4658 u112 112),Z7596,Z1181⟩,⟨Z2133,(R Z5366 u86 86),Z2133,Z2133⟩,⟨(R Z2906 u104 104),Z6106,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R Z587 u44 44),Z3830,Z6970,(R Z587 u44 44)⟩,⟨Z1382,Z4802,Z1382,Z1382⟩,⟨Z2329,Z5593,Z2329,Z2329⟩,⟨(R u127 Z3063 127),Z6231,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u127 Z3251 127),Z6454,(R u65 Z34 65)⟩,⟨(R u79 Z755 79),(R Z4106 u112 112),Z7190,(R u79 Z755 79)⟩,⟨Z1712,Z4984,Z1712,Z1712⟩,⟨(R u49 Z2551 49),Z5845,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3462,Z6627,(R u65 Z221 65)⟩,⟨(R (R u84 Z1021 84) u88 88),Z4360,Z7485,(R (R u84 Z1021 84) u88 88)⟩,⟨(R u38 Z1943 38),Z5141,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2750,Z6022,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z434 65),Z3647,Z6817,(R u65 Z434 65)⟩,⟨Z1247,(R Z4710 u112 112),Z7677,Z1247⟩,⟨(R u108 Z2164 108),(R Z5403 u86 86),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u113 Z2952 113),Z6138,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z630 15),Z3874,Z7024,(R u15 Z630 15)⟩,⟨(R u90 Z1423 90),Z4846,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u38 Z2356 38),Z5636,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3101,Z6270,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u63 Z3269 63),Z6536,(R u65 Z66 65)⟩,⟨(R u79 Z789 79),Z4164,Z7226,(R u79 Z789 79)⟩,⟨Z1808,Z5029,Z1808,Z1808⟩,⟨(R u49 Z2598 49),(R Z5869 u112 112),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z268,Z3519,Z6694,Z268⟩,⟨Z1079,Z4466,(R Z7510 u88 88),Z1079⟩,⟨(R u40 (R u38 Z2033 38) 40),Z5184,(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6044,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R Z484 u26 26),Z3716,Z6899,(R Z484 u26 26)⟩,⟨(R u90 Z1316 90),Z4743,Z7767,(R u90 Z1316 90)⟩,⟨Z2180,Z5441,Z2180,Z2180⟩,⟨(R Z2989 u26 26),Z6168,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z689,(R Z3959 u112 112),Z7067,Z689⟩,⟨Z1464,Z4882,Z1464,Z1464⟩,⟨Z2393,(R Z5683 u112 112),Z2393,Z2393⟩,⟨(R u63 Z3128 63),Z6312,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3320,Z6564,(R u1 Z104 1)⟩,⟨(R Z887 u20 20),(R Z4271 u86 86),Z7291,(R Z887 u20 20)⟩,⟨(R u38 Z1875 38),Z5049,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R (R Z2671 u20 20) u36 36),Z5955,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩⟩,⟨⟨(R u15 Z318 15),Z3553,Z6716,(R u15 Z318 15)⟩,⟨Z1135,Z4544,(R Z7544 u88 88),Z1135⟩,⟨Z2104,(R Z5324 u86 86),Z2104,Z2104⟩,⟨(R u127 Z2849 127),Z6079,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z531 15),Z3764,Z6937,(R u15 Z531 15)⟩,⟨(R u94 (R u90 Z1332 90) 94),Z4765,(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,⟨(R u108 Z2272 108),Z5485,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3018,Z6200,Z3018,Z3018⟩⟩,⟨⟨(R u94 Z713 94),Z4004,Z7097,(R u94 Z713 94)⟩,⟨(R u94 Z1536 94),Z4903,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2509 49),(R Z5734 u112 112),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R Z3199 u30 30),(R Z6362 u88 88),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u63 Z3235 63),Z6412,(R u65 Z20 65)⟩,⟨(R u79 Z743 79),Z4052,Z7161,(R u79 Z743 79)⟩,⟨Z1631,(R Z4950 u86 86),Z1631,Z1631⟩,⟨(R u113 Z2538 113),Z5820,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3420,Z6600,(R u84 Z181 84)⟩,⟨(R u84 Z1000 84),Z4322,(R Z7408 u88 88),(R u84 Z1000 84)⟩,⟨(R u38 Z1931 38),Z5099,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u49 Z2706 49),Z5992,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z400 u88 88),Z3617,Z6789,(R Z400 u88 88)⟩,⟨Z1190,Z4676,Z7629,Z1190⟩,⟨Z2141,(R Z5370 u86 86),Z2141,Z2141⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z6114 u88 88),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u108 Z600 108),Z3847,Z6979,(R u108 Z600 108)⟩,⟨Z1392,Z4811,Z1392,Z1392⟩,⟨Z2343,Z5603,Z2343,Z2343⟩,⟨Z3075,(R Z6238 u88 88),Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 Z3256 127),Z6460,(R u1 Z38 1)⟩,⟨(R u15 Z760 15),Z4116,Z7200,(R u15 Z760 15)⟩,⟨(R u100 Z1752 100),Z4989,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2571 113),(R Z5849 u112 112),(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3467,Z6660,(R u65 Z232 65)⟩,⟨Z1038,Z4368,(R Z7491 u88 88),Z1038⟩,⟨(R u40 Z1983 40),Z5146,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u38 Z2761 38),Z6027,(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u65 Z446 65),Z3663,Z6842,(R u65 Z446 65)⟩,⟨(R Z1259 u26 26),(R Z4718 u112 112),Z7687,(R Z1259 u26 26)⟩,⟨Z2168,(R Z5409 u86 86),Z2168,Z2168⟩,⟨(R u113 Z2958 113),Z6147,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z645 79),Z3879,Z7034,(R u79 Z645 79)⟩,⟨Z1427,Z4853,Z1427,Z1427⟩,⟨Z2360,(R Z5643 u112 112),Z2360,Z2360⟩,⟨(R u108 Z3109 108),Z6282,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u63 Z3273 63),Z6540,(R u65 Z70 65)⟩,⟨Z811,(R Z4176 u112 112),Z7249,Z811⟩,⟨(R u100 Z1848 100),Z5033,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2622 113),Z5879,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3530,Z6699,(R Z295 u102 102)⟩,⟨Z1086,Z4488,(R Z7525 u88 88),Z1086⟩,⟨(R u40 Z2040 40),(R Z5188 u112 112),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u63 Z2815 63),Z6052,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u90 Z497 90),Z3724,Z6905,(R u90 Z497 90)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z4748,Z7812,(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2189,(R Z5450 u112 112),Z2189,Z2189⟩,⟨Z2997,(R Z6178 u88 88),Z2997,Z2997⟩⟩,⟨⟨(R Z695 u30 30),Z3976,Z7080,(R Z695 u30 30)⟩,⟨(R Z1471 u30 30),Z4888,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2398 u102 102) u112 112),Z5699,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u127 Z3152 127),Z6320,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3326,Z6570,(R u65 Z118 65)⟩,⟨(R u90 (R u84 Z905 84) 90),(R Z4288 u86 86),Z7305,(R u90 (R u84 Z905 84) 90)⟩,⟨Z1891,(R Z5053 u112 112),Z1891,Z1891⟩,⟨(R u100 Z2679 100),Z5960,(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨(R u79 Z334 79),Z3561,Z6727,(R u79 Z334 79)⟩,⟨Z1150,Z4551,(R Z7561 u88 88),Z1150⟩,⟨Z2109,(R Z5341 u86 86),Z2109,Z2109⟩,⟨Z2859,Z6088,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z550 79),Z3773,Z6945,(R u79 Z550 79)⟩,⟨Z1341,(R Z4787 u86 86),Z1341,Z1341⟩,⟨(R u108 (R u100 Z2283 100) 108),Z5491,(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨(R u63 Z3025 63),Z6210,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u94 Z717 94),Z4020,Z7109,(R u94 Z717 94)⟩,⟨(R u94 (R u90 Z1545 90) 94),Z4910,(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u49 Z2514 49),(R Z5739 u112 112),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3209,(R Z6368 u88 88),Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u63 Z3241 63),Z6426,(R u65 Z24 65)⟩,⟨(R u79 Z747 79),Z4070,Z7169,(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4955,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2543 49),(R Z5832 u112 112),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z3437,Z6616,(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z1010 84),Z4338,Z7422,(R u84 Z1010 84)⟩,⟨(R u40 (R u38 Z1935 38) 40),Z5122,(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨(R u113 Z2731 113),Z5998,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3632,(R Z6796 u88 88),(R (R Z404 u88 88) u104 104)⟩,⟨Z1197,Z4688,Z7643,Z1197⟩,⟨Z2145,(R (R Z5393 u86 86) u112 112),Z2145,Z2145⟩,⟨(R u49 Z2921 49),Z6122,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u108 Z607 108),Z3858,Z6997,(R u108 Z607 108)⟩,⟨Z1401,Z4830,Z1401,Z1401⟩,⟨Z2348,Z5607,Z2348,Z2348⟩,⟨Z3086,Z6246,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 Z3260 127),Z6478,(R u1 Z42 1)⟩,⟨(R u15 Z764 15),(R Z4128 u86 86),(R Z7205 u88 88),(R u15 Z764 15)⟩,⟨Z1783,Z4999,Z1783,Z1783⟩,⟨(R u113 Z2575 113),(R Z5857 u112 112),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3493,Z6667,(R u65 Z239 65)⟩,⟨Z1064,Z4444,(R Z7499 u88 88),Z1064⟩,⟨Z2019,Z5170,Z2019,Z2019⟩,⟨(R u38 Z2773 38),Z6032,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨Z455,Z3694,Z6884,Z455⟩,⟨(R u90 Z1265 90),Z4730,Z7746,(R u90 Z1265 90)⟩,⟨Z2172,(R Z5415 u86 86),Z2172,Z2172⟩,⟨Z2968,Z6156,Z2968,Z2968⟩⟩,⟨⟨(R u79 Z657 79),Z3883,(R Z7039 u88 88),(R u79 Z657 79)⟩,⟨(R u90 Z1432 90),Z4857,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2364,(R Z5648 u112 112),Z2364,Z2364⟩,⟨(R u108 Z3114 108),Z6292,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u127 Z3294 127),Z6554,(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4186,Z7255,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5039,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u113 Z2633 113),Z5903,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3538,Z6704,(R (R Z299 u86 86) u102 102)⟩,⟨Z1095,Z4508,(R Z7530 u88 88),Z1095⟩,⟨(R u40 Z2050 40),(R Z5314 u86 86),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u63 Z2826 63),Z6063,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u90 Z504 90),Z3739,Z6916,(R u90 Z504 90)⟩,⟨(R u90 Z1324 90),Z4753,Z7838,(R u90 Z1324 90)⟩,⟨(R u108 Z2217 108),Z5459,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3003,Z6184,Z3003,Z3003⟩⟩,⟨⟨(R u94 Z703 94),(R Z3988 u86 86),(R Z7085 u88 88),(R u94 Z703 94)⟩,⟨(R u94 Z1482 94),(R Z4894 u112 112),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5705,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3164 127),Z6336,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3352,Z6579,(R u65 Z130 65)⟩,⟨(R Z938 u20 20),(R (R Z4298 u86 86) u112 112),(R Z7317 u88 88),(R Z938 u20 20)⟩,⟨Z1913,(R Z5075 u86 86),Z1913,Z1913⟩,⟨Z2684,Z5966,Z2684,Z2684⟩⟩,⟨⟨(R u79 Z343 79),Z3582,Z6731,(R u79 Z343 79)⟩,⟨Z1167,Z4632,(R Z7565 u88 88),Z1167⟩,⟨Z2115,(R (R Z5348 u86 86) u112 112),Z2115,Z2115⟩,⟨Z2870,Z6095,Z2870,Z2870⟩⟩,⟨⟨(R u79 Z557 79),Z3797,(R Z6950 u88 88),(R u79 Z557 79)⟩,⟨Z1349,(R Z4793 u86 86),Z1349,Z1349⟩,⟨Z2295,Z5500,Z2295,Z2295⟩,⟨(R u127 Z3045 127),Z6219,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4030,Z7115,(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z4917 u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2526 113),(R Z5743 u112 112),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3215,(R Z6380 u88 88),Z3215,Z3215⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u94 Z3221 94),(R Z6391 u88 88),(R u1 Z5 1)⟩,⟨(R u15 Z734 15),Z4038,Z7134,(R u15 Z734 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z4939 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2531 113),(R Z5749 u112 112),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z3392,Z6590,(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z949 84),(R Z4304 u86 86),Z7354,(R u84 Z949 84)⟩,⟨Z1923,(R Z5085 u86 86),Z1923,Z1923⟩,⟨(R u100 (R u84 Z2689 84) 100),(R Z5976 u88 88),(R u100 (R u84 Z2689 84) 100),(R u100 (R u84 Z2689 84) 100)⟩⟩,⟨⟨Z365,Z3593,Z6747,Z365⟩,⟨(R Z1177 u88 88),Z4644,Z7591,(R Z1177 u88 88)⟩,⟨Z2125,(R (R Z5359 u86 86) u112 112),Z2125,Z2125⟩,⟨Z2881,Z6102,Z2881,Z2881⟩⟩,⟨⟨Z577,Z3823,(R Z6958 u88 88),Z577⟩,⟨Z1369,(R Z4798 u86 86),Z1369,Z1369⟩,⟨Z2318,Z5507,Z2318,Z2318⟩,⟨(R u127 Z3057 127),Z6227,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u127 Z3248 127),Z6444,(R u65 Z30 65)⟩,⟨(R u79 Z752 79),Z4098,(R Z7174 u88 88),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4964,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2548 49),(R Z5839 u112 112),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3456,Z6623,(R u1 Z206 1)⟩,⟨(R (R u84 Z1018 84) u88 88),(R Z4354 u112 112),Z7459,(R (R u84 Z1018 84) u88 88)⟩,⟨(R u40 (R u38 Z1940 38) 40),(R Z5134 u112 112),(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,⟨(R u113 Z2743 113),Z6016,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3642,(R Z6804 u88 88),(R u1 Z415 1)⟩,⟨(R Z1207 u20 20),Z4704,Z7651,(R Z1207 u20 20)⟩,⟨Z2156,(R Z5400 u86 86),Z2156,Z2156⟩,⟨(R u113 Z2943 113),Z6134,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z619 15),Z3866,Z7012,(R u15 Z619 15)⟩,⟨(R (R Z1420 u20 20) u26 26),Z4838,(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u38 Z2353 38),Z5633,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R Z3097 u44 44),Z6260,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u63 Z3266 63),Z6492,(R u65 Z63 65)⟩,⟨(R u79 Z785 79),Z4144,(R Z7213 u88 88),(R u79 Z785 79)⟩,⟨(R u100 Z1796 100),(R Z5008 u112 112),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2595 49),(R Z5865 u112 112),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u38 Z263 38),Z3503,Z6690,(R u38 Z263 38)⟩,⟨(R Z1074 u86 86),Z4460,(R Z7506 u88 88),(R Z1074 u86 86)⟩,⟨(R Z2028 u104 104),Z5177,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2801 u86 86),Z6040,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R Z480 u26 26),Z3704,Z6895,(R Z480 u26 26)⟩,⟨Z1280,Z4738,Z7764,Z1280⟩,⟨(R u108 Z2177 108),Z5436,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2982,Z6164,Z2982,Z2982⟩⟩,⟨⟨Z676,Z3950,Z7051,Z676⟩,⟨(R u84 Z1438 84),(R Z4879 u112 112),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2380,Z5660,Z2380,Z2380⟩,⟨(R u63 Z3125 63),Z6303,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3317,Z6560,(R u1 Z101 1)⟩,⟨Z864,(R Z4264 u86 86),Z7279,Z864⟩,⟨Z1871,Z5046,Z1871,Z1871⟩,⟨(R Z2668 u36 36),Z5939,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u15 Z314 15),Z3547,Z6712,(R u15 Z314 15)⟩,⟨(R Z1102 u30 30),(R Z4538 u112 112),(R Z7540 u88 88),(R Z1102 u30 30)⟩,⟨Z2087,(R Z5321 u86 86),Z2087,Z2087⟩,⟨(R u127 Z2841 127),Z6070,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z518 15),Z3760,Z6933,(R u15 Z518 15)⟩,⟨(R u90 Z1329 90),Z4761,Z7852,(R u90 Z1329 90)⟩,⟨Z2229,Z5481,Z2229,Z2229⟩,⟨(R u90 Z3009 90),Z6196,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z710,Z4001,(R Z7092 u88 88),Z710⟩,⟨(R u94 Z1530 94),(R Z4900 u112 112),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5730,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3188,(R Z6350 u88 88),Z3188,Z3188⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u63 Z3232 63),(R Z6400 u88 88),(R u1 Z15 1)⟩,⟨(R u15 Z738 15),Z4044,Z7148,(R u15 Z738 15)⟩,⟨(R Z1628 u30 30),(R Z4945 u86 86),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u113 Z2535 113),Z5817,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u100 Z174 100),Z3413,Z6596,(R u100 Z174 100)⟩,⟨Z969,(R Z4312 u86 86),(R Z7401 u88 88),Z969⟩,⟨(R u40 (R u38 Z1928 38) 40),Z5094,(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨(R u100 (R u84 Z2693 84) 100),Z5984,(R u100 (R u84 Z2693 84) 100),(R u100 (R u84 Z2693 84) 100)⟩⟩,⟨⟨Z374,Z3614,Z6767,Z374⟩,⟨Z1184,(R Z4660 u112 112),Z7604,Z1184⟩,⟨Z2134,(R Z5367 u86 86),Z2134,Z2134⟩,⟨(R Z2907 u88 88),Z6108,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R Z588 u44 44),Z3832,Z6972,(R Z588 u44 44)⟩,⟨Z1388,Z4805,Z1388,Z1388⟩,⟨Z2330,Z5600,Z2330,Z2330⟩,⟨Z3068,Z6232,Z3068,Z3068⟩⟩⟩,⟨⟨⟨Z35,(R u127 Z3252 127),Z6456,Z35⟩,⟨(R u79 Z757 79),(R Z4108 u112 112),Z7192,(R u79 Z757 79)⟩,⟨(R u38 Z1729 38),Z4986,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u113 Z2568 113),Z5846,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3463,Z6628,(R u65 Z225 65)⟩,⟨(R (R u84 Z1022 84) u88 88),Z4362,Z7486,(R (R u84 Z1022 84) u88 88)⟩,⟨(R u38 Z1944 38),Z5143,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2753,Z6023,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z437 65),Z3649,Z6820,(R u65 Z437 65)⟩,⟨Z1248,(R Z4712 u112 112),Z7683,Z1248⟩,⟨(R u108 Z2165 108),(R (R Z5404 u86 86) u112 112),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u113 Z2953 113),Z6139,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z631 15),Z3875,Z7026,(R u15 Z631 15)⟩,⟨(R u90 Z1424 90),Z4848,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u38 Z2357 38),Z5637,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u108 Z3105 108),Z6272,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u63 Z3270 63),Z6537,(R u65 Z67 65)⟩,⟨(R u79 Z790 79),Z4168,Z7228,(R u79 Z790 79)⟩,⟨Z1817,Z5030,Z1817,Z1817⟩,⟨(R u49 Z2607 49),(R Z5870 u112 112),(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨Z275,Z3525,Z6695,Z275⟩,⟨Z1080,Z4468,(R Z7511 u88 88),Z1080⟩,⟨(R u40 (R u38 Z2034 38) 40),Z5185,(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6046 u88 88),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u90 Z488 90),Z3718,Z6900,(R u90 Z488 90)⟩,⟨(R u90 Z1317 90),Z4744,Z7768,(R u90 Z1317 90)⟩,⟨Z2181,Z5442,Z2181,Z2181⟩,⟨(R Z2990 u26 26),Z6170,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z692 u30 30),Z3970,Z7070,(R Z692 u30 30)⟩,⟨Z1465,Z4884,Z1465,Z1465⟩,⟨(R (R Z2395 u102 102) u112 112),Z5684,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u63 Z3138 63),Z6314,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3323,Z6566,(R u65 Z115 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4272 u86 86),Z7292,(R (R Z888 u20 20) u26 26)⟩,⟨(R u38 Z1879 38),Z5050,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R (R Z2672 u20 20) u36 36),Z5956,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩⟩,⟨⟨(R u15 Z320 15),Z3555,(R Z6717 u88 88),(R u15 Z320 15)⟩,⟨Z1139,Z4546,(R Z7553 u88 88),Z1139⟩,⟨Z2105,(R Z5325 u86 86),Z2105,Z2105⟩,⟨(R u127 Z2850 127),Z6080,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z539 79),Z3765,Z6942,(R u79 Z539 79)⟩,⟨(R u94 (R u90 Z1333 90) 94),Z4767,(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z5486,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u63 Z3019 63),Z6202,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u94 Z714 94),Z4006,Z7101,(R u94 Z714 94)⟩,⟨(R u94 (R u90 Z1538 90) 94),(R Z4905 u86 86),(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u49 Z2510 49),Z5735,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R Z3200 u30 30),(R Z6363 u88 88),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 Z3237 63),Z6414,(R u65 Z21 65)⟩,⟨(R u79 Z744 79),(R Z4060 u86 86),Z7162,(R u79 Z744 79)⟩,⟨(R u94 Z1648 94),(R Z4951 u86 86),(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨(R u113 Z2540 113),Z5821,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z3432,Z6607,(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z1004 84),Z4324,(R Z7409 u88 88),(R u84 Z1004 84)⟩,⟨(R u38 Z1932 38),Z5116,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u49 Z2707 49),Z5994,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z401 u104 104),Z3618,Z6791,(R Z401 u104 104)⟩,⟨Z1191,(R Z4678 u112 112),Z7630,Z1191⟩,⟨Z2142,(R Z5371 u86 86),Z2142,Z2142⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z6116 u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u108 Z601 108),Z3848,Z6980,(R u108 Z601 108)⟩,⟨Z1393,Z4812,Z1393,Z1393⟩,⟨Z2344,(R Z5604 u112 112),Z2344,Z2344⟩,⟨Z3080,(R Z6240 u88 88),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 Z3257 127),Z6462,(R u1 Z39 1)⟩,⟨(R u15 Z761 15),Z4118,Z7201,(R u15 Z761 15)⟩,⟨(R u100 Z1753 100),Z4991,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2572 113),Z5850,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3488,Z6662,(R u65 Z233 65)⟩,⟨Z1046,Z4426,(R Z7492 u88 88),Z1046⟩,⟨(R u40 Z1984 40),Z5147,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u38 Z2767 38),Z6028,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u65 Z447 65),Z3689,Z6847,(R u65 Z447 65)⟩,⟨(R Z1260 u26 26),(R Z4720 u112 112),Z7733,(R Z1260 u26 26)⟩,⟨Z2169,(R (R Z5412 u86 86) u112 112),Z2169,Z2169⟩,⟨Z2961,Z6148,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z646 79),Z3880,Z7035,(R u79 Z646 79)⟩,⟨(R u84 Z1428 84),Z4854,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2361,Z5644,Z2361,Z2361⟩,⟨Z3110,Z6286,Z3110,Z3110⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u63 Z3274 63),Z6546,(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4178,Z7251,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5034,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u113 Z2623 113),Z5887,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3531,Z6700,(R (R Z296 u86 86) u102 102)⟩,⟨Z1088,Z4496,(R Z7527 u88 88),Z1088⟩,⟨(R u40 (R u38 Z2044 38) 40),(R Z5189 u112 112),(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨(R u63 Z2820 63),Z6054,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u90 Z499 90),Z3733,Z6907,(R u90 Z499 90)⟩,⟨(R u94 (R u90 Z1321 90) 94),Z4749,Z7813,(R u94 (R u90 Z1321 90) 94)⟩,⟨(R Z2210 u44 44),Z5451,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u90 Z2998 90),(R Z6179 u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R Z696 u30 30),Z3978,Z7081,(R Z696 u30 30)⟩,⟨(R u94 Z1478 94),(R Z4890 u112 112),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R Z2399 u102 102),Z5700,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3153 127),Z6327,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3327,Z6571,(R u65 Z126 65)⟩,⟨Z917,(R Z4292 u86 86),(R Z7308 u88 88),Z917⟩,⟨Z1897,Z5054,Z1897,Z1897⟩,⟨(R u100 Z2681 100),Z5962,(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R u79 Z335 79),Z3572,Z6728,(R u79 Z335 79)⟩,⟨Z1151,Z4621,(R Z7562 u88 88),Z1151⟩,⟨Z2110,(R Z5344 u86 86),Z2110,Z2110⟩,⟨Z2860,Z6090,Z2860,Z2860⟩⟩,⟨⟨(R u79 Z551 79),Z3774,(R Z6946 u88 88),(R u79 Z551 79)⟩,⟨Z1343,(R Z4788 u86 86),Z1343,Z1343⟩,⟨(R u108 Z2284 108),Z5493,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u63 Z3030 63),Z6211,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z719,Z4024,Z7110,Z719⟩,⟨(R u94 (R Z1550 u86 86) 94),Z4914,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u49 Z2515 49),Z5740,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u94 Z3212 94),(R Z6370 u88 88),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 Z3242 63),Z6434,(R u65 Z25 65)⟩,⟨(R u79 Z748 79),Z4072,Z7170,(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4958,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2544 49),(R Z5833 u112 112),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z3451,Z6618,(R u100 (R u84 Z187 84) 100)⟩,⟨(R u84 Z1011 84),Z4340,Z7426,(R u84 Z1011 84)⟩,⟨(R u40 (R u38 Z1936 38) 40),(R Z5123 u112 112),(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨(R u113 Z2732 113),Z6000,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3633,(R Z6797 u88 88),(R (R Z405 u88 88) u104 104)⟩,⟨Z1198,Z4692,Z7644,Z1198⟩,⟨Z2146,(R Z5394 u86 86),Z2146,Z2146⟩,⟨(R u49 Z2926 49),Z6124,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u108 Z609 108),Z3860,Z6999,(R u108 Z609 108)⟩,⟨Z1404,(R Z4834 u112 112),Z1404,Z1404⟩,⟨Z2349,Z5625,Z2349,Z2349⟩,⟨Z3089,Z6248,Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u127 Z3261 127),Z6480,(R u1 Z43 1)⟩,⟨(R u15 Z765 15),Z4130,(R Z7206 u88 88),(R u15 Z765 15)⟩,⟨(R Z1786 u36 36),Z5000,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2576 113),(R Z5858 u112 112),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨Z244,Z3495,Z6668,Z244⟩,⟨Z1065,Z4448,(R Z7500 u88 88),Z1065⟩,⟨Z2022,Z5173,Z2022,Z2022⟩,⟨Z2775,Z6034,Z2775,Z2775⟩⟩,⟨⟨Z459,Z3696,Z6886,Z459⟩,⟨(R u90 Z1267 90),Z4732,Z7755,(R u90 Z1267 90)⟩,⟨(R u108 Z2173 108),(R Z5416 u86 86),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2971,Z6158,Z2971,Z2971⟩⟩,⟨⟨(R u79 Z658 79),Z3885,Z7041,(R u79 Z658 79)⟩,⟨(R u90 Z1433 90),Z4858,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u38 Z2365 38),(R Z5649 u112 112),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u108 Z3116 108),(R Z6294 u88 88),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u127 Z3295 127),Z6555,(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4188,Z7256,(R u113 (R u65 Z847 65) 113)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5040,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u113 Z2634 113),Z5907,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z300,Z3540,Z6706,Z300⟩,⟨(R Z1097 u30 30),Z4510,(R Z7535 u88 88),(R Z1097 u30 30)⟩,⟨(R u40 (R Z2055 u36 36) 40),(R Z5315 u86 86),(R u40 (R Z2055 u36 36) 40),(R u40 (R Z2055 u36 36) 40)⟩,⟨Z2829,Z6064,Z2829,Z2829⟩⟩,⟨⟨(R u90 Z505 90),Z3741,Z6917,(R u90 Z505 90)⟩,⟨(R u94 (R u90 Z1325 90) 94),Z4755,Z7839,(R u94 (R u90 Z1325 90) 94)⟩,⟨(R u108 Z2218 108),(R Z5460 u112 112),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u90 Z3004 90),Z6186,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z704,Z3990,(R Z7086 u88 88),Z704⟩,⟨Z1490,Z4895,Z1490,Z1490⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5725,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3165 127),Z6338,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨Z141,Z3355,Z6580,Z141⟩,⟨(R Z939 u20 20),(R (R Z4299 u86 86) u112 112),(R Z7318 u88 88),(R Z939 u20 20)⟩,⟨(R Z1918 u102 102),(R Z5077 u86 86),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u100 Z2685 100),Z5968,(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨(R u79 Z344 79),Z3585,(R Z6734 u88 88),(R u79 Z344 79)⟩,⟨Z1168,(R Z4634 u112 112),(R Z7566 u88 88),Z1168⟩,⟨Z2116,(R Z5349 u86 86),Z2116,Z2116⟩,⟨(R u40 Z2871 40),Z6096,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨Z562,Z3799,(R Z6951 u88 88),Z562⟩,⟨Z1355,(R Z4794 u86 86),Z1355,Z1355⟩,⟨Z2300,(R Z5503 u112 112),Z2300,Z2300⟩,⟨(R u127 Z3049 127),Z6220,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4032,Z7116,(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z4918,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2527 113),Z5744,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3217,(R Z6386 u88 88),Z3217,Z3217⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u94 Z3222 94),(R Z6394 u88 88),(R u1 Z6 1)⟩,⟨(R u15 Z735 15),Z4039,Z7135,(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z4940 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2532 113),Z5750,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z3393,Z6591,(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z950 84),(R Z4306 u86 86),Z7394,(R u84 Z950 84)⟩,⟨(R u40 (R u38 Z1925 38) 40),(R Z5086 u86 86),(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨(R u100 Z2690 100),Z5978,(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R u40 Z366 40),Z3595,Z6749,(R u40 Z366 40)⟩,⟨(R Z1179 u88 88),Z4648,Z7594,(R Z1179 u88 88)⟩,⟨Z2130,(R Z5360 u86 86),Z2130,Z2130⟩,⟨Z2886,Z6103,Z2886,Z2886⟩⟩,⟨⟨Z579,Z3826,Z6968,Z579⟩,⟨Z1375,Z4800,Z1375,Z1375⟩,⟨Z2319,Z5587,Z2319,Z2319⟩,⟨(R u127 Z3061 127),Z6228,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 Z3249 127),Z6446,(R u65 Z31 65)⟩,⟨(R u79 Z753 79),Z4100,Z7186,(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4965,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2549 49),(R Z5843 u112 112),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3458,Z6624,(R u1 Z207 1)⟩,⟨(R (R u84 Z1019 84) u88 88),(R Z4356 u112 112),Z7464,(R (R u84 Z1019 84) u88 88)⟩,⟨(R u38 Z1941 38),Z5136,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u113 Z2744 113),Z6018,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3644,(R Z6805 u88 88),(R u1 Z420 1)⟩,⟨(R Z1208 u20 20),Z4706,Z7658,(R Z1208 u20 20)⟩,⟨(R Z2159 u44 44),(R Z5401 u86 86),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u113 Z2946 113),Z6135,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z621 15),Z3868,Z7013,(R u15 Z621 15)⟩,⟨(R u90 Z1421 90),Z4841,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2354,(R Z5634 u112 112),Z2354,Z2354⟩,⟨Z3099,Z6262,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u63 Z3267 63),Z6534,(R u65 Z64 65)⟩,⟨(R u79 Z786 79),Z4146,(R Z7214 u88 88),(R u79 Z786 79)⟩,⟨(R u100 Z1797 100),Z5009,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2596 49),Z5866,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨Z264,Z3505,Z6691,Z264⟩,⟨Z1075,Z4462,(R Z7508 u88 88),Z1075⟩,⟨Z2029,(R Z5179 u112 112),Z2029,Z2029⟩,⟨(R (R Z2802 u86 86) u102 102),Z6042,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z481,Z3706,Z6897,Z481⟩,⟨Z1287,Z4739,Z7765,Z1287⟩,⟨(R u108 Z2178 108),(R Z5439 u112 112),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z2986,Z6166,Z2986,Z2986⟩⟩,⟨⟨Z678,Z3954,Z7052,Z678⟩,⟨Z1439,Z4880,Z1439,Z1439⟩,⟨Z2381,Z5661,Z2381,Z2381⟩,⟨(R u63 Z3126 63),Z6310,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3318,Z6562,(R u1 Z102 1)⟩,⟨(R (R Z885 u20 20) u26 26),(R Z4268 u86 86),Z7288,(R (R Z885 u20 20) u26 26)⟩,⟨(R u38 Z1873 38),(R Z5047 u112 112),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2669 u20 20),Z5947,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u15 Z315 15),Z3550,Z6713,(R u15 Z315 15)⟩,⟨Z1129,(R Z4540 u112 112),(R Z7542 u88 88),Z1129⟩,⟨Z2095,(R Z5322 u86 86),Z2095,Z2095⟩,⟨(R u127 Z2846 127),Z6071,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z519 15),Z3762,Z6934,(R u15 Z519 15)⟩,⟨(R u90 Z1330 90),Z4762,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2241,Z5483,Z2241,Z2241⟩,⟨(R u90 Z3010 90),Z6198,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u94 Z711 94),Z4002,(R Z7093 u88 88),(R u94 Z711 94)⟩,⟨(R u94 (R u90 Z1532 90) 94),Z4901,(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5731,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3194,(R Z6354 u88 88),Z3194,Z3194⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u63 Z3233 63),Z6410,(R u1 Z18 1)⟩,⟨(R u15 Z741 15),Z4046,Z7151,(R u15 Z741 15)⟩,⟨(R Z1629 u30 30),(R (R Z4948 u86 86) u112 112),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2536 113),Z5818,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),Z3417,Z6598,(R u100 (R u84 Z177 84) 100)⟩,⟨(R u84 Z998 84),Z4318,(R Z7402 u88 88),(R u84 Z998 84)⟩,⟨(R u38 Z1929 38),Z5095,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2700,Z5990,Z2700,Z2700⟩⟩,⟨⟨Z380,Z3615,Z6777,Z380⟩,⟨Z1185,Z4664,Z7611,Z1185⟩,⟨Z2135,(R Z5368 u86 86),Z2135,Z2135⟩,⟨(R (R Z2908 u88 88) u104 104),Z6110,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R Z590 u44 44),Z3842,Z6974,(R Z590 u44 44)⟩,⟨Z1389,(R Z4809 u112 112),Z1389,Z1389⟩,⟨Z2338,Z5601,Z2338,Z2338⟩,⟨Z3071,Z6234,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 Z3253 127),Z6458,(R u1 Z36 1)⟩,⟨Z758,Z4112,Z7194,Z758⟩,⟨(R u38 Z1730 38),(R Z4987 u112 112),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u113 Z2569 113),(R Z5847 u112 112),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3464,Z6658,(R u65 Z226 65)⟩,⟨Z1023,Z4364,Z7488,Z1023⟩,⟨Z1977,(R Z5144 u112 112),Z1977,Z1977⟩,⟨(R u38 Z2756 38),Z6024,(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u65 Z440 65),Z3651,Z6826,(R u65 Z440 65)⟩,⟨(R Z1256 u26 26),(R Z4714 u112 112),Z7685,(R Z1256 u26 26)⟩,⟨(R u108 Z2166 108),(R Z5405 u86 86),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u113 Z2955 113),Z6140,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z632 15),Z3876,Z7031,(R u15 Z632 15)⟩,⟨(R u84 Z1425 84),Z4851,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2358,(R Z5639 u112 112),Z2358,Z2358⟩,⟨(R u108 Z3107 108),Z6278,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u63 Z3271 63),Z6538,(R u65 Z68 65)⟩,⟨(R u79 Z792 79),Z4172,Z7229,(R u79 Z792 79)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5031,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u49 Z2610 49),(R Z5871 u112 112),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z284,Z3527,Z6696,Z284⟩,⟨Z1082,Z4470,(R Z7522 u88 88),Z1082⟩,⟨(R u40 Z2038 40),Z5186,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2806,(R Z6048 u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u90 Z491 90),Z3719,Z6902,(R u90 Z491 90)⟩,⟨(R u90 Z1318 90),Z4745,Z7793,(R u90 Z1318 90)⟩,⟨Z2182,Z5446,Z2182,Z2182⟩,⟨Z2992,Z6172,Z2992,Z2992⟩⟩,⟨⟨Z693,Z3971,Z7078,Z693⟩,⟨(R Z1468 u30 30),(R Z4885 u112 112),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z5694 u112 112),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u63 Z3140 63),Z6316,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3324,Z6567,(R u65 Z116 65)⟩,⟨(R Z889 u26 26),(R Z4282 u86 86),Z7294,(R Z889 u26 26)⟩,⟨Z1886,(R Z5051 u112 112),Z1886,Z1886⟩,⟨(R (R Z2673 u20 20) u36 36),Z5958,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩⟩,⟨⟨(R u79 Z328 79),Z3559,Z6719,(R u79 Z328 79)⟩,⟨Z1141,Z4548,(R Z7555 u88 88),Z1141⟩,⟨Z2107,(R Z5326 u86 86),Z2107,Z2107⟩,⟨(R u127 Z2852 127),Z6086,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z543 79),Z3767,Z6943,(R u79 Z543 79)⟩,⟨(R u90 Z1334 90),(R Z4784 u86 86),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u108 (R u100 Z2277 100) 108),Z5487,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u63 Z3023 63),Z6203,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z715,Z4008,Z7106,Z715⟩,⟨(R u94 (R u90 Z1539 90) 94),Z4906,(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u49 Z2511 49),Z5736,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R Z3201 u30 30),(R Z6364 u88 88),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u63 Z3238 63),Z6416,(R u65 Z22 65)⟩,⟨(R u79 Z745 79),Z4062,Z7167,(R u79 Z745 79)⟩,⟨(R Z1657 u88 88),Z4953,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2541,(R Z5824 u112 112),Z2541,Z2541⟩⟩,⟨⟨(R u84 Z184 84),Z3433,Z6608,(R u84 Z184 84)⟩,⟨(R u84 Z1005 84),Z4326,(R Z7410 u88 88),(R u84 Z1005 84)⟩,⟨(R u38 Z1933 38),Z5120,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u49 Z2719 49),Z5995,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3619,(R Z6793 u88 88),(R (R Z402 u88 88) u104 104)⟩,⟨Z1192,(R Z4680 u112 112),Z7631,Z1192⟩,⟨Z2143,(R Z5372 u86 86),Z2143,Z2143⟩,⟨Z2912,Z6118,Z2912,Z2912⟩⟩,⟨⟨(R u108 Z604 108),Z3849,Z6981,(R u108 Z604 108)⟩,⟨Z1394,Z4826,Z1394,Z1394⟩,⟨Z2345,Z5605,Z2345,Z2345⟩,⟨Z3082,Z6242,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 Z3258 127),Z6470,(R u1 Z40 1)⟩,⟨(R u15 Z762 15),Z4120,(R Z7202 u88 88),(R u15 Z762 15)⟩,⟨(R Z1763 u102 102),Z4995,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2573 113),Z5852,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3489,Z6663,(R u65 Z237 65)⟩,⟨Z1048,Z4428,(R Z7497 u88 88),Z1048⟩,⟨Z2015,(R Z5168 u112 112),Z2015,Z2015⟩,⟨Z2768,Z6030,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z450 65),Z3690,Z6873,(R u65 Z450 65)⟩,⟨(R u90 Z1262 90),Z4724,Z7744,(R u90 Z1262 90)⟩,⟨Z2170,(R (R Z5413 u86 86) u112 112),Z2170,Z2170⟩,⟨Z2965,Z6154,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z648 79),Z3881,Z7036,(R u79 Z648 79)⟩,⟨(R u84 Z1429 84),(R Z4855 u112 112),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u38 Z2362 38),Z5645,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u108 Z3111 108),Z6288,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩⟩,⟨⟨⟨Z87,(R u127 Z3291 127),Z6547,Z87⟩,⟨(R u49 (R u1 Z827 1) 49),Z4180,Z7253,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5037,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u113 Z2624 113),Z5890,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3533,Z6702,(R (R Z297 u86 86) u102 102)⟩,⟨Z1089,(R Z4498 u112 112),(R Z7528 u88 88),Z1089⟩,⟨(R u40 (R u38 Z2045 38) 40),Z5190,(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,⟨(R u63 Z2821 63),Z6056,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u90 Z501 90),Z3735,Z6914,(R u90 Z501 90)⟩,⟨(R u90 Z1322 90),Z4750,Z7814,(R u90 Z1322 90)⟩,⟨(R Z2212 u44 44),Z5456,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u90 Z3001 90),(R Z6180 u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R Z697 u30 30),Z3980,(R Z7082 u88 88),(R Z697 u30 30)⟩,⟨(R u94 Z1480 94),Z4891,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R (R Z2400 u102 102) u112 112),(R Z5702 u112 112),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u127 Z3162 127),Z6334,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3328,Z6572,(R u65 Z127 65)⟩,⟨Z934,(R Z4296 u86 86),(R Z7310 u88 88),Z934⟩,⟨Z1911,Z5055,Z1911,Z1911⟩,⟨(R u84 Z2682 84),Z5963,(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R u79 Z340 79),Z3575,Z6729,(R u79 Z340 79)⟩,⟨Z1153,Z4624,(R Z7563 u88 88),Z1153⟩,⟨Z2112,(R Z5345 u86 86),Z2112,Z2112⟩,⟨(R u40 Z2865 40),Z6091,(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R u79 Z555 79),Z3793,(R Z6947 u88 88),(R u79 Z555 79)⟩,⟨Z1344,(R Z4791 u86 86),Z1344,Z1344⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z5495 u112 112),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u63 Z3035 63),Z6212,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4026,Z7112,(R u15 Z726 15)⟩,⟨Z1553,Z4915,Z1553,Z1553⟩,⟨(R u49 Z2524 49),Z5741,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u94 Z3213 94),(R Z6372 u88 88),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u63 Z3243 63),Z6436,(R u65 Z27 65)⟩,⟨(R u79 Z749 79),Z4078,Z7171,(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4959,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2545 49),(R Z5834 u112 112),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z194,Z3452,Z6619,Z194⟩,⟨(R u84 Z1012 84),Z4342,Z7430,(R u84 Z1012 84)⟩,⟨(R u40 (R u38 Z1937 38) 40),Z5124,(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨(R u113 Z2733 113),Z6006,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z406,Z3637,(R Z6798 u88 88),Z406⟩,⟨Z1202,(R Z4694 u112 112),Z7646,Z1202⟩,⟨Z2153,(R Z5395 u86 86),Z2153,Z2153⟩,⟨(R u49 Z2930 49),Z6130,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u108 Z610 108),Z3861,Z7000,(R u108 Z610 108)⟩,⟨Z1413,Z4835,Z1413,Z1413⟩,⟨(R u38 Z2350 38),(R Z5628 u112 112),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R Z3094 u44 44),Z6254,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 Z3263 127),Z6482,(R u1 Z44 1)⟩,⟨(R u15 Z766 15),Z4132,(R Z7207 u88 88),(R u15 Z766 15)⟩,⟨(R Z1787 u36 36),Z5004,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2577 113),(R Z5859 u112 112),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z247,Z3496,Z6670,Z247⟩,⟨(R Z1070 u86 86),Z4452,(R Z7502 u88 88),(R Z1070 u86 86)⟩,⟨(R Z2024 u104 104),(R Z5174 u112 112),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2781,Z6035,Z2781,Z2781⟩⟩,⟨⟨Z460,Z3697,(R Z6887 u88 88),Z460⟩,⟨(R u90 Z1268 90),Z4733,Z7756,(R u90 Z1268 90)⟩,⟨(R u108 Z2174 108),(R Z5417 u86 86),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2976,Z6159,Z2976,Z2976⟩⟩,⟨⟨(R u79 Z659 79),Z3895,Z7043,(R u79 Z659 79)⟩,⟨(R u90 (R u84 Z1434 84) 90),Z4876,(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨(R u38 Z2366 38),Z5650,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u108 Z3117 108),Z6298,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u127 Z3297 127),Z6556,(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4254 u86 86),Z7263,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 Z1860 100),Z5041,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2635 113),Z5915,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3542,Z6707,(R u15 Z305 15)⟩,⟨(R Z1098 u30 30),Z4512,(R Z7536 u88 88),(R Z1098 u30 30)⟩,⟨Z2083,(R Z5316 u86 86),Z2083,Z2083⟩,⟨(R u127 Z2834 127),Z6066,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z507,Z3756,Z6929,Z507⟩,⟨(R u94 (R u90 Z1326 90) 94),Z4756,Z7841,(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u108 Z2219 108),Z5461,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u90 Z3006 90),Z6188,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u94 Z705 94),Z3992,(R Z7087 u88 88),(R u94 Z705 94)⟩,⟨Z1499,Z4897,Z1499,Z1499⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5727,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3166 127),Z6342,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨Z146,Z3357,Z6586,Z146⟩,⟨(R Z940 u20 20),(R (R Z4300 u86 86) u112 112),Z7331,(R Z940 u20 20)⟩,⟨(R Z1919 u102 102),(R Z5080 u86 86),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u84 Z2686 84),Z5970,(R u84 Z2686 84),(R u84 Z2686 84)⟩⟩,⟨⟨(R u79 Z346 79),Z3587,Z6736,(R u79 Z346 79)⟩,⟨Z1171,(R Z4636 u112 112),Z7575,Z1171⟩,⟨Z2119,(R Z5350 u86 86),Z2119,Z2119⟩,⟨Z2872,Z6098,Z2872,Z2872⟩⟩,⟨⟨Z565,Z3800,(R Z6955 u88 88),Z565⟩,⟨Z1364,(R (R Z4795 u86 86) u112 112),Z1364,Z1364⟩,⟨Z2302,(R Z5504 u112 112),Z2302,Z2302⟩,⟨(R u127 Z3050 127),Z6222,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4034 u112 112),Z7117,(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z4919,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2528 113),Z5745,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u94 Z3218 94),(R Z6387 u88 88),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u94 Z3223 94),(R Z6395 u88 88),(R u1 Z7 1)⟩,⟨(R u15 Z736 15),Z4040,Z7136,(R u15 Z736 15)⟩,⟨Z1606,(R Z4941 u86 86),Z1606,Z1606⟩,⟨(R u113 Z2533 113),Z5751,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z3395,Z6594,(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z951 84),(R Z4308 u86 86),(R Z7398 u88 88),(R u84 Z951 84)⟩,⟨(R u40 (R u38 Z1926 38) 40),Z5089,(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨(R u84 Z2691 84),Z5980,(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨(R u40 Z369 40),Z3596,(R Z6750 u88 88),(R u40 Z369 40)⟩,⟨(R Z1180 u88 88),Z4656,Z7595,(R Z1180 u88 88)⟩,⟨Z2131,(R Z5365 u86 86),Z2131,Z2131⟩,⟨Z2896,Z6104,Z2896,Z2896⟩⟩,⟨⟨Z586,Z3829,Z6969,Z586⟩,⟨Z1376,Z4801,Z1376,Z1376⟩,⟨Z2326,Z5591,Z2326,Z2326⟩,⟨(R u127 Z3062 127),Z6230,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u127 Z3250 127),Z6448,(R u65 Z32 65)⟩,⟨(R u79 Z754 79),Z4104,(R Z7188 u88 88),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z4983,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2550 49),Z5844,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3460,Z6626,(R u1 Z213 1)⟩,⟨(R u84 Z1020 84),Z4358,Z7484,(R u84 Z1020 84)⟩,⟨(R u38 Z1942 38),Z5140,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u113 Z2745 113),Z6019,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3645,Z6808,(R u1 Z426 1)⟩,⟨Z1235,Z4708,Z7665,Z1235⟩,⟨(R u108 Z2163 108),(R Z5402 u86 86),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u113 Z2947 113),Z6136,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z622 15),Z3873,Z7014,(R u15 Z622 15)⟩,⟨(R u90 (R u84 Z1422 84) 90),(R Z4845 u112 112),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨Z2355,Z5635,Z2355,Z2355⟩,⟨(R u108 Z3100 108),Z6264,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u63 Z3268 63),Z6535,(R u65 Z65 65)⟩,⟨(R u79 Z787 79),Z4160,Z7217,(R u79 Z787 79)⟩,⟨(R u100 Z1798 100),Z5011,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2597 49),Z5868,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u38 Z267 38),Z3517,Z6692,(R u38 Z267 38)⟩,⟨Z1077,Z4464,(R Z7509 u88 88),Z1077⟩,⟨(R u40 (R u38 Z2032 38) 40),(R Z5183 u112 112),(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6043,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R Z483 u26 26),Z3710,Z6898,(R Z483 u26 26)⟩,⟨(R u94 (R u90 Z1315 90) 94),Z4740,Z7766,(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2179,Z5440,Z2179,Z2179⟩,⟨(R Z2987 u26 26),Z6167,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z684,(R Z3958 u112 112),(R Z7054 u88 88),Z684⟩,⟨Z1447,Z4881,Z1447,Z1447⟩,⟨Z2384,Z5662,Z2384,Z2384⟩,⟨(R u63 Z3127 63),Z6311,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3319,Z6563,(R u1 Z103 1)⟩,⟨(R (R Z886 u20 20) u26 26),(R Z4270 u86 86),Z7290,(R (R Z886 u20 20) u26 26)⟩,⟨(R u38 Z1874 38),Z5048,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R (R Z2670 u20 20) u36 36),Z5954,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩⟩,⟨⟨(R u15 Z317 15),Z3551,Z6714,(R u15 Z317 15)⟩,⟨Z1130,Z4542,(R Z7543 u88 88),Z1130⟩,⟨Z2096,(R (R Z5323 u86 86) u112 112),Z2096,Z2096⟩,⟨(R u127 Z2847 127),Z6072,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z524 15),Z3763,Z6936,(R u15 Z524 15)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R Z4764 u112 112),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R u108 (R u100 Z2270 100) 108),(R Z5484 u112 112),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨Z3012,Z6199,Z3012,Z3012⟩⟩,⟨⟨Z712,Z4003,(R Z7094 u88 88),Z712⟩,⟨(R u94 (R u90 Z1533 90) 94),Z4902,(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R Z2477 u44 44),Z5733,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3198,(R Z6356 u88 88),Z3198,Z3198⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 Z3234 63),Z6411,(R u65 Z19 65)⟩,⟨(R u79 Z742 79),Z4048,Z7159,(R u79 Z742 79)⟩,⟨(R Z1630 u30 30),(R Z4949 u86 86),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u113 Z2537 113),(R Z5819 u112 112),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u100 Z180 100),Z3418,Z6599,(R u100 Z180 100)⟩,⟨(R u84 Z999 84),Z4320,(R Z7407 u88 88),(R u84 Z999 84)⟩,⟨(R u38 Z1930 38),(R Z5098 u112 112),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u49 Z2701 49),Z5991,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z390,Z3616,(R Z6779 u88 88),Z390⟩,⟨Z1186,Z4672,Z7622,Z1186⟩,⟨Z2136,(R (R Z5369 u86 86) u112 112),Z2136,Z2136⟩,⟨(R (R Z2909 u88 88) u104 104),Z6112,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u108 Z595 108),Z3843,Z6978,(R u108 Z595 108)⟩,⟨Z1390,Z4810,Z1390,Z1390⟩,⟨Z2342,Z5602,Z2342,Z2342⟩,⟨Z3073,Z6235,Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3254 127),Z6459,(R u1 Z37 1)⟩,⟨(R u15 Z759 15),Z4114,Z7199,(R u15 Z759 15)⟩,⟨(R Z1736 u36 36),Z4988,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2570 113),(R Z5848 u112 112),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3465,Z6659,(R u65 Z227 65)⟩,⟨Z1025,Z4366,(R Z7489 u88 88),Z1025⟩,⟨(R u40 Z1978 40),Z5145,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2757,Z6026,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z441 65),Z3661,Z6827,(R u65 Z441 65)⟩,⟨(R Z1257 u26 26),(R Z4716 u112 112),Z7686,(R Z1257 u26 26)⟩,⟨Z2167,(R (R Z5408 u86 86) u112 112),Z2167,Z2167⟩,⟨(R u113 Z2956 113),Z6146,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z634 15),Z3878,Z7032,(R u15 Z634 15)⟩,⟨Z1426,Z4852,Z1426,Z1426⟩,⟨(R u38 Z2359 38),Z5642,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3108,Z6280,Z3108,Z3108⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u63 Z3272 63),Z6539,(R u65 Z69 65)⟩,⟨(R Z810 u112 112),(R Z4174 u112 112),Z7236,(R Z810 u112 112)⟩,⟨(R u100 Z1847 100),(R Z5032 u112 112),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2621 113),Z5872,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3528,Z6698,(R Z294 u86 86)⟩,⟨Z1083,Z4484,(R Z7523 u88 88),Z1083⟩,⟨(R u40 Z2039 40),(R Z5187 u112 112),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u63 Z2814 63),Z6050,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u90 Z495 90),Z3722,(R Z6903 u88 88),(R u90 Z495 90)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R Z4747 u112 112),Z7804,(R u94 (R u90 Z1319 90) 94)⟩,⟨Z2187,Z5447,Z2187,Z2187⟩,⟨(R u90 Z2995 90),Z6174,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R Z694 u30 30),Z3974,Z7079,(R Z694 u30 30)⟩,⟨(R Z1470 u30 30),Z4886,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2397 u112 112),(R Z5698 u112 112),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u127 Z3151 127),Z6318,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3325,Z6568,(R u65 Z117 65)⟩,⟨(R u90 (R u84 Z904 84) 90),(R Z4284 u86 86),Z7295,(R u90 (R u84 Z904 84) 90)⟩,⟨Z1887,(R Z5052 u112 112),Z1887,Z1887⟩,⟨Z2678,Z5959,Z2678,Z2678⟩⟩,⟨⟨(R u79 Z331 79),Z3560,Z6723,(R u79 Z331 79)⟩,⟨Z1148,Z4550,(R Z7556 u88 88),Z1148⟩,⟨Z2108,(R Z5340 u86 86),Z2108,Z2108⟩,⟨Z2855,Z6087,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z544 79),Z3771,Z6944,(R u79 Z544 79)⟩,⟨(R u90 Z1338 90),(R Z4786 u86 86),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u108 (R u100 Z2282 100) 108),(R Z5490 u112 112),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R u63 Z3024 63),Z6204,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u94 Z716 94),Z4018,Z7108,(R u94 Z716 94)⟩,⟨(R u94 Z1542 94),Z4908,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2513 49),Z5737,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R Z3203 u30 30),(R Z6366 u88 88),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u63 Z3239 63),Z6418,(R u65 Z23 65)⟩,⟨(R u79 Z746 79),Z4064,Z7168,(R u79 Z746 79)⟩,⟨Z1659,Z4954,Z1659,Z1659⟩,⟨(R u49 Z2542 49),(R Z5828 u112 112),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u100 Z185 100),Z3434,Z6615,(R u100 Z185 100)⟩,⟨(R u84 Z1006 84),Z4328,Z7411,(R u84 Z1006 84)⟩,⟨(R u38 Z1934 38),Z5121,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2727 113),Z5996,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3620,(R Z6794 u88 88),(R (R Z403 u88 88) u104 104)⟩,⟨Z1196,Z4684,Z7632,Z1196⟩,⟨Z2144,(R Z5390 u86 86),Z2144,Z2144⟩,⟨(R u49 Z2920 49),Z6120,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u108 Z606 108),Z3854,Z6993,(R u108 Z606 108)⟩,⟨Z1400,Z4827,Z1400,Z1400⟩,⟨Z2347,Z5606,Z2347,Z2347⟩,⟨Z3084,Z6244,Z3084,Z3084⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 Z3259 127),Z6472,(R u1 Z41 1)⟩,⟨(R u15 Z763 15),(R Z4126 u86 86),(R Z7203 u88 88),(R u15 Z763 15)⟩,⟨Z1765,(R Z4998 u112 112),Z1765,Z1765⟩,⟨(R u113 Z2574 113),(R Z5853 u112 112),(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3491,Z6666,(R u65 Z238 65)⟩,⟨Z1063,Z4440,(R Z7498 u88 88),Z1063⟩,⟨Z2016,Z5169,Z2016,Z2016⟩,⟨(R u38 Z2769 38),Z6031,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u65 Z452 65),Z3691,Z6881,(R u65 Z452 65)⟩,⟨(R u90 Z1264 90),Z4728,Z7745,(R u90 Z1264 90)⟩,⟨Z2171,(R (R Z5414 u86 86) u112 112),Z2171,Z2171⟩,⟨Z2966,Z6155,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z656 79),Z3882,Z7038,(R u79 Z656 79)⟩,⟨(R u90 (R u84 Z1431 84) 90),Z4856,(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨(R u38 Z2363 38),(R Z5647 u112 112),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u108 Z3113 108),Z6290,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩⟩,⟨⟨⟨Z88,(R u127 Z3292 127),Z6548,Z88⟩,⟨(R u49 (R u1 Z830 1) 49),Z4184,Z7254,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u100 Z1854 100),(R Z5038 u112 112),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2632 113),Z5891,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3536,Z6703,(R (R Z298 u86 86) u102 102)⟩,⟨Z1092,(R Z4500 u112 112),(R Z7529 u88 88),Z1092⟩,⟨(R u40 (R u38 Z2046 38) 40),Z5192,(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨(R u63 Z2824 63),Z6062,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u90 Z502 90),Z3737,Z6915,(R u90 Z502 90)⟩,⟨(R u90 Z1323 90),(R Z4752 u86 86),Z7817,(R u90 Z1323 90)⟩,⟨(R Z2214 u44 44),Z5457,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3002,Z6182,Z3002,Z3002⟩⟩,⟨⟨Z702,(R Z3986 u86 86),(R Z7083 u88 88),Z702⟩,⟨(R u94 Z1481 94),Z4892,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2401,(R Z5703 u112 112),Z2401,Z2401⟩,⟨(R u127 Z3163 127),Z6335,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3351,Z6578,(R u65 Z128 65)⟩,⟨Z935,(R (R Z4297 u86 86) u112 112),(R Z7311 u88 88),Z935⟩,⟨Z1912,(R Z5073 u86 86),Z1912,Z1912⟩,⟨(R u100 (R u84 Z2683 84) 100),Z5964,(R u100 (R u84 Z2683 84) 100),(R u100 (R u84 Z2683 84) 100)⟩⟩,⟨⟨(R u79 Z341 79),Z3578,Z6730,(R u79 Z341 79)⟩,⟨Z1155,Z4628,(R Z7564 u88 88),Z1155⟩,⟨Z2113,(R Z5346 u86 86),Z2113,Z2113⟩,⟨Z2866,Z6092,Z2866,Z2866⟩⟩,⟨⟨(R u79 Z556 79),Z3794,(R Z6949 u88 88),(R u79 Z556 79)⟩,⟨Z1345,(R Z4792 u86 86),Z1345,Z1345⟩,⟨(R (R u108 Z2291 108) u112 112),(R Z5499 u112 112),(R (R u108 Z2291 108) u112 112),(R (R u108 Z2291 108) u112 112)⟩,⟨(R u63 Z3037 63),Z6218,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4028,Z7114,(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z4916,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2525 113),Z5742,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3214,(R Z6378 u88 88),Z3214,Z3214⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u63 Z3244 63),Z6438,(R u65 Z28 65)⟩,⟨(R u79 Z750 79),Z4080,Z7172,(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z4962 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2546 49),Z5835,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3454,Z6620,(R u1 Z200 1)⟩,⟨(R u84 Z1016 84),Z4344,Z7431,(R u84 Z1016 84)⟩,⟨(R u40 (R u38 Z1938 38) 40),Z5125,(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,⟨(R u113 Z2738 113),Z6008,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3639,(R Z6802 u88 88),(R u1 Z411 1)⟩,⟨(R Z1203 u20 20),(R Z4696 u112 112),Z7649,(R Z1203 u20 20)⟩,⟨Z2154,(R Z5396 u86 86),Z2154,Z2154⟩,⟨(R u49 Z2932 49),Z6131,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z612,Z3863,Z7006,Z612⟩,⟨(R (R Z1415 u20 20) u26 26),Z4836,(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2351,Z5629,Z2351,Z2351⟩,⟨(R Z3095 u44 44),Z6256,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3264,Z6486,(R u1 Z45 1)⟩,⟨(R u15 Z767 15),Z4140,(R Z7211 u88 88),(R u15 Z767 15)⟩,⟨(R Z1788 u36 36),Z5005,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2593,(R Z5863 u112 112),Z2593,Z2593⟩⟩,⟨⟨Z261,Z3498,Z6671,Z261⟩,⟨(R Z1071 u86 86),(R Z4454 u112 112),(R Z7503 u88 88),(R Z1071 u86 86)⟩,⟨(R Z2025 u104 104),Z5175,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2790,Z6036,Z2790,Z2790⟩⟩,⟨⟨Z470,Z3699,Z6889,Z470⟩,⟨Z1274,(R Z4735 u86 86),Z7757,Z1274⟩,⟨(R u108 Z2175 108),Z5431,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2977,Z6162,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z660 79),Z3902,Z7047,(R u79 Z660 79)⟩,⟨(R u90 (R u84 Z1435 84) 90),Z4877,(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨Z2367,Z5656,Z2367,Z2367⟩,⟨Z3119,Z6299,Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u127 Z3299 127),Z6558,(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4256 u86 86),Z7268,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z5043 u112 112),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u113 Z2636 113),Z5918,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3545,Z6710,(R u15 Z308 15)⟩,⟨(R Z1100 u30 30),Z4524,(R Z7537 u88 88),(R Z1100 u30 30)⟩,⟨Z2084,(R Z5319 u86 86),Z2084,Z2084⟩,⟨(R u127 Z2837 127),Z6067,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z512,Z3758,Z6930,Z512⟩,⟨(R u94 (R u90 Z1327 90) 94),Z4757,Z7849,(R u94 (R u90 Z1327 90) 94)⟩,⟨(R u108 Z2223 108),Z5462,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u90 Z3007 90),Z6194,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z708,Z3998,(R Z7089 u88 88),Z708⟩,⟨(R u94 (R u90 Z1527 90) 94),(R Z4898 u112 112),(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5728 u112 112),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3177,Z6344,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3359,Z6587,(R Z162 u20 20)⟩,⟨(R Z941 u20 20),(R Z4301 u86 86),Z7333,(R Z941 u20 20)⟩,⟨(R Z1920 u102 102),(R Z5082 u86 86),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u100 Z2687 100),(R Z5974 u88 88),(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨Z349,Z3589,Z6738,Z349⟩,⟨Z1174,Z4638,Z7577,Z1174⟩,⟨Z2121,(R Z5351 u86 86),Z2121,Z2121⟩,⟨(R u40 Z2875 40),Z6099,(R u40 Z2875 40),(R u40 Z2875 40)⟩⟩,⟨⟨Z567,Z3813,(R Z6956 u88 88),Z567⟩,⟨Z1366,(R Z4796 u86 86),Z1366,Z1366⟩,⟨Z2305,(R Z5505 u112 112),Z2305,Z2305⟩,⟨(R u127 Z3051 127),Z6223,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4036 u112 112),Z7131,(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z4920,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2529 113),(R Z5747 u112 112),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u94 Z3219 94),(R Z6388 u88 88),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40379 ok40379)
