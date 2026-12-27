import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1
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
private def s33544 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17249050873) (lf 9002956955159259398182) (lf 57349)) (node (lf 1319063) (lf 1135020366734786638) (lf 1319063) (lf 1319063)) (node (lf 15369576645) (lf 9298167937122211463254) (lf 15369576645) (lf 15369576645)) (node (lf 15906709733) (lf 7231754255613330292744) (lf 15906709733) (lf 15906709733))) (node (node (lf 9740205143287027277828) (lf 3408175) (lf 8560199078488010473528) (lf 9740205143287027277828)) (node (lf 15637733513) (lf 7084369463003828371480) (lf 15637733513) (lf 15637733513)) (node (lf 1810635) (lf 1098983321835044876) (lf 1810635) (lf 1810635)) (node (lf 13429788193594314408036) (lf 9002893888271801679880) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1224996691971768328) (lf 3539297) (lf 9003074078436385194076) (lf 1224996691971768328)) (node (lf 12685090965) (lf 8265105201110486532124) (lf 12685090965) (lf 12685090965)) (node (lf 958557) (lf 882796792805621798) (lf 958557) (lf 958557)) (node (lf 13724936103172250681444) (lf 8117459182130410602508) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 84122774184073) (lf 1008913529116033048) (lf 84122774184073) (lf 84122774184073)) (node (lf 94905178124558541550665770) (lf 7600923349557583544374) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725718605853) (lf 1004418178778546244) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727732019293) (lf 8707854076080038838292) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 1204363) (lf 3285391) (lf 8117450191423830261802) (lf 1204363)) (node (lf 4362346525) (lf 83572547584016) (lf 4362346525) (lf 4362346525)) (node (lf 118210990497927) (lf 860280996443275272) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257863) (lf 8707529810309797806088) (lf 15638257863) (lf 15638257863))) (node (node (lf 2885787659) (lf 3473723) (lf 8560181066288524214332) (lf 2885787659)) (node (lf 129205167022219) (lf 9298023787849274884120) (lf 129205167022219) (lf 129205167022219)) (node (lf 15906414733) (lf 891794096455729172) (lf 15906414733) (lf 15906414733)) (node (lf 7449960495) (lf 8707908112678497615880) (lf 7449960495) (lf 7449960495))) (node (node (lf 5570453523) (lf 3375473) (lf 5570453523) (lf 5570453523)) (node (lf 65424633258023) (lf 109963377180726) (lf 65424633258023) (lf 65424633258023)) (node (lf 1108007568553951430) (lf 882798991828877354) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712130803) (lf 1044916484390027284) (lf 16712130803) (lf 16712130803))) (node (node (lf 10537361555) (lf 12214362166) (lf 10537361555) (lf 10537361555)) (node (lf 35738222026781) (lf 8043645209526441345082) (lf 35738222026781) (lf 35738222026781)) (node (lf 1135030266232520860) (lf 990900775847247935) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 141304224719069) (lf 882806686598234148) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 9463472261) (lf 3440913) (lf 8560136024794692288562) (lf 9463472261)) (node (lf 15100813457) (lf 117657408552976) (lf 15100813457) (lf 15100813457)) (node (lf 4899512329) (lf 1044940126038065160) (lf 4899512329) (lf 4899512329)) (node (lf 136904835915977) (lf 7305676339897124077576) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 15944059559941) (lf 3342661) (lf 8707755023276515573828) (lf 15944059559941)) (node (lf 16040452263) (lf 8855446045267516456984) (lf 16040452263) (lf 16040452263)) (node (lf 16174932169) (lf 1062972117538930708) (lf 16174932169) (lf 16174932169)) (node (lf 1657395039200706664) (lf 882782497342259212) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 10537312403) (lf 3416479) (lf 10537312403) (lf 10537312403)) (node (lf 35737953558553) (lf 117660629778496) (lf 35737953558553) (lf 35737953558553)) (node (lf 991329) (lf 1062954527366152242) (lf 991329) (lf 991329)) (node (lf 66528306077753) (lf 7231952420594004721684) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 33537050976269) (lf 16107462768) (lf 33537050976269) (lf 33537050976269)) (node (lf 139101174472861) (lf 7896134310629814681664) (lf 139101174472861) (lf 139101174472861)) (node (lf 876645) (lf 1044946171204460618) (lf 876645) (lf 876645)) (node (lf 1007735) (lf 1044942872669356068) (lf 1007735) (lf 1007735)))) (node (node (node (lf 11208302727) (lf 3490079) (lf 9003074055346641010738) (lf 11208302727)) (node (lf 1368103) (lf 7084252369413516525592) (lf 1368103) (lf 1368103)) (node (lf 50033081278475) (lf 882782499154460684) (lf 50033081278475) (lf 50033081278475)) (node (lf 8255266891) (lf 8560117987306438590472) (lf 8255266891) (lf 8255266891))) (node (node (lf 3154239499) (lf 3227987) (lf 8560280150977884684358) (lf 3154239499)) (node (lf 11289668611578869858322) (lf 7600878299267658596380) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1089990970954113218) (lf 115461539381284) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7986896947) (lf 8560117989505461846028) (lf 7986896947) (lf 7986896947))) (node (node (lf 14429659287) (lf 927831143100301328) (lf 14429659287) (lf 14429659287)) (node (lf 16711622839) (lf 123159664394326) (lf 16711622839) (lf 16711622839)) (node (lf 104576584825607806998102042) (lf 1004410481660166204) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8389615707) (lf 8560172037099036901396) (lf 8389615707) (lf 8389615707))) (node (node (lf 121506572181645) (lf 1008913531800387648) (lf 121506572181645) (lf 121506572181645)) (node (lf 11806492703664705601568) (lf 8265105225299742343240) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1925315) (lf 1062970465587028060) (lf 1925315) (lf 1925315)) (node (lf 2023647) (lf 7231952430489609371686) (lf 2023647) (lf 2023647))))) (node (node (node (node (lf 90119) (lf 17249018097) (lf 9003074048749571244070) (lf 90119)) (node (lf 1269911) (lf 1117010368419266646) (lf 1269911) (lf 1269911)) (node (lf 1630279) (lf 105012488036360) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 8559919828922833928200) (lf 15906676933) (lf 15906676933))) (node (node (lf 13490004103) (lf 3227955) (lf 8707854095871248138296) (lf 13490004103)) (node (lf 15637880969) (lf 8855256894083166552088) (lf 15637880969) (lf 15637880969)) (node (lf 13624713357) (lf 122605478903828) (lf 13624713357) (lf 13624713357)) (node (lf 1639378441600868452) (lf 8707754990291166740488) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 9731940489) (lf 3309923) (lf 9731940489) (lf 9731940489)) (node (lf 103366442500244) (lf 9298275991627431346204) (lf 103366442500244) (lf 103366442500244)) (node (lf 958485) (lf 909818390569893926) (lf 958485) (lf 958485)) (node (lf 139104933028069) (lf 8560199054298754662412) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 6789122479188201341064) (lf 1116999920173121560) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 103916399648923) (lf 9150449851752004452406) (lf 103916399648923) (lf 103916399648923)) (node (lf 8389369885) (lf 1044942878508122180) (lf 8389369885) (lf 8389369885)) (node (lf 68727329366109) (lf 9003074038853966594068) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 7158066364012550996100) (lf 3178761) (lf 7453376411968333201450) (lf 7158066364012550996100)) (node (lf 6509830169) (lf 8043465042451602014224) (lf 6509830169) (lf 6509830169)) (node (lf 7896134315035445444742) (lf 846751503112175624) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16577781927) (lf 882780298319003656) (lf 16577781927) (lf 16577781927))) (node (node (lf 9597722763) (lf 3350935) (lf 9002920938456868274236) (lf 9597722763)) (node (lf 1053944578863022218) (lf 9150485864056349065240) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12322920488879339945998) (lf 1004413777510744084) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040943823) (lf 6124985642184786214924) (lf 16040943823) (lf 16040943823))) (node (node (lf 14161191059) (lf 3482023) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855654) (lf 136351656640566) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798001593970114710) (lf 1004418177033715754) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880279) (lf 7453232284685629177876) (lf 16577880279) (lf 16577880279))) (node (node (lf 12550627475) (lf 12885450816) (lf 12550627475) (lf 12550627475)) (node (lf 1423172670715281436) (lf 7896134307331279798330) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 778327) (lf 1044943978019749958) (lf 778327) (lf 778327)) (node (lf 139104664527037) (lf 1044936275599491108) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 13221601413) (lf 3277077) (lf 8117450195821876772914) (lf 13221601413)) (node (lf 303139) (lf 136349106503696) (lf 303139) (lf 303139)) (node (lf 128106595147973) (lf 1098983321566609416) (lf 128106595147973) (lf 128106595147973)) (node (lf 16712016101) (lf 8707628889501600137224) (lf 16712016101) (lf 16712016101))) (node (node (lf 1206980094170578948) (lf 3293511) (lf 9002920942854914785348) (lf 1206980094170578948)) (node (lf 1581231) (lf 9298239960631389061144) (lf 1581231) (lf 1581231)) (node (lf 1646737) (lf 105014769303588) (lf 1646737) (lf 1646737)) (node (lf 1974511) (lf 6936723446222775697420) (lf 1974511) (lf 1974511))) (node (node (lf 10537312389) (lf 3383707) (lf 10537312389) (lf 10537312389)) (node (lf 1405158271937331224) (lf 138551351017536) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 991257) (lf 1098976173398679602) (lf 991257) (lf 991257)) (node (lf 113643749955258445950943288) (lf 8560117993903508357140) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 85835946946058649289785356) (lf 16912769148) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 532543) (lf 8265123235300205346880) (lf 532543) (lf 532543)) (node (lf 942187) (lf 1098989367538212938) (lf 942187) (lf 942187)) (node (lf 909407) (lf 990902974870536228) (lf 909407) (lf 909407)))) (node (node (node (lf 11208417415) (lf 3227941) (lf 8560136028093227171896) (lf 11208417415)) (node (lf 10847144907794593103878) (lf 95667712540696) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12175328519691862294538) (lf 909832137485139980) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846266603) (lf 7305757404690416893960) (lf 16846266603) (lf 16846266603))) (node (node (lf 9731956871) (lf 3490139) (lf 9003074066341757288518) (lf 9731956871)) (node (lf 12550856883) (lf 9150422815860589019164) (lf 12550856883) (lf 12550856883)) (node (lf 8929206034056095482002) (lf 122610311200804) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846332147) (lf 8117414146134136815628) (lf 16846332147) (lf 16846332147))) (node (node (lf 14429642887) (lf 10200834072) (lf 14429642887) (lf 14429642887)) (node (lf 16711688377) (lf 123159932829786) (lf 16711688377) (lf 16711688377)) (node (lf 138003407855771) (lf 990895278490615868) (lf 138003407855771) (lf 138003407855771)) (node (lf 8255135803) (lf 8117459186528457113620) (lf 8255135803) (lf 8255135803))) (node (node (lf 8117288054694580748428) (lf 927851487487967304) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 17248559293) (lf 9298140907827865796680) (lf 17248559293) (lf 17248559293)) (node (lf 8929278100447367282850) (lf 1099000919389798492) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9445859000902036996286) (lf 7748479278952925855782) (lf 9445859000902036996286) (lf 9445859000902036996286))))) (node (node (node (node (lf 1106053) (lf 17248952513) (lf 7231952432688632627242) (lf 1106053)) (node (lf 1237135) (lf 1117012567442522202) (lf 1237135) (lf 1237135)) (node (lf 98531217821735768226848834) (lf 105014501302310) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7986815079) (lf 6272559592575707807752) (lf 7986815079) (lf 7986815079))) (node (node (lf 13490004101) (lf 3424567) (lf 7305793462074738245692) (lf 13490004101)) (node (lf 58827831894059) (lf 9297996766251510611992) (lf 58827831894059) (lf 58827831894059)) (node (lf 1810629) (lf 1004396185324437524) (lf 1810629) (lf 1810629)) (node (lf 16980517101) (lf 8707773004689676255240) (lf 16980517101) (lf 16980517101))) (node (node (lf 1187977) (lf 3228009) (lf 1187977) (lf 1187977)) (node (lf 134153036562580) (lf 109962840309806) (lf 134153036562580) (lf 134153036562580)) (node (lf 7852302357) (lf 1044940128051331110) (lf 7852302357) (lf 7852302357)) (node (lf 1135043461982863588) (lf 9003001976861882023948) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 828750302635278472) (lf 900827138327379996) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 102816351084699) (lf 8265069186607118663734) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709890977949) (lf 1062957271447494724) (lf 123709890977949) (lf 123709890977949)) (node (lf 114852675792889672658419772) (lf 945847186716147748) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 2483101701) (lf 3326217) (lf 9002920928561263624234) (lf 2483101701)) (node (lf 10805813401) (lf 7084252365015470014480) (lf 10805813401) (lf 10805813401)) (node (lf 1646665) (lf 891787499385962504) (lf 1646665) (lf 1646665)) (node (lf 66528037642343) (lf 1044909887320260616) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11476787339) (lf 3473729) (lf 8560280145480326545468) (lf 11476787339)) (node (lf 61026049810471) (lf 8265069170114444247064) (lf 61026049810471) (lf 61026049810471)) (node (lf 16040714439) (lf 990896931314827284) (lf 16040714439) (lf 16040714439)) (node (lf 16040714415) (lf 7305577262904345001996) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161240211) (lf 3342709) (lf 14161240211) (lf 14161240211)) (node (lf 135801968418983) (lf 113262180548666) (lf 135801968418983) (lf 135801968418983)) (node (lf 712729) (lf 882810542271004722) (lf 712729) (lf 712729)) (node (lf 16577650871) (lf 9002758786880050085908) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698373275) (lf 13423370312) (lf 14698373275) (lf 14698373275)) (node (lf 12953559227) (lf 8855419042361449857082) (lf 12953559227) (lf 12953559227)) (node (lf 1827031) (lf 1098987168514957382) (lf 1827031) (lf 1827031)) (node (lf 9445872513900345131196) (lf 891816085010481188) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1006706695) (lf 3375389) (lf 9002902918560800620594) (lf 1006706695)) (node (lf 1368227) (lf 7379562399781945344016) (lf 1368227) (lf 1368227)) (node (lf 128106595147913) (lf 105012755988492) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175145161) (lf 8560090965708674318344) (lf 16175145161) (lf 16175145161))) (node (node (lf 10537246859) (lf 3244363) (lf 9002956971651933814852) (lf 10537246859)) (node (lf 1974465) (lf 113260167282716) (lf 1974465) (lf 1974465)) (node (lf 1080987069697294480) (lf 103360468844580) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 17248952557) (lf 7231889365801174908940) (lf 17248952557) (lf 17248952557))) (node (node (lf 1677910023) (lf 3539327) (lf 1677910023) (lf 1677910023)) (node (lf 12953526455) (lf 123158724870216) (lf 12953526455) (lf 12953526455)) (node (lf 8120770585) (lf 1004410481391730744) (lf 8120770585) (lf 8120770585)) (node (lf 1153058410315284712) (lf 7748479269057321205780) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 86322065875085) (lf 900827140072210486) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581247) (lf 9298167925027583557696) (lf 1581247) (lf 1581247)) (node (lf 1990885) (lf 1044950575089516626) (lf 1990885) (lf 1990885)) (node (lf 2105583) (lf 1099005860212703268) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1122313) (lf 3162407) (lf 7453367412465659838520) (lf 1122313)) (node (lf 15503581351) (lf 109961363914776) (lf 15503581351) (lf 15503581351)) (node (lf 13893197963) (lf 1004418175020449804) (lf 13893197963) (lf 13893197963)) (node (lf 16040943787) (lf 8707709954294892953608) (lf 16040943787) (lf 16040943787))) (node (node (lf 13892706439) (lf 3293533) (lf 9003056054142271029322) (lf 13892706439)) (node (lf 16308986035) (lf 9150449837458353291292) (lf 16308986035) (lf 16308986035)) (node (lf 679957) (lf 134153237332004) (lf 679957) (lf 679957)) (node (lf 16577880243) (lf 7305793435686459179020) (lf 16577880243) (lf 16577880243))) (node (node (lf 13745439023113) (lf 878301993096364056) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526425) (lf 136354475212896) (lf 12953526425) (lf 12953526425)) (node (lf 9224371956933029609626) (lf 891820491177246788) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980598971) (lf 8560199058696801173524) (lf 16980598971) (lf 16980598971))) (node (node (lf 8117414157133615890572) (lf 1008916280780783688) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 614467) (lf 8043744299713359953998) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 1099005867393450088) (lf 7047258181) (lf 7047258181)) (node (lf 8658067553) (lf 7305793449980110340134) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 8117414162626811232298) (lf 1597573)) (node (lf 8191210140627507527822) (lf 1117024659922944112) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 98531217821735768159698950) (lf 666607518017028104) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7986798631) (lf 7453151213295266594824) (lf 7986798631) (lf 7986798631))) (node (node (lf 7379382255801213173892) (lf 3277113) (lf 8707746011679214305340) (lf 7379382255801213173892)) (node (lf 10994736881380117200906) (lf 8043645190834743672856) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1810573) (lf 846758100181942292) (lf 1810573) (lf 1810573)) (node (lf 7584211051) (lf 9002956938666584981512) (lf 7584211051) (lf 7584211051))) (node (node (lf 3422724115) (lf 3244397) (lf 3422724115) (lf 3422724115)) (node (lf 65424767508531) (lf 131953073193006) (lf 65424767508531) (lf 65424767508531)) (node (lf 5839052823) (lf 1098983323579875366) (lf 5839052823) (lf 5839052823)) (node (lf 8121147447) (lf 828743699055018004) (lf 8121147447) (lf 8121147447))) (node (node (lf 6107144219) (lf 1116999920441557020) (lf 6107144219) (lf 6107144219)) (node (lf 9224227824150620029082) (lf 8855446061760190873654) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16980386013) (lf 1099000917779185732) (lf 16980386013) (lf 16980386013)) (node (lf 139105067245789) (lf 1062942977795899428) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 4630618117) (lf 3293453) (lf 6936804531906789441586) (lf 4630618117)) (node (lf 10805780625) (lf 102264245534736) (lf 10805780625) (lf 10805780625)) (node (lf 7047028807) (lf 1004418174752014344) (lf 7047028807) (lf 7047028807)) (node (lf 13282160193960349040712) (lf 8560036922513145774088) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 13624500363) (lf 3178821) (lf 9003056046445689634876) (lf 13624500363)) (node (lf 11745452199) (lf 9150548914451132366872) (lf 11745452199) (lf 11745452199)) (node (lf 1843407) (lf 1044916484390510612) (lf 1843407) (lf 1843407)) (node (lf 70926084186217) (lf 8707529812508821061644) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1946361877) (lf 3539321) (lf 1946361877) (lf 1946361877)) (node (lf 9076653869361651925142) (lf 136351925076026) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120885321) (lf 909832140035276850) (lf 8120885321) (lf 8120885321)) (node (lf 66528440295481) (lf 7231925398996240449556) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 33537051025429) (lf 14631067738) (lf 33537051025429) (lf 33537051025429)) (node (lf 16980091067) (lf 7600959383852160712768) (lf 16980091067) (lf 16980091067)) (node (lf 12987084341976450695200) (lf 990902981514461258) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9445872510601273245884) (lf 1098981670956531748) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 2617434119) (lf 3522845) (lf 8560280139982768406578) (lf 2617434119)) (node (lf 160535408844834) (lf 8265069165716397735952) (lf 160535408844834) (lf 160535408844834)) (node (lf 15638012041) (lf 860285394758287372) (lf 15638012041) (lf 15638012041)) (node (lf 8255283307) (lf 7231952413996934955016) (lf 8255283307) (lf 8255283307))) (node (node (lf 702640716170477700) (lf 3359055) (lf 9003056050843736145988) (lf 702640716170477700)) (node (lf 1466419) (lf 131951865233436) (lf 1466419) (lf 1466419)) (node (lf 63228026183699) (lf 108864469516324) (lf 63228026183699) (lf 63228026183699)) (node (lf 2105585) (lf 8707664920497642422284) (lf 2105585) (lf 2105585))) (node (node (lf 5838921751) (lf 819744752043212816) (lf 5838921751) (lf 5838921751)) (node (lf 12953526455) (lf 119860592590926) (lf 12953526455) (lf 12953526455)) (node (lf 67626206978123) (lf 1062972119954849848) (lf 67626206978123) (lf 67626206978123)) (node (lf 1153058410315186360) (lf 7305793440084505690132) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 88521223348365) (lf 900827140743299136) (lf 88521223348365) (lf 88521223348365)) (node (lf 1581121) (lf 8043708267617806041160) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 1098993770618060882) (lf 1990887) (lf 1990887)) (node (lf 2056431) (lf 7231925408891845099558) (lf 2056431) (lf 2056431)))) (node (node (node (lf 9739988966106397196292) (lf 3162411) (lf 8707746009480191049784) (lf 9739988966106397196292)) (node (lf 1515687) (lf 123155503644696) (lf 1515687) (lf 1515687)) (node (lf 129207314800843) (lf 1044940126306500620) (lf 129207314800843) (lf 129207314800843)) (node (lf 9224444023324234301610) (lf 7748515291257270468616) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9346855575561) (lf 3408225) (lf 9003056058540317540434) (lf 9346855575561)) (node (lf 16443187379) (lf 9298059818845317169180) (lf 16443187379) (lf 16443187379)) (node (lf 7852417093) (lf 860288695038050342) (lf 7852417093) (lf 7852417093)) (node (lf 9224480056519836713138) (lf 8560172032700990390284) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3825410069) (lf 927848735823216664) (lf 3825410069) (lf 3825410069)) (node (lf 1531963) (lf 138555109113976) (lf 1531963) (lf 1531963)) (node (lf 68725987057755) (lf 909834883244310596) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846250171) (lf 8560235087493820203028) (lf 16846250171) (lf 16846250171))) (node (node (lf 778267) (lf 1008919577168183374) (lf 778267) (lf 778267)) (node (lf 1663171) (lf 9150593980134220103758) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 5460866824533992112136) (lf 7315693605) (lf 7315693605)) (node (lf 8658034753) (lf 8707745999584586399782) (lf 8658034753) (lf 8658034753)))))) (node (node (node (node (node (lf 90117) (lf 17249050865) (lf 8707854085975643488294) (lf 90117)) (node (lf 1319055) (lf 981902379597906006) (lf 1319055) (lf 1319055)) (node (lf 13490495621) (lf 9150593986731289870426) (lf 13490495621) (lf 13490495621)) (node (lf 16443580645) (lf 7305541231908302716936) (lf 16443580645) (lf 16443580645))) (node (node (lf 9731907719) (lf 3506479) (lf 9002920936257845018680) (lf 9731907719)) (node (lf 1515657) (lf 7379517368183718068248) (lf 1515657) (lf 1515657)) (node (lf 1941707) (lf 1098955282677751820) (lf 1941707) (lf 1941707)) (node (lf 1639371844329750628) (lf 7453376393276635529224) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 9731956877) (lf 3162467) (lf 9003074085033454960744) (lf 9731956877)) (node (lf 16443220153) (lf 8265123215508996046876) (lf 16443220153) (lf 16443220153)) (node (lf 761877) (lf 1004410480183771174) (lf 761877) (lf 761877)) (node (lf 139104933028083) (lf 8560181039900245147660) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 88520954912905) (lf 1080953530968047640) (lf 88520954912905) (lf 88520954912905)) (node (lf 94905178124558541550665754) (lf 8043645207327418089526) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389402717) (lf 990899682979577924) (lf 8389402717) (lf 8389402717)) (node (lf 68727732019261) (lf 9003001981259928535060) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 1335435) (lf 3293443) (lf 8560172049193664806954) (lf 1335435)) (node (lf 6509830173) (lf 6715299469142098378768) (lf 6509830173) (lf 6509830173)) (node (lf 127008023109831) (lf 860285394489851912) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911047) (lf 9002677715489687502856) (lf 16040911047) (lf 16040911047))) (node (node (lf 5033271307) (lf 3506491) (lf 8707755018878469062716) (lf 5033271307)) (node (lf 837765199679471754) (lf 7896107267041817853976) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 15906611341) (lf 1004411578487455764) (lf 15906611341) (lf 15906611341)) (node (lf 7449927727) (lf 9003056017858387312648) (lf 7449927727) (lf 7449927727))) (node (node (lf 10134659219) (lf 3408241) (lf 10134659219) (lf 10134659219)) (node (lf 65424633258007) (lf 113261912113206) (lf 65424633258007) (lf 65424633258007)) (node (lf 999917328870719638) (lf 1004410480452206634) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16712130791) (lf 1098959680723779604) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537361547) (lf 12483584058) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311931) (lf 8265006138411358617658) (lf 68723839311931) (lf 68723839311931)) (node (lf 1826911) (lf 990900782491205702) (lf 1826911) (lf 1826911)) (node (lf 141304224719037) (lf 909828284765110308) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 10000343173) (lf 3457297) (lf 8707709977384637136946) (lf 10000343173)) (node (lf 15101075617) (lf 119856431841296) (lf 15101075617) (lf 15101075617)) (node (lf 57729259970569) (lf 1044909887320743944) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712016103) (lf 7453250292487068925960) (lf 16712016103) (lf 16712016103))) (node (node (lf 9887580933094851559428) (lf 3162439) (lf 9002902928456405270596) (lf 9887580933094851559428)) (node (lf 16040452239) (lf 9150593950447406153752) (lf 16040452239) (lf 16040452239)) (node (lf 16175079631) (lf 1098983322371915796) (lf 16175079631) (lf 16175079631)) (node (lf 132507192107241) (lf 990868890009763852) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 86321931657349) (lf 3506557) (lf 86321931657349) (lf 86321931657349)) (node (lf 66524816023607) (lf 123158187999296) (lf 66524816023607) (lf 66524816023607)) (node (lf 794649) (lf 1062972119552196658) (lf 794649) (lf 794649)) (node (lf 8121131065) (lf 7453313349478921994260) (lf 8121131065) (lf 8121131065))) (node (node (lf 51129237020685) (lf 16643981347) (lf 51129237020685) (lf 51129237020685)) (node (lf 16980091037) (lf 8265069192104676802624) (lf 16980091037) (lf 16980091037)) (node (lf 942181) (lf 1062960575552520266) (lf 942181) (lf 942181)) (node (lf 1007727) (lf 1062957271447273508) (lf 1007727) (lf 1007727)))) (node (node (node (lf 13355786375) (lf 3522847) (lf 7231970454783723536440) (lf 13355786375)) (node (lf 30239724199943) (lf 7600761203478323494936) (lf 30239724199943) (lf 30239724199943)) (node (lf 12175328519692063694914) (lf 1004410478438940684) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8255266859) (lf 8707691939896383438856) (lf 8255266859) (lf 8255266859))) (node (node (lf 3154239495) (lf 3293529) (lf 8707854103567829532742) (lf 3154239495)) (node (lf 11289920815357227327522) (lf 9150404801462079504412) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 981902380672499858) (lf 122609640030244) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8255332403) (lf 9002839847275296391180) (lf 8255332403) (lf 8255332403))) (node (node (lf 12282159251) (lf 1080953530431176720) (lf 12282159251) (lf 12282159251)) (node (lf 136901614297241) (lf 131955757547606) (lf 136901614297241) (lf 136901614297241)) (node (lf 121510733439179) (lf 891816086688284732) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615675) (lf 8707745989688981749780) (lf 8389615675) (lf 8389615675))) (node (node (lf 121508719730837) (lf 1080969474624847936) (lf 121508719730837) (lf 121508719730837)) (node (lf 11806492703664705568800) (lf 9150548940839411433544) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1925283) (lf 1062972122370768988) (lf 1925283) (lf 1925283)) (node (lf 2023615) (lf 8117396146029278461990) (lf 2023615) (lf 2023615))))) (node (node (node (node (lf 155655) (lf 17249018081) (lf 7231925411090868355114) (lf 155655)) (node (lf 1269903) (lf 1135024766928781398) (lf 1269903) (lf 1269903)) (node (lf 47834058006599) (lf 122605479125012) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443547845) (lf 8707493781512778776584) (lf 16443547845) (lf 16443547845))) (node (node (lf 9731907717) (lf 3277107) (lf 9003002001051137835064) (lf 9731907717)) (node (lf 127555698213000) (lf 7084387477402337886232) (lf 127555698213000) (lf 127555698213000)) (node (lf 15906611403) (lf 860278798225293332) (lf 15906611403) (lf 15906611403)) (node (lf 139104396091627) (lf 9002902895471056437256) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9731940489) (lf 3342691) (lf 9731940489) (lf 9731940489)) (node (lf 134153036562610) (lf 100067235512366) (lf 134153036562610) (lf 134153036562610)) (node (lf 7852499013) (lf 945860936248999974) (lf 7852499013) (lf 7852499013)) (node (lf 16980582645) (lf 9002956940865608237068) (lf 16980582645) (lf 16980582645))) (node (node (lf 720660063086346376) (lf 1135014318682636312) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 138001394393267) (lf 7896107283534492270646) (lf 138001394393267) (lf 138001394393267)) (node (lf 12839492374438441861148) (lf 1044942872669577284) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 68727329366077) (lf 828753594659684388) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1089541) (lf 3211529) (lf 8560181056392919564330) (lf 1089541)) (node (lf 4362346513) (lf 8264825971336519286800) (lf 4362346513) (lf 4362346513)) (node (lf 8486430125394151096454) (lf 882810539452432392) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15503777959) (lf 891787497707962376) (lf 15503777959) (lf 15503777959))) (node (node (lf 10403029131) (lf 3375425) (lf 8117513251714218213436) (lf 10403029131)) (node (lf 8633913991695749628042) (lf 9298059816646293913624) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12322920488879339913230) (lf 945860935041040404) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040943791) (lf 6789068428839538032652) (lf 16040943791) (lf 16040943791))) (node (node (lf 12013723795) (lf 3506545) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 138550679928886) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 794711) (lf 1004423674591936554) (lf 794711) (lf 794711)) (node (lf 16577880247) (lf 7748380189865518874644) (lf 16577880247) (lf 16577880247))) (node (node (lf 14698111123) (lf 13087801408) (lf 14698111123) (lf 14698111123)) (node (lf 1423205656265465914) (lf 8265069188806141919290) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 778319) (lf 1044943972181205062) (lf 778319) (lf 778319)) (node (lf 139104664395965) (lf 1062950674377408548) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 13221666949) (lf 3293461) (lf 8560172053591711318066) (lf 13221666949)) (node (lf 319523) (lf 138548129792016) (lf 319523) (lf 319523)) (node (lf 110514274869385) (lf 1098953083654496264) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241481) (lf 6936777487219280986120) (lf 15638241481) (lf 15638241481))) (node (node (lf 1206980094371930116) (lf 3342663) (lf 8117513256112264724548) (lf 1206980094371930116)) (node (lf 1433745) (lf 100066027552796) (lf 1433745) (lf 1433745)) (node (lf 1974497) (lf 105015306240036) (lf 1974497) (lf 1974497)) (node (lf 16175177961) (lf 7231871351402665394188) (lf 16175177961) (lf 16175177961))) (node (node (lf 702645114753925252) (lf 3408255) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1405189058732695606) (lf 113263120072776) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 8120967241) (lf 882806686598291512) (lf 8120967241) (lf 8120967241)) (node (lf 136905775554793) (lf 8707691946493453205524) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 85837127537679366701088780) (lf 1008913530592428078) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 516155) (lf 9298140903429819285568) (lf 516155) (lf 516155)) (node (lf 106994141370981130044981282) (lf 990907379560972370) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 115457138689183988937637950) (lf 1098993765584617508) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 13355901063) (lf 3260709) (lf 8707709980683172020280) (lf 13355901063)) (node (lf 10847144912192639614982) (lf 100065759117336) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99740291233317385788735498) (lf 909804096918732812) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726091) (lf 7453331357280361742344) (lf 15906726091) (lf 15906726091))) (node (node (lf 11745222795) (lf 3539291) (lf 8560280153176907939914) (lf 11745222795)) (node (lf 12282388627) (lf 7379562406379015110684) (lf 12282388627) (lf 12282388627)) (node (lf 761939) (lf 127556167467044) (lf 761939) (lf 761939)) (node (lf 16443662547) (lf 8560136003903971360780) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429905047) (lf 10939990040) (lf 14429905047) (lf 14429905047)) (node (lf 1515673) (lf 131956025983066) (lf 1515673) (lf 1515673)) (node (lf 9224371956933029675210) (lf 1044940129527726140) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599027) (lf 8560181044298291658772) (lf 16980599027) (lf 16980599027))) (node (node (lf 8117414157133615939732) (lf 963880284506996808) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9445602264933595545760) (lf 8855446071655795523656) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1876069) (lf 1062977068226936936) (lf 1876069) (lf 1876069)) (node (lf 2105473) (lf 8117414160427787976742) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1138821) (lf 17248821441) (lf 7453313361573549899818) (lf 1138821)) (node (lf 1564823) (lf 1080987068958376032) (lf 1564823) (lf 1564823)) (node (lf 98530627489893313900199942) (lf 107764958093380) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047274567) (lf 6789068426640514777096) (lf 7047274567) (lf 7047274567))) (node (node (lf 10268844169) (lf 3506487) (lf 7748515319844572790844) (lf 10268844169)) (node (lf 10994520702000933650442) (lf 7379562404179991855128) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1941701) (lf 860285395295158292) (lf 1941701) (lf 1941701)) (node (lf 16980484325) (lf 9002920909869565952008) (lf 16980484325) (lf 16980484325))) (node (node (lf 1319057) (lf 3309929) (lf 1319057) (lf 1319057)) (node (lf 1499191) (lf 113261375242286) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 1044926379995160614) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 8707908114877520871436) (lf 2023543) (lf 2023543))) (node (node (lf 828750302635262088) (lf 963877533110681628) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 138001260109995) (lf 9150512902146787754038) (lf 138001260109995) (lf 138001260109995)) (node (lf 16980353243) (lf 1062972120760156228) (lf 16980353243) (lf 16980353243)) (node (lf 114852675792889672658288700) (lf 990883183660941348) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 4630585349) (lf 3178765) (lf 8560280135584721895466) (lf 4630585349)) (node (lf 10805813393) (lf 8264843985735028801552) (lf 10805813393) (lf 10805813393)) (node (lf 4899528773) (lf 909832137216704520) (lf 4899528773) (lf 4899528773)) (node (lf 62129454243913) (lf 1062924286098178056) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 13624270987) (lf 3506497) (lf 8707854098070271393852) (lf 13624270987)) (node (lf 11142112669538808283150) (lf 9150512885654113337368) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 13893165199) (lf 990873288258060308) (lf 13893165199) (lf 13893165199)) (node (lf 8855513644349823500462) (lf 7453151215494289850380) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14161436819) (lf 3252619) (lf 14161436819) (lf 14161436819)) (node (lf 135801968320663) (lf 119859250413626) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510272585) (lf 882803389875388466) (lf 6510272585) (lf 6510272585)) (node (lf 9150697582724241866934) (lf 6789167512429386874900) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 8043618171440365453450) (lf 13825761358) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115557187741) (lf 9150566947541339553850) (lf 106115557187741) (lf 106115557187741)) (node (lf 1827023) (lf 945866985240674378) (lf 1827023) (lf 1827023)) (node (lf 9445872513900345000124) (lf 990895278289027108) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1543577607) (lf 3391773) (lf 8560199075189475590194) (lf 1543577607)) (node (lf 1400995) (lf 8265006115321614434320) (lf 1400995) (lf 1400995)) (node (lf 15638012101) (lf 76972189581324) (lf 15638012101) (lf 15638012101)) (node (lf 16712016073) (lf 8707664918298619166728) (lf 16712016073) (lf 16712016073))) (node (node (lf 86321394720901) (lf 3260747) (lf 8560280149878373056580) (lf 86321394720901)) (node (lf 1974417) (lf 117658213859356) (lf 1974417) (lf 1974417)) (node (lf 6107619411) (lf 107764957872164) (lf 6107619411) (lf 6107619411)) (node (lf 1974509) (lf 7453250294686092181516) (lf 1974509) (lf 1974509))) (node (node (lf 3691192343) (lf 1335363) (lf 3691192343) (lf 3691192343)) (node (lf 1515703) (lf 131954818023496) (lf 1515703) (lf 1515703)) (node (lf 12691900407449786056728) (lf 1004418177973239864) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 9445854497302812360888) (lf 8117414150532183326740) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 103914386186389) (lf 963870386754863158) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564859) (lf 9150666030031676768320) (lf 1564859) (lf 1564859)) (node (lf 1876163) (lf 1044957723190165586) (lf 1876163) (lf 1876163)) (node (lf 2105567) (lf 1099008059235991588) (lf 2105567) (lf 2105567)))) (node (node (node (lf 13745036271623) (lf 3227943) (lf 7748515317645549535288) (lf 13745036271623)) (node (lf 12282290311) (lf 113259898847256) (lf 12282290311) (lf 12282290311)) (node (lf 15772377291) (lf 990896930777956364) (lf 15772377291) (lf 15772377291)) (node (lf 16846250187) (lf 9002857859474782650376) (lf 16846250187) (lf 16846250187))) (node (node (lf 13892968591) (lf 3342685) (lf 9003074068540780544074) (lf 13892968591)) (node (lf 8929061901273685835922) (lf 7600959364060951412764) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6241804357) (lf 134148203995172) (lf 6241804357) (lf 6241804357)) (node (lf 16846315731) (lf 7453367388276404027404) (lf 16846315731) (lf 16846315731))) (node (node (lf 31338296188949) (lf 864780748853870616) (lf 31338296188949) (lf 31338296188949)) (node (lf 16711688377) (lf 138553498501216) (lf 16711688377) (lf 16711688377)) (node (lf 9224371956382669815962) (lf 891820484734795844) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846315739) (lf 8707773011286746021908) (lf 16846315739) (lf 16846315739))) (node (node (lf 270363) (lf 1117002671837872200) (lf 270363) (lf 270363)) (node (lf 680003) (lf 8265105228598277226574) (lf 680003) (lf 680003)) (node (lf 7047258149) (lf 1099008064269221996) (lf 7047258149) (lf 7047258149)) (node (lf 8658067521) (lf 7453367402570055188518) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 1138823) (lf 3195139) (lf 8560136020396645777450) (lf 1138823)) (node (lf 1318945) (lf 1117024662070427760) (lf 1318945) (lf 1318945)) (node (lf 118211393167559) (lf 1004384089891045384) (lf 118211393167559) (lf 118211393167559)) (node (lf 6912794663) (lf 7748299118475156291592) (lf 6912794663) (lf 6912794663))) (node (node (lf 1138699) (lf 3326265) (lf 9002893916859104002108) (lf 1138699)) (node (lf 102816082649227) (lf 8265006119719660945432) (lf 102816082649227) (lf 102816082649227)) (node (lf 1941645) (lf 882810540257738772) (lf 1941645) (lf 1941645)) (node (lf 7584211047) (lf 8560280116893024223240) (lf 7584211047) (lf 7584211047))) (node (node (lf 5570207763) (lf 3309933) (lf 5570207763) (lf 5570207763)) (node (lf 31339772698647) (lf 136351119769646) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116164807) (lf 860285396771553322) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986896983) (lf 846758097832935444) (lf 7986896983) (lf 7986896983))) (node (node (lf 3959644179) (lf 11678277678) (lf 3959644179) (lf 3959644179)) (node (lf 9224227824150619963546) (lf 9150593966940080570422) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101304989) (lf 909835989198389318) (lf 15101304989) (lf 15101304989)) (node (lf 139105067245757) (lf 846774590507466788) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 2483200005) (lf 3326221) (lf 7231952437086679138354) (lf 2483200005)) (node (lf 12953329817) (lf 105562780467216) (lf 12953329817) (lf 12953329817)) (node (lf 4899528713) (lf 990896930509520904) (lf 4899528713) (lf 4899528713)) (node (lf 13282196222757368004680) (lf 9002758780282980319240) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 7453250302387237781643) (lf 3195205) (lf 9003074060844199149628) (lf 7453250302387237781643)) (node (lf 11745452175) (lf 9298122867041077215256) (lf 11745452175) (lf 11745452175)) (node (lf 1974479) (lf 1044957719029415956) (lf 1974479) (lf 1974479)) (node (lf 1657386792662171752) (lf 9002677717688710758412) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10182728842672787832836) (lf 3187075) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9076653869361651826838) (lf 138550948364346) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5839069209) (lf 990896933328093234) (lf 5839069209) (lf 5839069209)) (node (lf 70926621122665) (lf 7748434233061047418900) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 33537051025421) (lf 15033720928) (lf 33537051025421) (lf 33537051025421)) (node (lf 139100906021021) (lf 8265042170506912530496) (lf 139100906021021) (lf 139100906021021)) (node (lf 15101304993) (lf 990902975072010314) (lf 15101304993) (lf 15101304993)) (node (lf 1056891) (lf 891820483057057828) (lf 1056891) (lf 1056891)))) (node (node (node (lf 4765048839) (lf 3359007) (lf 9003001997752602951730) (lf 4765048839)) (node (lf 1315106069256880132) (lf 9150512881256066826256) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1044945627757707400) (lf 860288693293219852) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7315742795) (lf 7305739390291907379208) (lf 7315742795) (lf 7315742795))) (node (node (lf 1171471) (lf 3457359) (lf 9003074065242245660740) (lf 1171471)) (node (lf 32439284424723) (lf 136349911810076) (lf 32439284424723) (lf 32439284424723)) (node (lf 102158438020456222074355730) (lf 108858027065380) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1990771) (lf 9002812825677532119052) (lf 1990771) (lf 1990771))) (node (node (lf 10268893331) (lf 864780748316999696) (lf 10268893331) (lf 10268893331)) (node (lf 106115288719513) (lf 123159127523406) (lf 106115288719513) (lf 106115288719513)) (node (lf 51133398212635) (lf 1098983324787834936) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153058410180968632) (lf 7453367392674450538516) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 103914654638229) (lf 963875884313002048) (lf 103914654638229) (lf 103914654638229)) (node (lf 11806208975238779568160) (lf 8265069196502723313736) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1892547) (lf 1099000918718709842) (lf 1892547) (lf 1892547)) (node (lf 2056415) (lf 8707664934791293583398) (lf 2056415) (lf 2056415)))) (node (node (node (lf 9740205138888510980100) (lf 3244331) (lf 9002893914660080746552) (lf 9740205138888510980100)) (node (lf 1368201) (lf 131951596797976) (lf 1368201) (lf 1368201)) (node (lf 129206509461643) (lf 1044912086343999500) (lf 129206509461643) (lf 129206509461643)) (node (lf 1941613) (lf 8117450172732132589576) (lf 1941613) (lf 1941613))) (node (node (lf 18143082815497) (lf 3473761) (lf 9003074072938827055186) (lf 18143082815497)) (node (lf 12685041813) (lf 7896134290838605381660) (lf 12685041813) (lf 12685041813)) (node (lf 5570600981) (lf 860290894061338662) (lf 5570600981) (lf 5570600981)) (node (lf 2007157) (lf 8707745985290935238668) (lf 2007157) (lf 2007157))) (node (node (lf 31338296188937) (lf 963859940656201752) (lf 31338296188937) (lf 31338296188937)) (node (lf 33539064487979) (lf 9150422830154240180278) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332555816989) (lf 1004413780731969604) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846119099) (lf 8707809040083765051412) (lf 16846119099) (lf 16846119099))) (node (node (lf 188431) (lf 1008919579315667022) (lf 188431) (lf 188431)) (node (lf 1728707) (lf 9298167932724164952142) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 630578717038575624) (lf 7852564549) (lf 7852564549)) (node (lf 8657969249) (lf 9002893904764476096550) (lf 8657969249) (lf 8657969249)))))) (node (node (node (node (node (lf 155653) (lf 17249050849) (lf 9003001991155533185062) (lf 155653)) (node (lf 1564833) (lf 1008923977362178134) (lf 1564833) (lf 1564833)) (node (lf 15369543813) (lf 9298167939321234718810) (lf 15369543813) (lf 15369543813)) (node (lf 15638241477) (lf 7748263089678137262088) (lf 15638241477) (lf 15638241477))) (node (node (lf 10268778631) (lf 3522863) (lf 9002956965054864048184) (lf 10268778631)) (node (lf 1908921) (lf 7600878297068635340824) (lf 1908921) (lf 1908921)) (node (lf 1663117) (lf 105013292859412) (lf 1663117) (lf 1663117)) (node (lf 1639378441600868458) (lf 8117459179931387346952) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 9731956873) (lf 3195235) (lf 9731956873) (lf 9731956873)) (node (lf 16443187349) (lf 9298140883638609985564) (lf 16443187349) (lf 16443187349)) (node (lf 958533) (lf 891817740720455718) (lf 958533) (lf 958533)) (node (lf 16712114419) (lf 8707754992490189996044) (lf 16712114419) (lf 16712114419))) (node (node (lf 101715631349909) (lf 1080971123154092056) (lf 101715631349909) (lf 101715631349909)) (node (lf 94905178124558541550600218) (lf 8265006136212335362102) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510321693) (lf 990899676537126980) (lf 6510321693) (lf 6510321693)) (node (lf 70926889558125) (lf 8707908119275567382548) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1335443) (lf 3318163) (lf 8707746001783609655338) (lf 1335443)) (node (lf 2214797329) (lf 7084234350616960499728) (lf 2214797329) (lf 2214797329)) (node (lf 118211393151111) (lf 860288693024784392) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040911015) (lf 828737101985251336) (lf 16040911015) (lf 16040911015))) (node (node (lf 2885902347) (lf 3522875) (lf 8117477222917199183932) (lf 2885902347)) (node (lf 1053944579064422562) (lf 8043681219631762702360) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1062970471896088716) (lf 909832138022010900) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7449731119) (lf 9003074032256896827400) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403094675) (lf 3441009) (lf 10403094675) (lf 10403094675)) (node (lf 65424633159703) (lf 123157516910646) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108007568553951382) (lf 891806191083634730) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712130775) (lf 6936723450620822208532) (lf 16712130775) (lf 16712130775))) (node (node (lf 12550643867) (lf 12482797626) (lf 12550643867) (lf 12550643867)) (node (lf 68723570860061) (lf 9150449853951027707962) (lf 68723570860061) (lf 68723570860061)) (node (lf 794719) (lf 990900776048754758) (lf 794719) (lf 794719)) (node (lf 141304224653501) (lf 945857082320945188) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 13221568645) (lf 3490065) (lf 7305793456577180106802) (lf 13221568645)) (node (lf 8265006124671490523280) (lf 123154966773776) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 7047028745) (lf 1062954524547579912) (lf 7047028745) (lf 7047028745)) (node (lf 15638257865) (lf 8117333079141820743688) (lf 15638257865) (lf 15638257865))) (node (node (lf 1206973497100812292) (lf 3211591) (lf 8117477227315245695044) (lf 1206973497100812292)) (node (lf 96218744414351) (lf 9298167903037351002136) (lf 96218744414351) (lf 96218744414351)) (node (lf 1843401) (lf 1099000914557960212) (lf 1843401) (lf 1843401)) (node (lf 16175194349) (lf 1044912086343516172) (lf 16175194349) (lf 16175194349))) (node (node (lf 10537345173) (lf 3539325) (lf 10537345173) (lf 10537345173)) (node (lf 66524279136281) (lf 131954281152576) (lf 66524279136281) (lf 66524279136281)) (node (lf 991305) (lf 1098976173398417458) (lf 991305) (lf 991305)) (node (lf 70926621024313) (lf 7748461254658811691028) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 51131384569877) (lf 16644333688) (lf 51131384569877) (lf 51131384569877)) (node (lf 1135012671898730652) (lf 9150512907644345892928) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 876647) (lf 1062972121162809418) (lf 876647) (lf 876647)) (node (lf 1007711) (lf 1098986069003108388) (lf 1007711) (lf 1007711)))) (node (node (node (lf 11208351879) (lf 3178789) (lf 7305757431078695960632) (lf 11208351879)) (node (lf 56628540203047) (lf 8264843990133075312664) (lf 56628540203047) (lf 56628540203047)) (node (lf 12175256455500754599946) (lf 891817738975625228) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7181262891) (lf 9002839845076273135624) (lf 7181262891) (lf 7181262891))) (node (node (lf 5301985295) (lf 3359067) (lf 8707908146763358076998) (lf 5301985295)) (node (lf 11289920813158002606098) (lf 7600896313666168111132) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1089988771729391762) (lf 120959097602084) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7718199347) (lf 7231970430594467725324) (lf 7718199347) (lf 7718199347))) (node (node (lf 14429642899) (lf 1116982327450206224) (lf 14429642899) (lf 14429642899)) (node (lf 1581241) (lf 136353804124246) (lf 1581241) (lf 1581241)) (node (lf 138003542139091) (lf 909830485197799484) (lf 138003542139091) (lf 138003542139091)) (node (lf 8255332443) (lf 9002893894868871446548) (lf 8255332443) (lf 8255332443))) (node (node (lf 121508719730829) (lf 1116998271643877440) (lf 121508719730829) (lf 121508719730829)) (node (lf 12953559225) (lf 8265123239698251857992) (lf 12953559225) (lf 12953559225)) (node (lf 1990851) (lf 1098999268176199772) (lf 1990851) (lf 1990851)) (node (lf 1958111) (lf 7231970444888118886438) (lf 1958111) (lf 1958111))))) (node (node (node (node (lf 155659) (lf 17249018049) (lf 9002812842170206535722) (lf 155659)) (node (lf 1564827) (lf 1008926176385433690) (lf 1564827) (lf 1564827)) (node (lf 56630151028807) (lf 105013293342740) (lf 56630151028807) (lf 56630151028807)) (node (lf 1099008067021611204) (lf 9002641686692668473352) (lf 1099008067021611204) (lf 1099008067021611204))) (node (node (lf 10268778629) (lf 3309875) (lf 8707908139066776682552) (lf 10268778629)) (node (lf 1400875) (lf 7379535382582227583000) (lf 1400875) (lf 1400875)) (node (lf 14832722061) (lf 1004393986301149204) (lf 14832722061) (lf 14832722061)) (node (lf 16980484331) (lf 8117477194329896861704) (lf 16980484331) (lf 16980484331))) (node (node (lf 10805715085) (lf 3178857) (lf 10805715085) (lf 10805715085)) (node (lf 134152768077972) (lf 102266258800686) (lf 134152768077972) (lf 134152768077972)) (node (lf 6241689621) (lf 990896932522786854) (lf 6241689621) (lf 6241689621)) (node (lf 16712114405) (lf 8560280119092047478796) (lf 16712114405) (lf 16712114405))) (node (node (lf 828750302635278484) (lf 10940022812) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 103916399583387) (lf 8043681236124437119030) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101305051) (lf 1044957722250641476) (lf 15101305051) (lf 15101305051)) (node (lf 68727329235005) (lf 846767993437601828) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 872488965) (lf 3227913) (lf 8560199070791429079082) (lf 872488965)) (node (lf 6509830161) (lf 9150269686876188377104) (lf 6509830161) (lf 6509830161)) (node (lf 8486466154191170060422) (lf 882780300131205128) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266164902) (lf 909801896485879816) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476770955) (lf 3408193) (lf 8560235109484052758588) (lf 11476770955)) (node (lf 1433647) (lf 7896134288639582126104) (lf 1433647) (lf 1433647)) (node (lf 13893198023) (lf 945837291984273428) (lf 13893198023) (lf 13893198023)) (node (lf 16040911055) (lf 6936642381429482881036) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161207443) (lf 3539313) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 105565599039546) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 712777) (lf 1044940128319766570) (lf 712777) (lf 712777)) (node (lf 16577781975) (lf 8117315071340380995604) (lf 16577781975) (lf 16577781975))) (node (node (lf 12550627467) (lf 13423108168) (lf 12550627467) (lf 12550627467)) (node (lf 1423205656064114716) (lf 9298086856935755857978) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1843423) (lf 1062958376529264710) (lf 1843423) (lf 1843423)) (node (lf 139104127525053) (lf 1098979471933243428) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 882786900221427845) (lf 3424537) (lf 8707746006181656166450) (lf 882786900221427845)) (node (lf 352291) (lf 7084369458605781860368) (lf 352291) (lf 352291)) (node (lf 15638012103) (lf 860268902083624972) (lf 15638012103) (lf 15638012103)) (node (lf 136905372803273) (lf 7231925392399170682888) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 86321394720907) (lf 3162443) (lf 8560235113882099269700) (lf 86321394720907)) (node (lf 1974447) (lf 105563585773596) (lf 1974447) (lf 1974447)) (node (lf 1843345) (lf 105015708942372) (lf 1843345) (lf 1843345)) (node (lf 16175177961) (lf 8117315066942334484492) (lf 16175177961) (lf 16175177961))) (node (node (lf 1237015) (lf 3473791) (lf 1237015) (lf 1237015)) (node (lf 1405189058262908952) (lf 117661166649416) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 6510157849) (lf 882810542673657912) (lf 6510157849) (lf 6510157849)) (node (lf 141303956283625) (lf 7231970434992514236436) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 85837127663781805736280084) (lf 1116999921649516590) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516151) (lf 8855446067257749012544) (lf 516151) (lf 516151)) (node (lf 1892581) (lf 990907373118521426) (lf 1892581) (lf 1892581)) (node (lf 2105595) (lf 1044956066809085988) (lf 2105595) (lf 2105595)))) (node (node (node (lf 13356032135) (lf 3309861) (lf 9002857885863061717048) (lf 13356032135)) (node (lf 12282355879) (lf 102264782405656) (lf 12282355879) (lf 12282355879)) (node (lf 14698537163) (lf 945860934504169484) (lf 14698537163) (lf 14698537163)) (node (lf 15906726059) (lf 8117414143935113560072) (lf 15906726059) (lf 15906726059))) (node (node (lf 13892706443) (lf 3178845) (lf 9003002010946742485066) (lf 13892706443)) (node (lf 16308953267) (lf 7600923335263932383260) (lf 16308953267) (lf 16308953267)) (node (lf 680005) (lf 129755190755364) (lf 680005) (lf 680005)) (node (lf 16443662515) (lf 8707709956493916209164) (lf 16443662515) (lf 16443662515))) (node (node (lf 7896026202252887867526) (lf 10201096216) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 2039993) (lf 138553095848026) (lf 2039993) (lf 2039993)) (node (lf 8191345281055680184474) (lf 1062952873400983612) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599019) (lf 8707754996888236507156) (lf 16980599019) (lf 16980599019))) (node (node (lf 8117414157133615939724) (lf 981894683016511560) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 565315) (lf 9150593976835685220424) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 1099005865245966440) (lf 7315726437) (lf 7315726437)) (node (lf 8658067577) (lf 8707709970787567370278) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 1204357) (lf 9482761497348356702400) (lf 8560118005998136262698) (lf 1204357)) (node (lf 1826967) (lf 1117015865977405536) (lf 1826967) (lf 1826967)) (node (lf 98531217785703672605851654) (lf 860264503768612872) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274535) (lf 6936642379230459625480) (lf 7047274535) (lf 7047274535))) (node (node (lf 13490069641) (lf 3522871) (lf 8117450201319434911804) (lf 13490069641)) (node (lf 10994736881380318601250) (lf 7600923333064909127704) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1613965) (lf 1004403881905946644) (lf 1613965) (lf 1613965)) (node (lf 1135039063399416036) (lf 8117513223126915891208) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1204243) (lf 3178861) (lf 1204243) (lf 1204243)) (node (lf 31339772796967) (lf 117659421818926) (lf 31339772796967) (lf 31339772796967)) (node (lf 5839151175) (lf 1062954526560845862) (lf 5839151175) (lf 5839151175)) (node (lf 8121147507) (lf 9003056020057410568204) (lf 8121147507) (lf 8121147507))) (node (node (lf 1269787) (lf 1008913529384468508) (lf 1269787) (lf 1269787)) (node (lf 7010609527555859234970) (lf 9298086854736732602422) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 14832853149) (lf 1098986074036666436) (lf 14832853149) (lf 14832853149)) (node (lf 114852675792889672121417788) (lf 828755793682972708) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1409392645) (lf 3195149) (lf 8707908131370195288106) (lf 1409392645)) (node (lf 12953329821) (lf 95667175669776) (lf 12953329821) (lf 12953329821)) (node (lf 57729259987013) (lf 909801897895477256) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642313) (lf 1098953083654012936) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11476885643) (lf 3522881) (lf 9003002003250161090620) (lf 11476885643)) (node (lf 11142328850567594852366) (lf 9298086838244058185752) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8781650092016033906830) (lf 1004423673115541524) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974385) (lf 8117234002149041668108) (lf 1974385) (lf 1974385))) (node (node (lf 1220629) (lf 3424633) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 123157785346106) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120967255) (lf 1004410480989077554) (lf 8120967255) (lf 8120967255)) (node (lf 2039929) (lf 7231889370199221420052) (lf 2039929) (lf 2039929))) (node (node (lf 1286173) (lf 14362632278) (lf 1286173) (lf 1286173)) (node (lf 139101174472891) (lf 9298167921729048674362) (lf 139101174472891) (lf 139101174472891)) (node (lf 1843297) (lf 945866978798223434) (lf 1843297) (lf 1843297)) (node (lf 9445872513899808129212) (lf 1044938474622779428) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 2617319431) (lf 3473693) (lf 9002920932959310135346) (lf 2617319431)) (node (lf 1466531) (lf 9150449830861283524624) (lf 1466531) (lf 1466531)) (node (lf 13490495625) (lf 860278797688422412) (lf 13490495625) (lf 13490495625)) (node (lf 9150666052579048063176) (lf 9002812823478508863496) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10537279629) (lf 3293515) (lf 9003002007648207601732) (lf 10537279629)) (node (lf 16174817425) (lf 119857237147676) (lf 16174817425) (lf 16174817425)) (node (lf 7718264915) (lf 107758515421220) (lf 7718264915) (lf 7718264915)) (node (lf 17248952553) (lf 6936777489418304241676) (lf 17248952553) (lf 17248952553))) (node (node (lf 5838675991) (lf 734170311808974864) (lf 5838675991) (lf 5838675991)) (node (lf 12416639129) (lf 136352864600136) (lf 12416639129) (lf 12416639129)) (node (lf 1794139) (lf 990893079265796152) (lf 1794139) (lf 1794139)) (node (lf 1153058410315284664) (lf 8560136008302017871892) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 121506572230805) (lf 1116999922186387510) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564855) (lf 9298276011418640646208) (lf 1564855) (lf 1564855)) (node (lf 1876131) (lf 1062964973599031378) (lf 1876131) (lf 1876131)) (node (lf 2105535) (lf 7231889380094826070054) (lf 2105535) (lf 2105535)))) (node (node (node (lf 40133315338247) (lf 3309863) (lf 8117450199120411656248) (lf 40133315338247)) (node (lf 15503646887) (lf 117657945423896) (lf 15503646887) (lf 15503646887)) (node (lf 14698504331) (lf 990868890211549196) (lf 14698504331) (lf 14698504331)) (node (lf 16846250155) (lf 7305793433487435923464) (lf 16846250155) (lf 16846250155))) (node (node (lf 7600842263877932630150) (lf 3318163) (lf 9003002015344788996178) (lf 7600842263877932630150)) (node (lf 12685090995) (lf 8043681221830785957916) (lf 12685090995) (lf 12685090995)) (node (lf 7852499027) (lf 860280998456541222) (lf 7852499027) (lf 7852499027)) (node (lf 16846315699) (lf 7748515293456293724172) (lf 16846315699) (lf 16846315699))) (node (node (lf 31337759285257) (lf 878307490654584856) (lf 31337759285257) (lf 31337759285257)) (node (lf 136902151184537) (lf 136355548954736) (lf 136902151184537) (lf 136902151184537)) (node (lf 1810525) (lf 1004411581708681284) (lf 1810525) (lf 1810525)) (node (lf 16846315707) (lf 9002920916466635718676) (lf 16846315707) (lf 16846315707))) (node (node (lf 778273) (lf 1135017070347386952) (lf 778273) (lf 778273)) (node (lf 1614019) (lf 9298122896727891165262) (lf 1614019) (lf 1614019)) (node (lf 7852630117) (lf 1099008059235991647) (lf 7852630117) (lf 7852630117)) (node (lf 8658034801) (lf 7748515307749944885286) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 7305793452179133595690) (lf 1204359)) (node (lf 2214830105) (lf 1135043458626453624) (lf 2214830105) (lf 2214830105)) (node (lf 113812943986823) (lf 105012487553032) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040927463) (lf 8117233999950018412552) (lf 16040927463) (lf 16040927463))) (node (node (lf 1006739467) (lf 3359035) (lf 7453376421863937851452) (lf 1006739467)) (node (lf 129205167055019) (lf 8855301930079440338968) (lf 129205167055019) (lf 129205167055019)) (node (lf 15906611397) (lf 882786897200971796) (lf 15906611397) (lf 15906611397)) (node (lf 7584211023) (lf 8707854069482969071624) (lf 7584211023) (lf 7584211023))) (node (node (lf 3422740499) (lf 3342701) (lf 3422740499) (lf 3422740499)) (node (lf 65424767508503) (lf 102266795671606) (lf 65424767508503) (lf 65424767508503)) (node (lf 118211661586583) (lf 860288695306485802) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986896951) (lf 882786895388770324) (lf 7986896951) (lf 7986896951))) (node (node (lf 6107389979) (lf 11677491246) (lf 6107389979) (lf 6107389979)) (node (lf 9224227823600260169882) (lf 9150666024534118629430) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103322218653) (lf 909835982755938374) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105067180221) (lf 1098976173398310948) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 4630683653) (lf 3375377) (lf 9002839868166017318962) (lf 4630683653)) (node (lf 15100813465) (lf 109960827043856) (lf 15100813465) (lf 15100813465)) (node (lf 57729259986953) (lf 990866691188293640) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282196226605860044872) (lf 6789167505832317108232) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1155085) (lf 3227973) (lf 8117459212916736180292) (lf 1155085)) (node (lf 16040452267) (lf 8265123213309972791320) (lf 16040452267) (lf 16040452267)) (node (lf 1695889) (lf 1062954525352886292) (lf 1695889) (lf 1695889)) (node (lf 1657395039200723052) (lf 828739301008506892) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 86321931657363) (lf 3219847) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076653868811560468630) (lf 109964048269376) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120885273) (lf 1004423675128807474) (lf 8120885273) (lf 8120885273)) (node (lf 70926621122617) (lf 9002812830075578630164) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 18143888187405) (lf 15033172035) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953559197) (lf 9150485886046581620800) (lf 12953559197) (lf 12953559197)) (node (lf 1153045214564941984) (lf 1004423676739420234) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1056879) (lf 945863679390810148) (lf 1056879) (lf 1056879)))) (node (node (node (lf 9597689991) (lf 3440927) (lf 8707908135768241799218) (lf 9597689991)) (node (lf 1315106069256880132) (lf 85772107743256) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1663051) (lf 860290892316508172) (lf 1663051) (lf 1663051)) (node (lf 7315742763) (lf 7453313342881852227592) (lf 7315742763) (lf 7315742763))) (node (node (lf 3154255887) (lf 3490127) (lf 8117477228414757322822) (lf 3154255887)) (node (lf 63225878470707) (lf 138548935098396) (lf 63225878470707) (lf 63225878470707)) (node (lf 133605361377491) (lf 111063492804644) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986913395) (lf 7231952416195958210572) (lf 7986913395) (lf 7986913395))) (node (node (lf 10268893319) (lf 900809545336029200) (lf 10268893319) (lf 10268893319)) (node (lf 136902151184567) (lf 136353267253326) (lf 136902151184567) (lf 136902151184567)) (node (lf 104576584825608357357961242) (lf 882810542942093372) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056315) (lf 7748515297854340235284) (lf 2056315) (lf 2056315))) (node (node (lf 121506840682645) (lf 981890282822516800) (lf 121506840682645) (lf 121506840682645)) (node (lf 11806492703664705601592) (lf 9298086864632337252424) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1892515) (lf 1044956072647655516) (lf 1892515) (lf 1892515)) (node (lf 2056383) (lf 9002812839971183280166) (lf 2056383) (lf 2056383)))) (node (node (node (lf 9740205143286557491204) (lf 3309867) (lf 8560181064089500958776) (lf 9740205143286557491204)) (node (lf 1908903) (lf 136349643374616) (lf 1908903) (lf 1908903)) (node (lf 8634058124478159274122) (lf 1062954524816015372) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930667) (lf 8560172030501967134728) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1224996691971784716) (lf 3490145) (lf 8707908158857985982556) (lf 1224996691971784716)) (node (lf 16443220147) (lf 8265069172313467502620) (lf 16443220147) (lf 16443220147)) (node (lf 7852417045) (lf 882796790993641510) (lf 7852417045) (lf 7852417045)) (node (lf 8389566579) (lf 9002893890470824935436) (lf 8389566579) (lf 8389566579))) (node (node (lf 3825410057) (lf 963877532842246168) (lf 3825410057) (lf 3825410057)) (node (lf 32439015923739) (lf 9297996782744185028662) (lf 32439015923739) (lf 32439015923739)) (node (lf 8389369947) (lf 945863686705791044) (lf 8389369947) (lf 8389369947)) (node (lf 2072701) (lf 9002956945263654748180) (lf 2072701) (lf 2072701))) (node (node (lf 86441664369572614215221262) (lf 1080977171206242382) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1613893) (lf 8265123247394833252438) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 6789032397843495747592) (lf 7852564517) (lf 7852564517)) (node (lf 8657969217) (lf 9002902911963730853926) (lf 8657969217) (lf 8657969217)))))) (node (node (node (node (node (lf 548869) (lf 17249050817) (lf 9003056034351061729318) (lf 548869)) (node (lf 1826977) (lf 1080981569252753494) (lf 1826977) (lf 1826977)) (node (lf 1026930679425286276) (lf 9150666047623862812768) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443613413) (lf 8117197971152999383048) (lf 16443613413) (lf 16443613413))) (node (node (lf 110511187370119) (lf 3162419) (lf 8560280143281303289912) (lf 110511187370119)) (node (lf 1908873) (lf 8264961083723387158552) (lf 1908873) (lf 1908873)) (node (lf 14832722117) (lf 81370236092436) (lf 14832722117) (lf 14832722117)) (node (lf 1639378441399517284) (lf 8560181037701221892104) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 88520417976457) (lf 3228003) (lf 88520417976457) (lf 88520417976457)) (node (lf 16443220117) (lf 9298167905236374257692) (lf 16443220117) (lf 16443220117)) (node (lf 565269) (lf 909832139229970470) (lf 565269) (lf 565269)) (node (lf 16980549875) (lf 9002902897670079692812) (lf 16980549875) (lf 16980549875))) (node (node (lf 101715094446217) (lf 1116976278525206552) (lf 101715094446217) (lf 101715094446217)) (node (lf 103916399648939) (lf 8855301946572114755638) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725987057693) (lf 1004423676336767044) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926889492541) (lf 9003056024455457079316) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 1597587) (lf 3350935) (lf 9002893906963499352106) (lf 1597587)) (node (lf 4362346521) (lf 7379382255796850196496) (lf 4362346521) (lf 4362346521)) (node (lf 8486466157489772093634) (lf 860290892048072712) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16577781959) (lf 846751500763168776) (lf 16577781959) (lf 16577781959))) (node (node (lf 5033517067) (lf 3277117) (lf 8560199080687033729084) (lf 5033517067)) (node (lf 1053937981793255562) (lf 8265042148516679974936) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1695823) (lf 909808494965243924) (lf 1695823) (lf 1695823)) (node (lf 16175194347) (lf 666609713080860684) (lf 16175194347) (lf 16175194347))) (node (node (lf 12013707411) (lf 3457393) (lf 12013707411) (lf 12013707411)) (node (lf 93694038668630720082395158) (lf 131953610063926) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1108007568553853078) (lf 909832139498405930) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712130743) (lf 7231871355800711905300) (lf 16712130743) (lf 16712130743))) (node (node (lf 14698127515) (lf 12886237248) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311901) (lf 8043681238323460374586) (lf 68723839311901) (lf 68723839311901)) (node (lf 778331) (lf 1004423676470984774) (lf 778331) (lf 778331)) (node (lf 139104664527069) (lf 990893079265738788) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 10000375941) (lf 3522833) (lf 7748515314347014651954) (lf 10000375941)) (node (lf 1335331) (lf 131951059927056) (lf 1335331) (lf 1335331)) (node (lf 13490512069) (lf 1062972116733624328) (lf 13490512069) (lf 13490512069)) (node (lf 136904835899593) (lf 8560054936911655288840) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1206980094371930122) (lf 3227975) (lf 8560199085085080240196) (lf 1206980094371930122)) (node (lf 8781505959233624260750) (lf 9150666008041444212760) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1974473) (lf 105014500835364) (lf 1974473) (lf 1974473)) (node (lf 16175194345) (lf 1098955282677268492) (lf 16175194345) (lf 16175194345))) (node (node (lf 10268876933) (lf 3359103) (lf 10268876933) (lf 10268876933)) (node (lf 66524816023577) (lf 136352327729216) (lf 66524816023577) (lf 66524816023577)) (node (lf 598041) (lf 1098983324385181746) (lf 598041) (lf 598041)) (node (lf 8121032761) (lf 8117396136133673811988) (lf 8121032761) (lf 8121032761))) (node (node (lf 51131384569869) (lf 16643981379) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564735) (lf 9298086860234290741312) (lf 1564735) (lf 1564735)) (node (lf 942183) (lf 1098989372571549770) (lf 942183) (lf 942183)) (node (lf 974959) (lf 1044943972181000228) (lf 974959) (lf 974959)))) (node (node (node (lf 13355835527) (lf 3195173) (lf 7748479288848530505784) (lf 13355835527)) (node (lf 10846928735012479320070) (lf 9297861658262689251352) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12175328513094792527882) (lf 891789698409218060) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040960235) (lf 7231970428395444469768) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731956875) (lf 3391835) (lf 9003056051943247773766) (lf 9731956875)) (node (lf 11289920815357025861650) (lf 8264979100320919928860) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1089990970752647314) (lf 120952655151140) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577896691) (lf 7305757406889440149516) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282159239) (lf 878287699444989976) (lf 12282159239) (lf 12282159239)) (node (lf 12953526425) (lf 138552827412566) (lf 12953526425) (lf 12953526425)) (node (lf 121510733439131) (lf 1004418178241675324) (lf 121510733439131) (lf 121510733439131)) (node (lf 8255332411) (lf 7453376399873705295892) (lf 8255332411) (lf 8255332411))) (node (node (lf 6936696433977169445004) (lf 1116999922857476160) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12953559201) (lf 9150566955237920948296) (lf 12953559201) (lf 12953559201)) (node (lf 1990819) (lf 1098999263142862940) (lf 1990819) (lf 1990819)) (node (lf 1958079) (lf 7453331373773036159014) (lf 1958079) (lf 1958079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17248952545) (lf 6936804527508742930474) (lf 77978150488493595035746308)) (node (lf 1826971) (lf 1080983768276009050) (lf 1826971) (lf 1826971)) (node (lf 43435608825863) (lf 12818571300) (lf 43435608825863) (lf 43435608825863)) (node (lf 7449944167) (lf 666607514057605128) (lf 7449944167) (lf 7449944167))) (node (node (lf 110511187370117) (lf 3359031) (lf 9003074058645175894072) (lf 110511187370117)) (node (lf 32438747488267) (lf 7896044216647034552344) (lf 32438747488267) (lf 32438747488267)) (node (lf 15906463885) (lf 860280997248581652) (lf 15906463885) (lf 15906463885)) (node (lf 139104396091621) (lf 8560199052099731406856) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1187981) (lf 3211625) (lf 1187981) (lf 1187981)) (node (lf 134153036513428) (lf 105564793733166) (lf 134153036513428) (lf 134153036513428)) (node (lf 7852498965) (lf 1004423674323501094) (lf 7852498965) (lf 7852498965)) (node (lf 16980549861) (lf 8707854071681992327180) (lf 16980549861) (lf 16980549861))) (node (node (lf 828746454143238280) (lf 864780749122306076) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 138001394393259) (lf 9150485880549023481910) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103322218715) (lf 1062957277017636932) (lf 139103322218715) (lf 139103322218715)) (node (lf 68726792364093) (lf 882796790993436708) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1409359877) (lf 3293449) (lf 8707773023381373927466) (lf 1409359877)) (node (lf 6510092321) (lf 85771570872336) (lf 6510092321) (lf 6510092321)) (node (lf 8486466157489704943750) (lf 891817738707189768) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1908841) (lf 990866690986508296) (lf 1908841) (lf 1908841))) (node (node (lf 13624254603) (lf 3440961) (lf 9002956967253887303740) (lf 13624254603)) (node (lf 25841409253391) (lf 8043708241229526974488) (lf 25841409253391) (lf 25841409253391)) (node (lf 13893197967) (lf 1004418175557320724) (lf 13893197967) (lf 13893197967)) (node (lf 16040911023) (lf 7231790286609372577804) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013756563) (lf 3277173) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730988573316399126) (lf 109963645616186) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 991319) (lf 1098983323848310826) (lf 991319) (lf 991319)) (node (lf 16577781943) (lf 8707610881700160389140) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698111115) (lf 13422362691) (lf 14698111115) (lf 14698111115)) (node (lf 1423205656265465884) (lf 8265105217603160948794) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1827035) (lf 1062972120894373958) (lf 1827035) (lf 1827035)) (node (lf 9445872513900345131228) (lf 882808885621522468) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1105927) (lf 3277083) (lf 9002893911361545863218) (lf 1105927)) (node (lf 417827) (lf 9150404794865009737744) (lf 417827) (lf 417827)) (node (lf 13490512009) (lf 666609717040283660) (lf 13490512009) (lf 13490512009)) (node (lf 16712081641) (lf 8117369107938839773192) (lf 16712081641) (lf 16712081641))) (node (node (lf 9731940491) (lf 3195211) (lf 8707809066472044118084) (lf 9731940491)) (node (lf 1581201) (lf 109961632350236) (lf 1581201) (lf 1581201)) (node (lf 16175079625) (lf 105015977410596) (lf 16175079625) (lf 16175079625)) (node (lf 17248952557) (lf 9002758782482003574796) (lf 17248952557) (lf 17248952557))) (node (node (lf 1677910035) (lf 3506559) (lf 1677910035) (lf 1677910035)) (node (lf 1405189058732695576) (lf 119860189937736) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 8120967193) (lf 882806688410271800) (lf 8120967193) (lf 8120967193)) (node (lf 136905641238713) (lf 7453331363877431509012) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 85837127663780156267462668) (lf 878307492667850806) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516143) (lf 9150593972437638709312) (lf 516143) (lf 516143)) (node (lf 1925349) (lf 1004423677276291154) (lf 1925349) (lf 1925349)) (node (lf 2105591) (lf 1062977062656868388) (lf 2105591) (lf 2105591)))) (node (node (node (lf 7305658333200028598407) (lf 3326245) (lf 7305793459875714990136) (lf 7305658333200028598407)) (node (lf 11745419399) (lf 105563317338136) (lf 11745419399) (lf 11745419399)) (node (lf 15772278987) (lf 945832893937762316) (lf 15772278987) (lf 15772278987)) (node (lf 16040943819) (lf 8560136001704948105224) (lf 16040943819) (lf 16040943819))) (node (node (lf 11745222791) (lf 3277149) (lf 8707908148962381332554) (lf 11745222791)) (node (lf 12550824083) (lf 8265006121918684200988) (lf 12550824083) (lf 12550824083)) (node (lf 958547) (lf 129757338239012) (lf 958547) (lf 958547)) (node (lf 16577880275) (lf 9002857861673805905932) (lf 16577880275) (lf 16577880275))) (node (node (lf 1253401) (lf 13087473688) (lf 1253401) (lf 1253401)) (node (lf 16711622809) (lf 131956428636256) (lf 16711622809) (lf 16711622809)) (node (lf 9224371956933029675162) (lf 1098983325056270396) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599003) (lf 8117477200926966628372) (lf 16980599003) (lf 16980599003))) (node (node (lf 8117414155484147122316) (lf 1008916278633300040) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 581699) (lf 9298167929425630068808) (lf 581699) (lf 581699)) (node (lf 7852597349) (lf 1099005860212703327) (lf 7852597349) (lf 7852597349)) (node (lf 8658067569) (lf 9002857875967457067046) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 1335429) (lf 3162371) (lf 7231970447087142141994) (lf 1335429)) (node (lf 1564815) (lf 1135030264486920288) (lf 1564815) (lf 1564815)) (node (lf 98531217821732469624815622) (lf 860268901815189512) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927719) (lf 7231790284410349322248) (lf 7449927719) (lf 7449927719))) (node (node (lf 13490135177) (lf 3211577) (lf 8560172059089269456956) (lf 13490135177)) (node (lf 10994736874783047434250) (lf 7896071238244798824472) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1941725) (lf 860290892853379092) (lf 1941725) (lf 1941725)) (node (lf 1957999) (lf 8560235080896750436360) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 3195245) (lf 1543675923) (lf 1543675923)) (node (lf 31339772796951) (lf 123156980039726) (lf 31339772796951) (lf 31339772796951)) (node (lf 7986667591) (lf 1062972118746890278) (lf 7986667591) (lf 7986667591)) (node (lf 8121147479) (lf 9003074034455920082956) (lf 8121147479) (lf 8121147479))) (node (node (lf 3959660571) (lf 1080953531236483100) (lf 3959660571) (lf 3959660571)) (node (lf 9224227824150620029098) (lf 8265105215404137693238) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139103053766813) (lf 1098986069003329604) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067245805) (lf 909820588183601188) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 2483134469) (lf 3244301) (lf 9003074050948594499626) (lf 2483134469)) (node (lf 15100813469) (lf 100065222246416) (lf 15100813469) (lf 15100813469)) (node (lf 40136939708425) (lf 945860934235734024) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282196226605860044900) (lf 7231871349203642138632) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 13624369291) (lf 3547567) (lf 8707908141265799938108) (lf 13624369291)) (node (lf 11142328850567594819598) (lf 8265105198911463276568) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1695945) (lf 1044940126843371540) (lf 1695945) (lf 1695945)) (node (lf 62129856946281) (lf 8559955859918876213260) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1946329107) (lf 3449251) (lf 1946329107) (lf 1946329107)) (node (lf 9076653869361651925158) (lf 131953878499386) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510272537) (lf 891810589130145842) (lf 6510272537) (lf 6510272537)) (node (lf 8121147497) (lf 8560054943508725055508) (lf 8121147497) (lf 8121147497))) (node (node (lf 15944730714125) (lf 14362894422) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685107357) (lf 9298276008120105762874) (lf 12685107357) (lf 12685107357)) (node (lf 8657838173) (lf 1004418179181199434) (lf 8657838173) (lf 8657838173)) (node (lf 9335178535360133824700) (lf 1062952873400696868) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4764803079) (lf 3490077) (lf 9002956961756329164850) (lf 4764803079)) (node (lf 160531180961796) (lf 9150485859658302554128) (lf 160531180961796) (lf 160531180961796)) (node (lf 128106595131529) (lf 860280996711710732) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925227) (lf 6936804508817045258248) (lf 1925227) (lf 1925227))) (node (node (lf 10537246853) (lf 3342667) (lf 8707908145663846449220) (lf 10537246853)) (node (lf 131954281660560) (lf 123155772080156) (lf 131954281660560) (lf 131954281660560)) (node (lf 63227757748243) (lf 122608700391460) (lf 63227757748243) (lf 63227757748243)) (node (lf 1974505) (lf 7231925394598193938444) (lf 1974505) (lf 1974505))) (node (node (lf 3691175955) (lf 10939924496) (lf 3691175955) (lf 3691175955)) (node (lf 16711622839) (lf 138551887888456) (lf 16711622839) (lf 16711622839)) (node (lf 51133398278219) (lf 1044940129259290680) (lf 51133398278219) (lf 51133398278219)) (node (lf 1121531563521933496) (lf 8707709960891962720276) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 103914386186381) (lf 864793393975787578) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564847) (lf 7896134315027861192776) (lf 1564847) (lf 1564847)) (node (lf 1925351) (lf 1062972121699680338) (lf 1925351) (lf 1925351)) (node (lf 2056439) (lf 7453250308979743342630) (lf 2056439) (lf 2056439)))) (node (node (node (lf 40133852274697) (lf 3326247) (lf 8560172056890246201400) (lf 40133852274697)) (node (lf 8486322024707295297670) (lf 119856968712216) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15772246155) (lf 1004423672578670604) (lf 15772246155) (lf 15772246155)) (node (lf 15772246187) (lf 7453367386077380771848) (lf 15772246187) (lf 15772246187))) (node (node (lf 1187857) (lf 3375457) (lf 8707908153360427843666) (lf 1187857)) (node (lf 12416606357) (lf 8265042150715703230492) (lf 12416606357) (lf 12416606357)) (node (lf 6241804309) (lf 860285396503117862) (lf 6241804309) (lf 6241804309)) (node (lf 16309182643) (lf 8117450174931155845132) (lf 16309182643) (lf 16309182643))) (node (node (lf 1677893641) (lf 900827138058944536) (lf 1677893641) (lf 1677893641)) (node (lf 16711622809) (lf 138554572243056) (lf 16711622809) (lf 16711622809)) (node (lf 6510321755) (lf 909834889686761540) (lf 6510321755) (lf 6510321755)) (node (lf 16846250203) (lf 8117513229723985657876) (lf 16846250203) (lf 16846250203))) (node (node (lf 221199) (lf 963883583041880142) (lf 221199) (lf 221199)) (node (lf 1630403) (lf 8265123242996786741326) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 1099008066416705644) (lf 7315693637) (lf 7315693637)) (node (lf 8658034785) (lf 8117450189224807006246) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 1335431) (lf 3227907) (lf 7453367404769078444074) (lf 1335431)) (node (lf 2214830097) (lf 5756068777307456864272) (lf 2214830097) (lf 2214830097)) (node (lf 127008023060679) (lf 860278797419986952) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577798375) (lf 8559955857719852957704) (lf 16577798375) (lf 16577798375))) (node (node (lf 1812045835) (lf 3391803) (lf 8117459208518689669180) (lf 1812045835)) (node (lf 129204361715851) (lf 9150449835259330035736) (lf 129204361715851) (lf 129204361715851)) (node (lf 14832672909) (lf 1004410478975811604) (lf 14832672909) (lf 14832672909)) (node (lf 7584210991) (lf 9003001974662858768392) (lf 7584210991) (lf 7584210991))) (node (node (lf 3422773267) (lf 3285391) (lf 3422773267) (lf 3422773267)) (node (lf 30239992635415) (lf 105565330604086) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804116066455) (lf 882810541734133802) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986667575) (lf 945837291111481364) (lf 7986667575) (lf 7986667575))) (node (node (lf 85232590957988797898440714) (lf 12215148598) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1548349) (lf 7600923351756606799930) (lf 1548349) (lf 1548349)) (node (lf 16980353181) (lf 1004418178912763974) (lf 16980353181) (lf 16980353181)) (node (lf 141304224719085) (lf 846777889042399268) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4630814725) (lf 3408145) (lf 7748479285549995622450) (lf 4630814725)) (node (lf 12953329809) (lf 113259361976336) (lf 12953329809) (lf 12953329809)) (node (lf 7047028805) (lf 1004423672310235144) (lf 7047028805) (lf 7047028805)) (node (lf 13282196226605860028488) (lf 7231889363602151653384) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 15944059559947) (lf 3293509) (lf 8560181070686570725444) (lf 15944059559947)) (node (lf 11745419407) (lf 8855419023669752184856) (lf 11745419407) (lf 11745419407)) (node (lf 15101190345) (lf 1062930883168428052) (lf 15101190345) (lf 15101190345)) (node (lf 1657395039200723048) (lf 846753699786424332) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 10268876947) (lf 3391869) (lf 10268876947) (lf 10268876947)) (node (lf 1515577) (lf 113262583201856) (lf 1515577) (lf 1515577)) (node (lf 794697) (lf 1044940128856637490) (lf 794697) (lf 794697)) (node (lf 8121131113) (lf 6936804515414115024916) (lf 8121131113) (lf 8121131113))) (node (node (lf 33537319477269) (lf 15033983072) (lf 33537319477269) (lf 33537319477269)) (node (lf 16980123837) (lf 9298059838636526469184) (lf 16980123837) (lf 16980123837)) (node (lf 843877) (lf 1044946177043005514) (lf 843877) (lf 843877)) (node (lf 1056863) (lf 990899676335603748) (lf 1056863) (lf 1056863)))) (node (node (node (lf 10134560903) (lf 3473695) (lf 9003056040948131495986) (lf 10134560903)) (node (lf 1315106069256880132) (lf 6862891440528599253016) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 58829979639883) (lf 882810539720867852) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449960491) (lf 8117396129536604045320) (lf 7449960491) (lf 7449960491))) (node (node (lf 5301739535) (lf 3539279) (lf 8117513257211776352326) (lf 5301739535)) (node (lf 63225878437907) (lf 7084369465202851627036) (lf 63225878437907) (lf 63225878437907)) (node (lf 120410953375891) (lf 111057050353700) (lf 120410953375891) (lf 120410953375891)) (node (lf 7852679219) (lf 8117396131735627300876) (lf 7852679219) (lf 7852679219))) (node (node (lf 12282175639) (lf 900827137522073616) (lf 12282175639) (lf 12282175639)) (node (lf 12416639129) (lf 138552290541646) (lf 12416639129) (lf 12416639129)) (node (lf 104576584825608357357895706) (lf 882808887433527356) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615731) (lf 8117450179329202356244) (lf 8389615731) (lf 8389615731))) (node (node (lf 103914386137229) (lf 1008911880586788928) (lf 103914386137229) (lf 103914386137229)) (node (lf 96718788228421268288241696) (lf 8043744296414825070664) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990891) (lf 1044957723861254236) (lf 1990891) (lf 1990891)) (node (lf 2023663) (lf 6936804525309719674918) (lf 2023663) (lf 2023663)))) (node (node (node (lf 9740205143287027277830) (lf 3359023) (lf 8117477220718175928376) (lf 9740205143287027277830)) (node (lf 12416508041) (lf 138548666662936) (lf 12416508041) (lf 12416508041)) (node (lf 1663173) (lf 1062926485121916940) (lf 1663173) (lf 1663173)) (node (lf 68727060930661) (lf 8707745983091911983112) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1224996691971784712) (lf 3514795) (lf 9003056064037875679324) (lf 1224996691971784712)) (node (lf 16443138197) (lf 9298086840443081441308) (lf 16443138197) (lf 16443138197)) (node (lf 761925) (lf 882810541465698342) (lf 761925) (lf 761925)) (node (lf 8389599349) (lf 7453376395475658784780) (lf 8389599349) (lf 8389599349))) (node (node (lf 84626873552489231146975240) (lf 981891931351760920) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 67623924949035) (lf 7379562420672666271798) (lf 67623924949035) (lf 67623924949035)) (node (lf 6241869853) (lf 945863680263340100) (lf 6241869853) (lf 6241869853)) (node (lf 68727732084845) (lf 8560280123490093989908) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1319067) (lf 1117005970372755534) (lf 1319067) (lf 1319067)) (node (lf 11953940559313576148996) (lf 9150593984532266614870) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6778560549) (lf 6936606350433440595976) (lf 6778560549) (lf 6778560549)) (node (lf 8657838145) (lf 9002920926362240368678) (lf 8657838145) (lf 8657838145)))))))
set_option maxRecDepth 524288 in
private def p33544 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19948d2518f8dee463a8dfc5f922b9458603191608d4f0f2c353517187de45c2899c3d322650b1e1eb82c6896b16cc25a42a384a60a8a153c253054d0a9612982a48ad716bc2b5447d87f211f219bc3d5066d0cee1ea833a867b0f5419e44e187f613821cec3d307390e5e1e98396872b0f4c1ca427784a209da154c25305510b1605882c489d30fec27444e387f6138a216c3f7085914a62d885288a4f16c429345258b62149219ac3d506690ce61ea833885e7095417942ab84a60aaa217c3f7085d10ae1fb842a884f0fdc213442987ee10a2273c3fb09cd14862d885208a4716c429143eb87a20faa2dec5ad0b7915ce2d785728adf16bc2b7456d8b5e15b22b8c5af0ae1453e1fb9208a28b0d8c902462987f618a2800c253237d3fd62d89144926f0f548a7484d926e2132798cff51e62141c7fd4891926e2242795cf2b2001483615d80b1054d482e345868f0bd10186030806d08b54826036862b085d481e07780eb005148161ea872702be0ce2901c4ef0a1214147ae44e587f613927fac5090a0a3c9a795d2031e5614447fa520389fa13e4793520182c247a28ffc221074247f60cb81cca3f713f486550cd8a2213f486651f9844624040e68859916e21628fbc771072d101e0228406a3eb15242a0852f156d47ce1ea815f066924d649b89349c0f47cc70381c5038e37e2703ce1d0382381a8f9ce151bfe070c73651f185720a928f7cf6509e243428f6cf8321aa13ec87a51eb8f9e1f5c3d744e58dee13928f1d1e315b547a62d8872d083e149a800cf31200213ec7fd51e7847a0632272c13309c947961fc86770bd1478e5a383a1167147860238688a3bf16b411e88050b790e661e98398a3bb08f42de51dba3a608c410481eaa3b304a427351d799d213ac67151d585e600a414d81ad073518a62d785b109c1189631486250fd10b9612782e4a3a708c40c451d187f604a427251cf8ee20e628e6c80707d5472e1fd84e4a393184c02b863b00fa244e489882f91ea20ba8e3c3d104760efc1f551398d7e21fe89c887ea38b037415b48278c321b8419085cb04d6209c485439b87a60e6a8e1c3d30ee20e6a8e0c1a503d946fe33b80b9055146f62f8863aa37709340508292a3731abc35585e8a36f09340508298a36b443c22d51b38aa22f828d8c53d0a6e14ec5f651af82fa05dc7554f339c7a05dc79951ad8fae1f343ac51ab8fde1e4a8d4c1610a4944a61f88665225246928d3c1ff0412062a8d2c24d014e0a6245fc8f5117d241e0ff82090321212e47a884a8dab1b5436387e890f70f44409824307d521ce40387b4908708b43fd85a50d3e0f3c06e837911ee23ec4a4892910b621fc4a38843124e468c15b80fd01fe1af435f828d0c2a0154050802d0cba17b414c887d10f623d44998823120e21cc00785cb04d6055c38e81fd0f9606543ae839aa3471a7c1e780dd0569468649f89411245467e3f983dea33b16943fd85b8a33717d43c58686a33317e432e824d0142457414b887910c9465e8bf88010fd146561fb85b30b6210ba8c9c17d02ee3d028c8c0a7052d221e49d88868327064c2fe85f921b5064e7e185f51f89063e0c782010325463e09984e886570f34195518d8eb622ea8bac3c922e9462e01983fea31322ac8c3c94910fd072e2d285b9039623e4429c94110a5461611d918382c206428c0c6bf227223628bfc76d0ed617a28bec76f0b2e1ed28bdc69f0d7d45e62d2822f22ea16e48bbc8b311fb23fc47e5175845e0f8a8b9c15f04760d6c0c846a78ed206741c141f187a61de435387e883df07bc0ff81f0a2bf172c8af868684bb17cc12e51718c36016c20b516f84b645b603d882b90ce1d6e49e882a8eaf1d6c3e78756a2d7200c3d751698d0a459e48c8868a2cb1e2434351638f5a0f128b0c5d30b9a113c215515f922a24ec481515d849200dc12f515b8cb61a0a8acc65d0d05455e3c58684a2ab08c40c6515387fe1a1c45e891992662462412c8bf104a4546436825aa29f1cc40b58338919b233449d88b8a29b070c064514b919a24ec43251498306060410c51478bfa097a8a2c73102d614928a1c86b1093247c4245141819244fe466893b106544f63a5874d0fd11a2605680d88d0b1a242e08684a26f196c34351338ef20e5a43bc12502460862438c63b226e21c2003c6132266001a3dcc5b30d6212d23dbc7b70f9a1ee2413c82710ed232647a88c8a2771f2c35f89472273252449048c39276233240cc819118544de49d890c90f324ec43c51358f1e1a1a899c8c90c7620944895131918a233a895c65d225544be0b082189137209c44d490f8cba196c80f4007800e00043098414911718ec40ec81d121d2086410888a918b207446248e191a224cc470512d87ea101a895c9150d0d44a623388d510f9449e1fa8453080d449634388cd12762452891c7ef0d7d235641288d4a24324ec43848899112447e499887aa23b185431d41018202446e47d91199252210a88bc16502d200a288ac16702c600a2889c15d02b600a21f0c0dd01fd022e1e483e08107020c0458028858b094416282a2a223150c2a0852b1571443e21684b7085d4436100820903d9096e124825aa2171f543e681a50731442603280690431441e27684ff1eed44168829107005a00c47535107a20a383c01b8df8a20b00bc01a803b1bf5) (ReplayFast.packedGroup 6 0x42343a19102a3631cfc3a3908e956f46c45618aa70a722ada8d8d1b123662ffa979cb7116a2154453c52e78a8214fc55452e5a5ca4b9a978d2ef16da15ec56e52ef8af2161c56a52e58a9a4b92976c69d12054bae0b58528a5d31d848c852e7a5ce2f8c2a78aa2a5cf14d429b8aa8a5cb152c2998ab8a5c704c40968218a38307b48e081a305512ec63b1876117614b862c08468a5bf06941db81e6a5bb1d842be91aaa5b70f4c0d2821888e7069c2398570a5b308d41b291cca5af09b416352d58caa0a2a953d2a707fd4b4e33682a6a43f08bc90f52d1834a473a967c22b23461ff48c392cd91560f8a943c903250d446e88d80fca5271fec1169292a5134a2407e52cb80820362964c05504d54b1e33a82a8a4cf088c93352b3a566073247cc58311f14b160218098a587058c19a52c191b623ea95fc16b0a4d23e68d588f924094af60b08526912b0cac44a890aa3231fc48c852bb87f60fe42b652b988ea06bc2b8528f8d3a20f442288d912564a3a95bd1f101fd4ad63b187611765471607f91c503994ace42b88a2a563227c440516f80aa18548b752af90b21e4a956c04701b123561058570895312ac254861311aa11a2955c19b07054aa6007887ca54f18ec952c81d11754a8e3ee87b4a54302e4153527987a649e294fc04322f200a294ec62708594a6e0af818c8b23069c2c881eca47f0a9c1518677247d4a669109174a52f215c459529581be03f2949c69d01be454a041c1a10346020a931c19724c54a460d081a30051498e1d29262a51f12ac21c86bea51b069c0f6528b8dd64742944d11910b94a1e49086bca50b204c2de52838f9e1f5c3da52819076247293fc8050ee21ed293ec7290fd149ee35284a8a4f31dd41cc92778de21fa293ac6a5056949ce31d9271903a219a46ac8d510bd49be3bc839aa4db1dbc2c787b4a4d7205c432825aa4d3037434f9152a4770e9c91d52678b0e49963f885b8a4970e9c92552638ec60e12930c66d0549497e305912ca25f16c4897525d8fe6022c3ca8143923e22b209ec143027a00a292dc8dd12094966064863b103a20d292bc22f22ed495643788c0a4a7468c928d1871079493e88a833aa49b0394255524b8442161c8bb52498ef615ca923c45d24371a7490d524581be12ac21e86bea4870374920c08b244203f291fc1b10ae1216642c8944a447461c44e9223056948f60af833aa32346442dc523b8fe6022a91cc1a70ae148de34e84a8a46b18ac216455f8ec2157a919c5f9246346fc917d1670d0d48b649586bea45711b4914c1b10ef615c2360c13903991aee36087bd0d75489e11092258ffa022a911c7c30709488642288b2a43f1ffc045521d817a117425251778ffe022c8bb85b8a437037c2545219924e1afa90bc76f0ae1485634e840b095524b645a892ca42706643b084d30ab948462dc920f91fa24aa906d14701fd47c646c883ca3df1a9415b51d581fe47268a386bea38b446442a519f842206428c8c79511f3247c47c518ba40a446c07f517980ba017c10c516f801e217a080c101240945960fe8904a2a703f435e9147908e24b2894c41b0a4d443e06f80fe92a32294480494f8f2617d43ca484387a6210a4a6c25523a9252e1f69152904f092c4134949887a47220e5c2230395251e018916e9283480c8f7493f8bea459249ec3c922f124ee0539128926709448f84929879e471247fc3c9233d23d61f6918a91d319948c842e18076451a12ec24904b9093e12782e084af092412b43e387920f8a15ac3cf05690a5612682948533093414c4297849a0a5a235c3f108d50f8611583e08b7316942dc441187de104220bc3ef082d0cb61e6832c84d7092c1354269849609a2133c24b04cd0ade1e782b685670f3c159446787e2119a197c3cd065d0ca61e68328864f0f34193438187960e0212cc24904b10a4e126829285cf093c17342e3849e0b8a1efc3c907bd0f761e483dc87b70f241ed48b787ee443a1ffc3ed07fd104e1f78412882b0fbc20a441987de106226dc3f309b5157e2d3855e895316ac254485b916e216a45ac8b71169229645b88a4912b22dc44a4885916e2212423c8b7108d07f647f81fc90af23fc42b48dd91fe2372454c8ff11d1211647f884490df22a4437483b915220ea418c8a91061003e47a800e91e323d447848e391ea238a41cc8f51071249e494892691b724a446d491f928224fa473c94111cd227e4a0889e9207252448148239292208a472c94911c923664a488d8913b252444e488f9292223a0cfc91f033d24be48f892e91df247c47748a7923e229a44cc91f1131234649988d0906f24cc41b4897927a225a431c93b10c5205e49d88168f9725343e5490b92a21f2a484c94b0f9524164a787ca9207251c3e545cb920a172a431c9030b95218648585ca90bf24242e541fd90c207f242ec85f03f9216e43181fc909f21740fe482390b607f20cfc84f033d003e411800e903f207c007481b9036003a40bc817001d097e12485f504bd0e0e1e58382870b0f2c1c245618b4e15822aec5a70ab912ae2d584aa88cb0fc4232446987e211a2231c3f108c5441e2839106a413094c90651f787a647da203c3f5080d47361e891cca3bb16b48ee51a98b6246a28f2c25323c9473e1e991cea3b30fec8ec51c786ce471a902c22d233945d63ff9174a34b)) (q (ReplayFast.packedGroup 6 0x4e8608c811b273f332c9a58ce0a73b02840518d1f26e235da365c6cb0ca946f601988c1117620c440e807d068a46f29cdc345068e2c7a9ccc435088630ba9cbc6b50d054e561e983d507ae331e1528cc705454e4e9c985f30be2334a9c9cd890bfe33aa427c891109d4e4622191bc99ff33fc8de538f86224e24185538d903a18da9c5c27b039d4e261e983d5270f049c1795385a62e21fc494538389f614442868ce119e2339437593818c0e1e9c388537d807e4df412d537f80ae01f29bec867103a4cb29bac43508864dd29bdc0ad05554de605080c4a6ef09ec615537584f630ba9b9c03110ca09729b8c3d307ae4dbe33b80b905554db64368867103220bc40e936b882e01f49b4c53d0c754d9e9388638a6cb1974431536384fa073a9b0c66508cd4d7e018802f19094b3644792cca4e717cc939825ca6b317f412d533f8b5603940fe4a2394460d0c5124d5b8bfa37b268ac00f10d934361ea83d71a0f18ac036827699ff33fc3a387431bd933fe6ab873f1ab5331e2eb801b04ed31562fc825b22ce44da0e7d35919fe073c6868cc726be315401b936110ca21b443488c310722464249847f1a2a341c2fc933f226e4b8605192e101914d86663935f18aa4d6467f91bf092634529afd359092a33fa9aec3d707a21b4c08782d6a6b3073c27f8d0ca6ab21bc12d4c118d0624744378258839f15d460881cf198e124424b8499090233fc68a8c551a0e17fc01f933f237e028c432886d10d2230c41c891908d20324343819904420e9c91d9325a52e0732990c17d00f934660518d1190da20e40644cf98c261042608ccf918213416031842c99f7029c332846899f3141c2488cfe9917028c0644c1f83ca0f1256fc60b08aa101a0e7cc8b1822322c60f8adf19f6073c67bc1e507a60f4467ac7ab078930462818d0c839f304467f8c8b039e307e2848d18839f2b7c67d8cc7039e34442f98c8b0076096c433881d0606182c67c8c1f080e1d1c6824c1198aa331c0e78d110be6322c01d825b10da20e4434891915be33ec67b8cf507a60f4459683d7161e0a446088d150a224d0468c81b50f520f12608c3d307a21a1c608934099ef2b7c67d8cc7039e34442f98c8b0076096c434891910da20e41e983d707a24d0c15282a31a2a195c04d80c90d0e30460da8c1095bf322c09a8205041a0f441cf8adf18aa079c0e08acc95bf2b7c9908cf69a170dac5454adfa696342c9ae8cc7039e34449ac8d1905f233e41cf85f3191600ec12d886d10964d5409a8205041a0f541e88c5503ce070456f813b068a4c94578535d991613ec27b8cff093e34329acc39f191604d437d830f269613f46855357874a2cb2645c1cf1a22322c9ac83051a321cfc9ac836d26ad4d6e435892f0e014d6667c81cf1a221d1c9ab81cf26494d5e1e88b46983f0a2c0e7c1cf198e17e468a85ff092633fa0e7ccc7039e00ec1e8825b10d6229c9ab8d1926b2307c9ad83af19f60f0c566535b998e00ec12d886912324d6c67d81c1038a3154686849f0a0e33fa9adc7a91a2a4cfc34353598efa307e66381cf0076096c436884b26aa141c67f8503183e343409d849f26b14c7e3758710983f05dc283931f183d4d661e881b507a631540e781c1078a33ea9abc509039d4d5608d81191a1633dc9a5c3d307aa4c7609986f705e530463be83c4839f322c98e8d15198e4d2c1838d190bfa30440e7935518a930461838d1907a60f443be8789078a078c68641cf99164c7468a933f26960bec67b83071a321b7c663830119f20e7c60887dd07a61f541e383d50fc60f5c1e880bd03be4d141e28cf50f5e15d458789a9165a2c7c566837f06fa0c640e7885126ae17f4124873d1206096435192f8a63b4c749a5830706021f543f183d126af1d545a3531da6960c1c68c830119f20f541e886ff163e2d241a287ad14de343498e850b19fd4d2e9a58cf707a60f5409382f30dee342c17f84ef1a314d5699f9231198d4cfe32e933f19e94d4e48c8680a6a3095c9a7d33901894d2e143934aa69b000c002829911120b9a9a5ccfb2642307c1e983d118aa2cb4663803119f60dec67a934901ee4d2c9a18d14a697331c2fc91bf267e21b443488391232032c1d28686970f2f4c1a28b86a6930f5c1e893478dae0b5a990c3d307a22cb4990934587a60f5c9994b29968e0d04594534387a60f5c93053418142032299fc3d307ae195c32d82ab0172341a99ec37b267719748db5339906e21a299bc8bf266b10fc1ff4d05886218ec30984471a094cce05682a2a66310f43098057082d4cbe3058406a63b084c102931d012e064298ec6050426081498e532d886a184c8de532b87ae0f4416b53298c4210b2993c2870eb14c963ea87e30eb14c8e0888098a6430dec67a531f99fe4c6e22b931aa63b44b498d804b03114c6e3028406a6331bac8ec53178d3e1af298ac3cb0ec6240a989c88f11554c463fe92418456490293bc6f524ed4c3e01d8256a61b08f40b085bd26171f3c293527b81ca49ea119c0d5046607b2984c07d260f20ac12d530590161d52074c0e701d200a2981c80b25f5488691083e2a603065c97fc76307054bf63f885790b714bee11b85bca52b08b494a52f990de218297bc6fb061d445688a802905d60ce242ac92710a94bd638c83450e9146ce1a28153065b1c6419651b1a362) (ReplayFast.packedGroup 6 0x2cee3fc83e295c70e9c59d4931990a1444678489b98a224c444d83d307a22b8c642850d277d2b8e1e983d103be0f12498cccb039e0c541e983d5199e4d14664837b1639226e8b18ccb039e0c5419f83d307aa0f4444d8ccf06120c2c498870b19c22dec5c484f3074233940f08ae29263333c66583d307aa0c24185870b16f62df41bd93631991226e3be93c119c20f0c44d8307183d226e8b18ccb039e0c5419f8cf1061a17ec36f8701008e04a4498814b113605bc1a653c189f213cc67887ab19c9458e60f91631996073c18a93c1278b141467853c196fa13b467053838b9e4dee2ef871096fb33b43ee87d5041a04a437584e7093233942b8937119922df418387b496fb0f4c1ea8307199e1e3c1bd8b7c983f0cfc64285110a1a33c46728c1f0f560c2260fc33f07a60f4460f8308a2c71cd48b193831909458e19f83d307a24dec678850b19ca07848b1830aa6f74dec67084f327814dee30386eb0e221e9c27f8ce499ff4d2c67f8cd319c24f1467882ff26f54f1667f8cd327874d2c27c8ce0a783128c67253bf983e33929ddc44d0ca94eb68908268a6f713ec6424cffa69633fc2ff85fd1afa365417f84f1193533fe9a58cff26f64eec9df93ad18da13ec62653ad8a0e32dc9d68cbd07ae0f449a282d7191e1ad432e8c10a77f4dec9df810f18994efe0e793bf01ee4eec01f8cff2696096c436882f27624f0427d8109186d4f060e7803f01ee096c436882f276231e41438c14a77f4dec9a5810f18da313462d84fd05f232029dec6211b591b2e30086caa7774dec67f934b1b12317c6be8c9b269213f407b803b039e365417c8d4d04b621b441793b1021230aa9d8c05502ea01e29d6c3d707a21b3416b537b99fe4d2c17f93890db6177c17b82fb1bb2362462f8d7d1b2a35346ae937b07e6347c12c886510da21ac434882f125e24641438c2b00624ec46ae8d9507ae0f4416b86b50d9a4eb46c753b1839e015489083d307aa03dc03c93b127760d041a38b1d07461c029ddc1cf04960f4c1ea83d1163e2cb49dcc2650522218a9d8c1cf07ae0f441338341161d4eb63c5865d0d014dee1e983d726f537669a582ff0a0a13b46ec5377839e09841454dad8dae19526d4c05500f933fe6d4803f1b5a0bfc17b825d10ce20740e786150c5e10fc67f4dad9b524d2c6d68cab189a13cc24c8cb0a6e70984038828a9b5b36a49a58dad09f631b26e5c015003a4c8a6d6d34b09f6143424c8dca9b53096462f83d707a221b4433884b103a36b46158da90d6a4dca6d4d34b1afa073c30a83d307aa18e431b84311b52365417f86ed19360bcc01d8021003a046c0208109013205bc09d81b525954dce08482d6a6c70f4c1eb866d26f536b60e7861500e2219c40e8c5f1b5a18dc35a9139821e4caa6d6c62f039e09846d48d9505f20a2a6d4d34b1afa1d046a682f709fa326a6d1c65d127d366e8b386829a1b10f49bf41cf9b5212540e74c658d062e0e9aa891c839f36b46d49363170644e42f981cf1a1a11fc248825b26e62194436886918ca366c6d188c310724b8648c92e0a6eb160489b5373839e09ec6d69363170644e42f9825b26ea4dcc60a537597064d8c89c85f304b6219c40e886d105e184c21e80570c721ad49b6807aa6e721a448c886d107221944618da9092211fc9b18b83227217cc61d8c3325c344dc32d92e0a6db03dc9954dada6ea4d8c5c191390be6073c6868dad0c2609ec622843d00ae4dcc9b6825aa6eb124c6d4536b80f6244c31c4da9a6c62e0c89c85f3039e34349ba807104b621944368867103220bc45f881d1b5235c49d893ad0c264daa9bad363170644e42f9825b26c62e0c89c85f3039e343443688bf26ea4ddc0e753b78e8e18ea9bad37507fd4d8e0e7827b170600c401b803f1856125460a5139839e09ec9b18c4122724edc9dc8d891b52230443793b517054ee624a9138a76f2e0c9b193930bf212846f55139a6c644e46f593b726c6124c9c953b7a6c644e46f58b83188200c412d936310da22fc6d484931b1136a65c180311b5144e69b18c791706310401885f9271644e46df80a3276e21944368869118620e445f891908d2032434385811bba12446c48da99b520ffa9dbcb830bf24ed6018825aa2734d8c9c58b8318f217e4620803126e234b412d80a110ca21b443488791072246414b80c50d061a1c34f87ef227224a29c5c65d0cb634b49b88dbe9707073c13d938b170630740168c50a7174e2c5c193a527694cb69968033005a317a996cc2b007230525c1cb83265a4ed624a8cd2a75f315c9b88c68a72b184c31c4b83a75e3144676932d19a64d8c67581cf1a1a33649ca8cc90cba11fc66e820d0fba12442b88ce5014209342f6861307aa0f4413d8279183a333402b843d276a20a4419890d122a4dfc9a0863b226e0d1c1a2858117054ed61f7881910c6205c20b86db09ae045428984e919c14e569ca81cea50303249409136a76720cc4618466a76330ac02b8d70a75f4cb42498cd2a75b30ac21e8d70a73321f441c9340a65b4d8c67585f1039e343413d939907fe22ec40e827919b233343a3932c9b534d8c0e78d0d088610dc6d453ab80764d7c60b53a98dd6472a9cbc65b272d31563c78c54a74f0d0451b525584b649541ff53a5807e00cc60e4bbd8dd617a25bfcb7f068a2ef29d1c5df0555))) (q (q (ReplayFast.packedGroup 6 0xbfc6778d43049200dc6ef81210dca219440b888705ca0c5468b914f1b5e015c13d8c4697cf37dc9e284ef1bad217e0f185ad0b5e4f8a39dc491006e00e466b46a1892e172a330c66d055118a618a8d028b4717cc9aa42698b9632a41348491193e00e465d85f1086a0ffc24b8cc1014622f448c85ad0b5e168c0da85a10efa44da2d1cc9f007232ec2f8843509b34fbc1ff42698b9609a468744d5902e136443142698b9632a413485b30b62328c8a78c8d04960fc465d93c90be200e42d183ff117e125c660865b10be1b6c31484d5195d168e2d885b30862110c2148063183509a66518207041e02f439d81e70922327c65d87d30fc209a460d806317ce465466285cd0bb21eac38883030eb109a601c85f10b6616c4651914f191a092c05183f12792302c2d18055088609a41ff8cc5117222ec9e091211186205c40e8caf04d611a40ab81210c7618e48de86610fea1a8239dc73b1a1f124464f473b9976028c2f88039087e0ffc45c88c308d2196c39d8cc097cf32ec21f85b30b62328c8a78c8d2792302c3e985a30fc216bc37d82690e7e1d4460d844f17cd1cee2d685af0b421e9c2828cc484d317bc02a802d0146110c1ff88b911764484461881d04d609a423484650c7618e438c80e50d3e198439d925b0955172e2e58d0f26d232d29e4c5b10b6618543098c8d229e328a9b4c5011989343e2e58d0f278a13ac2808ddaa3af4f146c04d0f8b9637a49e284ef1b9d2b56687914f1b4d172e9e08ad50b96475c6e784ed1b0d4b8617f8d3ca3af13ac9e08c3989fe3602488c66d0d29172e9e08cbb0c16012c89684310926115422384c70b9636dc2758dbc8b974f042e584eb1bae30e46cf85ed005a015c30991d7118e244420b51d791a2475a488c82d12224da49e451d7906e4b822e5c0a307e24f046e78de3187e369c2f6865b00ae184c28a8417118e231446884691b9e13542e5824923ad2b569e080bd040e083c65a8ca903d22b546574df189d632ba56ac5570b5a16bc56a858516d1377e2f9915c9ba70dec8d24d8d8da61a5265dcd8d1bbe32ec9e093d4997737c46e98509197545068a08468a7df230441d80c8a7db0f941e253eb828a16829f4c5af0b664f9e05c867708f94f9643791bea7c71eac2d053e18efa16829efc01b01b1374e9e28dd309de37c20a1c1430f21463e2d885af231d4f762d885af0b66109c21485d7003611f29edc33906760bb49ecc2750bd149d60729274a7af1a4426853d589d6374a9e9c223241f483c2dc4d8d892236349ea93d319754f569e284ed1ba54f4e28884fb1be24f046e953d18ffa1a7411593cfa7960f8a9e6c7fb240a483e90786be87bb1ff41ee53cba43222c29e4c5ad0b6601f403c93c7886203dc26853c58b6216bc9df53c18dd618a29dfc12909c5463e1fd918ea6c7018c214459d900a167497d534d8ef606c41cd4a8b874e0e94545523580da48d2975c3b9239d4aa64048758a54b0d7c19d5163a54a18e28a8c43f0be24eda44ac05b04d11a86134826b0d421c6444a51258c4210aa6c1c83922a1342e1c3900099ef1dbc2b54cf580e6030a661c4a7183d32ae05180c4994b0de41794c938c2a01541344c1f8146119a20ac613087a015c20a44678cb6119a606c7710f612e2630a92c896fb184c21e863a96f710cc1ff4b338e624baa430c0a30cb644942334821806e00c4700424f9042170c12c886510f2221c127482185c64d34410886b04ad1e1e62c8787060e31723c3c305007e17fc12d886510f2221c3c393af118644840e78c5b062a2ccc17285c90b8e1b6c372826b18da00244304b33839e0034005812104d631b42e286eb10c347642aa84688f0f0dec8d28c6909fe13b46398c6d0dd61b8e2b191d8849f0b8c12785c9001a0a62132c18b03cb0a240c6411f823e09940f245618bfa1b7c12d82e5110e21920f2cc5f19360f4c1e885091b2a140c0f28d8284cb047c2b082648d0348ec41188aa8ac313fc2838cb119ee141466141e583ca33d21d6c5ff007e096a08fc11f1aba141c64b411f823e317c132c5071899067e0e7824b07a60f5c132826310c2205c32b809b0555047e44d8cff033e047a0dfc3150699047e64d803b1a62304c18485611b1e17e412d886510da21ac4348879110e212c48c83ad114e0cfc08c81cf078e0dec32e81bf05ce093c14a82990f0e1e0c370831f05620abc052890516fa07f410e811e8ac3046401d81cf04960f4c1ea83d726c6347c1bd848f134a2c745868d7704c6029c95491a4875b4d1468f43a982ee01f20dfc119039e0f1c1bd865d052a0a6417383ab075a093c34082b1055e029437086e30ffa06fc18f9164833f067c2838c92833f00fc2ff825b10d2246443588a710ca221c43c886f0a0e2dec1bd819f052a0a4c2e4800d05cd067e1bd83ed26ba32f432e819f05320034127419f839e0994190831f055e0ac41bd8c0d04960f1c32e829910c20294371819f0d020eac1d687fd044245920cfc37b033e0ea43f981cf04ca0c84158837b234a3294606824b07a60f1c32e878f0f060a644308cb1120a029437288a9195615842b18b32833f0f4c1e883a71659047e1bd88a70752089c3f983e3116622ac0fe8903023e02943b0819e96fb0f4c1e8813b074e342a5bdd345191d24e645a8938913733fc669889b0a0e321466683052789) (ReplayFast.packedGroup 6 0x29d27bdcf7b09da3d8a595c341165552761b687052609526ea3e9499969a14bc5aa5497a92e2d542a38a7ca92f15242a28a70a92b4af4a0293fea927011c0a554918a6a2d02a47c7d10fbe0db43828752a91b149429081690855522e59e8341164152261fd83f70a412ca69cd8b28a90f09541fd86f70bd15216028807a92df25ac4b785e8937f26ec4df85e8a9070bb419c54818ed206742ae547fa8fe2dc42998b64a8ff152c29c8b60a8fb14b42a28b64a8f73f1c21b8fc0a8f3445c29354778a9251d62a08a78a8e7069c2735471834e07a2a37c6ff0f2551b61118a30a8d7164c2b854518a4e5144290546981620a9aa33c761033251963c9946390b20732a30c7630701517e1d38ad6a82f0db4a0b545d834e16542b845978b2e48e2a2dc38705495166010801d01e9515e1748936a8ab05ac19e545396e20d1459251f9a3f216e25cec34706822e72a28c16509cd4b060a992c090371d6c40d544f8ae215ac0d591caa89b110c21e8fbaa897184c939544990ee05b2a23c77f1205106630d8418a88b06c40d484e6a887139c292544182d60cea9d6d3ad10c950fe00e8098a87b3a8486b843721c94d4e9a98868912b186c44a543b828a4ab2a1cc221074e23fa37ec6fd10c550de01b8d8326f150d601b8d83018d50cea198e89086639faa19c441087643028a5d14b08d150c61c3830ca85f15cc2d0542d870e0f120ebc0ab03ad50ae0228098a85308a497454278b261eba560cac1158e150c6034a9f953e150c5e7542583620e728d9c7f9044e46ca560c5490a822b02973c54325cd508e7b091111f0d50862738528a83f1c640a99164a7bf00449ef487d905e21f20ebc1d701b1507643a88c922e1506ea0d8e29086638aaa0dc43b08823eeaa03c013280d46ce8d9931307bd50661a18a6aa82f1f443ef870d0c921d4aa0ac02f1c51504e1c682a8a82310f422190c09227244c03d540f80420362a06c26d0675032e13692a4818f032c00180c6a31b00cc8c6540b88a2018c892518d80f623d68c688f4a81306941cc493581360312492c9351249501e00d809899c700cc22180551926338c03d540580c610aaa01c11905cd458e8b183fea7df02d4153497d806225f25f3c5f117cd30462fc8c10929717dc4a5478799fe1e1a99ac03926692dee01c8b7aa5d315e497453858d3e4e129bec5f126f9490e1159242a3eb18749f74ac3a3ea2b0a9e4c22d2791500608492ca9a47181c69151518c2a454299fc5f7226d484e1e7933ea2ef08b48bb4c918afe484a139c5ff1921059e0b38272a54b057c9524821807e2082980c3a5260111ce2ca8472a5b30ef496c523b844248ea2c8c2370b214ffe11e918291d3093447442e184920b828e3c807238d306e2f88c1aa7fb02849fdc65d052d33d61f880a319ea205a95fc731257d4fe630e861f0fd14b0638c832a895716e496084aaa7ef069c2b753f18ee64fc29fac06b08514fce104820103d14fc60d384dd0b2a15ba9f7c6670c0217a29f1c62308554f863f387df0b6205a429393dd80ce0862139c27306752b169ee8bef0a8e2b129eec53f0a862aaa888c50b0a223dfa861d0c121861e2485e424f839e355c6968d3f06f60c54127497da60e01e23c3c78718bd25ee4bd897d0bd1287e110822b044e287a5ffc4d30afe3dda561d111158644442988bfea48b1a7406f88b31162211446e8927248a03fa9eac6a90bd14f2606e911b240924f63ff893ca78f037c34e84aaa50b090c94253678dda1c429b2c0ad05514d563e887d90f5d4bbe4008750a4b708d41f552558d3a4f328e2c36f031946f61a183411585465636f82e49bef150c2a089489baf077c8f04dc58c0e19b46914d939b2636de6db85070a1236626dbc4f11b264f042838d809b5f23244364d939b264f04248850309e2373a6c9c5030a1212446f44d7b8926378a6acc03104b9350e08791e09a534d9c12d4d238f521a5268bc1df2559343e2278cc099df00ec12d4ce3a24220a266bc0ad054d33062d885b326c532a68a7828a994700c402a9308992300fc1ff4c8d807e4952644c049225904061168100988f09342f693648aaf37142ab8dd68d43071c064426984d21a8464442698d4209a42408ce9188e11fc66b4c47a78a13cc6714be7887e4a9a350c26919761a845f385f3188e00dc12d886d117e0ffc23f8d92988f10c49ee84391b5d302e02a894697cf2f9c01b8cbb0be6302c0da8c4698172f9c01b8cbb0be6302c623cd832681302e1348be70cba028401b8cbb0be6311c605825a988f197401b85f30b5a16cc64686830d0e1ad4623847f1b0e096c4368839117e4de49e383fe991b00dc2f98b82988f16b42d7858125de2da25f3c26927d232449f4848108fe34ac69184f3278a34a239dc2d704f20b1a350c48304d1172e10f91c484d3172c13486a117ce311c39d80a30cb632ec2f68ca90efa1a1c48d88bf181632346514ca98b9609a43508be7197617b439d8c470146196c6058c8d0b5a16bc2d081b5019220ec4608ca389224cd466b4c0b8b5a16bc43688691072302a646ccbb17ce1cec2f6825a988f4f146db84ed092235ea60dc44311e9302e48c80c90d0e06d49f04be79b8a028c1f893c51bae32ec5f382f719de350c12480371bbe04844328817050609e462380551a2d2f9e9e28dd7197616c42d98d5917ce)) (q (ReplayFast.packedGroup 6 0x4882ab3c22b01be1ff434e91d486c70d8c91e464d8c9a4aa2ab2ccab227e307a910d22101fd558e1de925aaabf1904aaf5561850e1d5aaafc64722fd557628e806b08590206392852680ff0204000807eaab7181489655598c4e1fa2aabd3f90ca95556304912caaa7202c2de555184a20b1aaa7d001058d53fe13c94feaa6f08aca8f51a7846e166ca9b8145234d5536265954ba50a133416b553b80ce10a28d3c1e927e654ec8d355498456022aaa3c22b0ffa5516922808a90ff1a7c15b887f2379550e34f86bd10fe0ada8dec7f523795506352927b29aa0adaa9fc15f0311450e01d825b228604ea96ac2510bba175496a537b8c0e4dec34a553d8bb2195287cd0f921b154de2cd84cb046e4a142de859d101654daa5bc5dd296d54de3e880d501a2035c0a2836b2a6e06340f5821102b6057c1db953d2226094c12882c705ad54f62e985e505e61c44186553b85060632a9cc69d2a3d54de10481d1031954d606f9310936326b44d88028aa671bb417955318b9a175c34a552f8cd21a52a8bc3bf2a270d9443d54ff84f606220f9c881230e227c455838503e64892a6ac8dd11054f4e12480551a2b345412b4ba38ff64f4a5cfcaed173e0e945e34ae795ce2e8a99ac5f126694ec601793b096f717dc5bd4e998bfe3a62a20c1e12a2d4f8e33d94fea5a31dc4a6a4a31844a28c25cec7f517394b061a292c0a49b1a9492649cf8eea273a2cbc76f0b2d46d6398944088e71ddc23943bb87764b4267ac02d19e913561f984d497db2e6c8da4be3aa262fb42958be2896312c49f1552d86121ea41865351806e4d42a89c5412a2554ae295854314e954a603193e28d671874359552788364afa4a0c9412406141c2768f7caa4b182420350f9a1f213ec7c35523844224b2908c7fb24221af2496c92d29f9527e2a3949eaa4317cc21e8057128d4f6e9ed8b42aa3f24b4912551d9c0610d4704492d925a2ed29b0c0a726c1546e278850321e93dde284850109de3dda415c82b04ad3f2e2768fcaa9ef0c44a7b830aaa3317cc8814e998bee17c47e74e1b8be617e42ff90d689fb13f470b8e1b09f2388a27ec4fd0a2213ec74c44fd9d0213f473c5517808e5372a8ac3050315544e2978be0aa0301544be520f8ff6483aa63c02504aa47dc0d952ef8e164bba3f2c11109921f92542c34315091f961659501099a1f9413c92e70472531a3f2c2d30596540426692e706d612f43f2828aaa031f443ef9500aa231f443ef9482aa1f444c0c8550d89da141474c550baa16436c27790ceaa1713b428290faa9d31bdca74535181424d42a84c03b1c2d541e2fc825aaa0b17fca1b550386121eac18654ff8bee064a88ad4ff16792996532911496532ca4537550186da520a9e5c7fd2796489aa7fcacf07422cbaa7cc307031d2e061a28b80a8332ca4a0c8a7ca9ab0ee41cd4ba78332065c5d34a9f953e1524a7c5115a22a5352a6dd2e309c546f631a86be96132ae4543d4db0a9214c45f149e7a37a2c241a38a8692eb25d44f352f39eee13e47af52e7a5ce4bcaa7ec7fd07c553ee2ff8c8ca9f3150454d54df8a4e2ada4bad4df068e25d2194c719065153de093814aa9eb10dc78154c7a98e06429edd3db15ad53ce0bb8f3ea95f185493954838e161d52a31c92d24494f6e1d08b34a7b30d4ca5393daa4c70d4ca53816b2882520c9ec4bb7a3ee52bc8e74bb58ffa1af25cdc3f707ea116a532d115044e08845324ae797360e8c1d38ae697372ed41d08b068f2b1d8c0cb94630f292546933895124c52c268de8b9a93cf279c4c44ae996120e8c1d38ae896132c241d08bb6a9e3082410880bb222553be02d826a8d83162436054ed840216f2518c227043a28c2a75c49925092e863b08ba0a9d304cc27354e78b1e1ebaa63c15f298d53160a291d2949f04d41864a4d85d253141cc441980b61062516c0410131288e5168a23068e0d145264a2d94aa28b41a08a4e8fe31fc425554e5884a01baa71c201067553869388258a9bf25d41a1897093cf279c1a089d497472bbc5d183a517a12eb61d08baca9bb04a40a5432782a60c9a49dc37b12752e763fb87f917992a26544834315392e1e5ce8b86a98f01a4a635115845e088c1148a6082cf059c88a4e6f9cde10fc2228e669cdf425c2208e6ea9b72a8c2978aa89573151c2a2852d1571536695f8ab6a9af180ca5254d38c46109a120c2410b794b962e694d2956f4b9455b4b8b82aa054c5c55479a91251e2a6aca9b043a2bba3f2c7e70fb21f943e893f9294a534e2e786b2976706640cb8bb2a31b17dc8c654c78fce1f643f287d1298d534605580a90431533e249845aa99b019c21554cb8ce20a9aa64c0b50431531e3128276a3b708c40a2836b23b607ac04680850342068c0148255061153161048338a98700840a554c1803610aaa5fc14d067952f633882a4939f0edc178940892eb25d41a289cea977150c29f8a70a97326c44d685e8a96f007c21554b586d6063aa59c0dd162552c62ec85df0d654fbe1cb93ef073152be0d682a6a95b228c1c154658b125192a3bd47714fa150c5b854ab8cce1a52a54c1a5076e0ba41cc54a784a2095419b49098ce2335a473c5a919221d844738908a567162498083a5032e4acaa52c61d0ca945b6018916d1ab14f5635693d4a9470bc41cc54a195b20e9c5bb549f8a5a) (q (ReplayFast.packedGroup 6 0x2686a749319061526766468b288c6f17fc2f9907685d713b42828f0a85bb00dc12d9339018507ce2eb85cf0ca907261299550833f193c40483610eb105ce1758334823b025c0c740e390f221948df4059934a334c60981cf078e0f541eb83d1161a34c40cf8b0b163e016462f811f268a04d468f837b06fa0abc6ae830703be365456585fd0dbe088412c81c910ca21444438823023a0b9202cccd3006e095c9ce83d107aa067c58f83d716162c3469889a519a60f4c43288692242230c48c80590016046464d80e31a3e40049a182a51aee363c32b85f9183e48c4abc868324ea0e8c3b081f281c7067c5868d31134a073c1bd8d5d060209ac30a8d89050e30ac6a68213040a0f540c8817d14d50166432888719a600dc9ce83d107aa067c58f89a107ae2c2c5868d31134a073c1258c13078e0b949e98817232a170c2e387670dc230ac02d80e300b236546b88283050e35346c482dd1a3e0dec0b98d5d060e326a16ec86511860f4c1eb900126860a946bb8d8f0bae307c253844f280905ce433881d10d622641be82b105ba06fc31b81730ffa459216ec7f92736242c8a181bd10b5067e5868d31134a334c60981cf078e0f5c16d83151a9a067c6ae83010606326c08f8d9500764e74170886505ba26a41f8899d1aee4dc468f836b06da0df41bf82b1055e25b44e382270ff2507a4d4ccd3039e4f4c1418c2a85bb073c12583d707a226a45878263102d067e4d282dd05b6334c1e983d707a20dec68f900126864d141528d771b1e317c32b83f10bf246fc01b923110ca21bc1d1819f161d2c364d28cd3039e092c1e983d507ae0f4498e8cff1afa00dc1f98b0d19360bdc17d938905fe35346ae86db0bbe365415285fd04ae347c432886b125e34ac69e93b9161d34f61d183430e0134ae1ea83d1163e0e841d18acb0e0205149cd8a6a961b0f541e9931d09e235f24d2ccd3039e092c1e983d507ae34ac69e8c9b023e00ec9ce8b0d134a098c12b8865102e046408d8d31263a35f269ec1cf1a560f4c1e88b2d0faa1f8c69e833f062a0d0c6988b3905fe1d5269ec3d31a9a0a141b683051b122ce439f8d949a570f4c1ea8b1c99d312b4a054cc1806a07040644cbb8bf2366c8df4cb5868229ea646c3d9283131de0848a2c987f3dec28384f1219d28ae113822b14551ca6385872895ab1974343481f8c2a0c5431d890d2242221c135800b05c9093612680a1102d138e67484e3103e12546c3481f903e323461f481f8bfe00fc40f8cbb04b621b445f83ff086210d46608da6903f138c2d685b302161164ae944e3903e361c271847f1b79138e40f8d8709c617e46bd44e398ee138c61f881f1b0e00dc12d886d10d220e448c8d93014616b42d9826908ae031407b849309a24e5c6f1481f903e37a49e084ed1b9d207e28884f92b9e32d2271cc77006e09242d885af15aa207c6f485fd1a7a36f49f48d2b0142096c432847f1b0e0fb440b84f9022a138c6e74d3d903e37a42fe8c7701460fc456a8037049216b42d9825b191a21944368d87102e20e469e8269018a03dcae8481f903e2b562d885b300aa015c56a481f98ee449c6de93e91a5602846468d872782373c1f9881f1a7a04849708cb4a24f31dc1f880a3191a361c40f8d3d224d207e01b82490b5a16cc007881f10da20dc6ac80c501ee32ecae8c6d708a61342893c60b18ee32d4134804b224d32362ff95d11919574e36b84d0aba310c42d885b3088610dc65d95a31b4d573e9e28dceab9b02b4ae5c1df2b93043c956518f8c021b3434a4d3d8236046469e918f1b9d571e2ff8441191957162f98d5924e22df29d6d3ad04b5570e1da91ceab831c9429055bf87ae1abc3f455bd860e0c0c0c655bb85fa24daad1c621084d35a62c992b8835f06bcad14791928a1e4264ccd691abe143464c55b9ab4256642b855b78c161c42adad5a10bd211e42b855b386a221ea9fbc6e90dd64fdaad8c1b10ef60e62ad7c37504760faa4a2c945116a022a957c3a7255d56b63108d04a2531c9489455ab8baa179c38852af8b124abc36055a98c061c42ad3c5a70b5235e46bf8c610242136c4709584ab330fe43039598ab4b55bc37586e704261492ad1c1ab005152361b7818e8e5320041b7875489bb1374394948c85130a243aa43dfa52e0f7a924c1b1249156863b987770bd1567e025912cab3b005c012814aa987004ca61559b8c3e1ca42f440038b56169c00155998cd617a2acbc8c519f1565601c9585119a0ffa362c6c50fd1564e2d585a7014e199423555918b56169c2d485a517fa106c5fb558f90121c943a8558d803a052aac5c5a70b4a16542cd8be4ab1319749174003918e206446888b908ca000c1ff55858b56169cac24107815653448a481071459561e2d585a70cb6118a67cc5ab0b5233e2ac2c0a308c9560e0948028ab032064998419b80ae104a052c879014a0a640cd8816aaff1b94172557d8e8e111431f557b8ace139c2718729257955e632d8468aa830394aa0557787aa1c9c3f4557580da55d2ab9c3c30f6d44268848276a8f74074811843d1c7d5136ab9944d28f555d6315842aaae738c471484351c5555c63968526a58f0e3c96346ef8de61bbc3f4556f8dd21b9c3f451ef81ca47baab6c6010ca955ae39187210bd155a640683692ac5482e404920b0e421c0c3a952218456) (ReplayFast.packedGroup 6 0x14bc4a08a1523be1c42013c0191322469c5024019865617942e985e10bb626244b3897b140a006498189ca8033259c4c985e10bb6174c2f2897b0656009c1fa801907f6052c09c91071ebe27562758f5c92cf259c7a849d18a5a14bc4f949cb8a9228224dbd3210a0a13b484248898dca22224c5c975131526ae11881e7041206324ccc543215d26462a08a08931754fc4f549898b6a17942e985e10bb63d442a1897a92ff0ddc08e49798fe648824bbc52f142925c61cf83a71af627623fbc3c9079e26ac4e5432b8fee0cac79d495f8ffa1afa475c69d0d3e27ecabf89ca8fef14ac3fb432b898a1fdc4b3832b05b214b42d485990b3616344fa897113da3244297819911d627cc8a289d1099a12e41e6815912be27a410f80df10b525c6296899092cf1314298852d12ed1fde4db95832baa1fdc4b88967133125c64b885490a8226024b8ca150a8626223fbc3f729121f7c1fc83fb0a46084425a82090fae15cc4b883cd0e265754ac195fb173640fc3fb8979098e577c4bf8a151422287450d95eb0b4a1d84482898591fa449a4bfc21d07ee0fe425a83cd0a9e0d1450689fb1426285c2d381990d3a1d84a0f890301ca22ac4ea89ca92f327c42a789f28fef26044c4897f12f227dc4c589770fee1d842639127130a4bb447b4b9b898a2e6a857c541131140feac1903f0a9a154450a503fabaa560c4c0854b13112e6eac18b9b0a92151c4f94b9babaa560c4c4854512ed27fe2f285d30bc2176c2a185410a7e25ec50489eb12eb025c5cd432b865625d44db49cda15e13b484d497592ea27fc4e64f518a5614c44c04f3b8bca174c2f085db137d27fe2cd852d098a26424ccc59b133127b629689ec92eb25d429789fe96670d9c43d49ff865626da4bac32b136e27fc79d8975166627641d3852d0b3213144fa4b3390f60da41b38531131125d679d889307f625d24ffc32b139a26da4bac97509da141481f8f5105fe42ba4e6c5e50ba617842ed852b137d25d61fa83fb09e2141c849489387ea0fdc1fd90930a2a4242447d3252a910cae79d83f707f20fec59994890a46560caea87130f9e1f5c3ef814d041208041088573096a25d44b8832b1126223c45595fd131228444ff95ff133208740cc9213139a26aca1c95fb143957feac195d51312150c2cd8a14abfb1504afe95d50a922602afed5fb2bfa259eaea85490b36259aafec3fb2b0657542f280270ba60fd400c81b50e22052c4a049d5967626aa4b8c3f707f65754ac18b3312e215244ea4975867e25d2afdd5d52b0657ec4c485410b322602afdd5830a92150c2cc8a14abf31c9c3aa50578ec21fcc3c950478146199414c4f3b87f6411c276850720ae0c1c17e8f3aa0af411c28284ed07ea0fec4a082fb20ad411e1fa83fb2bf2250417d83f507f6411c277904eabf30fd41fd830705fa3ce42789046abef083c3f455f590de0eb2af9c727066d2226090837b05ce22248d255f1834a0e5226dc5a90b4e136a935c249006e028c935497587d625d297cc2490bf2196c97c825aabdf1ad425384d0abdb00c4632c5f918c934ae1748337066a1f5c695419f8e4e067aaf5c69f0d3a27fcabf89cc91eb23d403e55e98fae1f343aa54839002520aa77c61b29dd57963a989e18fae1ec24ecd5e913c214fcaf284c913b157a626695e593560b5c26589e1098e5792af3c0dd045a03f288dc22d223616e2af2c53f13b1578e116921093ef0fdc1fd85a90b5625e4ae989f6abc307fc1f555dfabbe28543fd8a1aabbf1fd43fb8a1293570b244d555dd87f20fec67b55db8b12160c4ca55d985d20c2aaebd0ad216213cc84b4b9b8ca62e6aaeac3f707f6574e0b08522aba308f4ae7c8050b3216f2ad7c23d2aa5560e3929488aaff1ac41fb83f901e612d2aa8c203058d54fe1fd853f0a8e15142968981142a48c450254c9a52a494493a480f901e4bea3dcc0f30f71528e16682a6834306840a081eaa8e31bcc2705457846a0ef40f55431a8620c4296dc23125b551561189470a8930d5ca2b51c582c24712a0cc70d0ead4fa619d93b98c4e1cc4682539d8c4e1c946824bbd87ee107c5de91948ccf199c33487e88df31f3437c539990021d629cbc70d0c194dc637584e6a67b02c405986789f871f7c3e887589d33386c74c8fc30bda3f02384c7030e1217a21aec80d06b94ce60b28524981b201c6065321a0e613bc83d52e19eca14047af52b79ec2142486c527da6ce0c228b1c5f10c2a458a93bcfa90e7e3eb2790cec503863c82918c161232b1c942925127844615ec2dc481f8dbe207a867c73128a9158e2b194e89ef74e6499d4f0b847654fa6f4c615276d378e0be937e89af015499043f380ae0fcc40c881709ae4cc26e7c62b04f224dc13b4dbd8036004c9914da7895a55d26cdc0b90cee0a9a6cac6ef09cd173e2e78dac9b1f17642e886549b13180c6d64d87895a10aa1b1c72706c5213e0a9884f258135f61d092269af72034ad746a181461a826bbc0e3267935c614381909abb16c493e4d4da4ee0bca1c4c38905e52b1e5c38ac69a7b010cac14d31879a054c42d4d2b84120e6268fc49b0f69334e1158c9b81be4adc9e34c8d8eea528a62fc77110e530ae15180b12991304e385875686bb0d74594c7270eb12c36090957e959717cc12c49a98c8619242f447878f0e31424d2d4490431))))) (q (q (q (ReplayFast.packedGroup 6 0x1df415689c105ae1fec1ac899f063e1d7491995428ebb0d644cf817f100e1fec0e4869f01ba169412a825323ee268c1e785e70baa178c2ee895d0eba054c18d896f06e240e23aec7fb0b4a208c0fe88f71242228c90286bd070615d433d875d0f690c7e0e480dd079e09541288ec91daa0c7c944484d909a05fc0e482cf05a2255c4c689bb1382468c34f87fb1106461c47e8921240a449c35e8575137219ec3b78872909b26ec16d81c9109a0b4c4d3898d138235f4455918724ea255625e89b2909b0954129817f23ee07244d3898d12ae263c0cb80dd243e488c455482783920e1615682d685b70954129817f23ee268a147c8ab230e22cc1e780dd045624a419281fc832b0e0c413838482ff278c12a89a713921fcc4aa817f131a088491d88ad123e0654184830b026a1bec4fb89b90362268c3b1819728c9065691d88ab116608843f981c90bce09542ea85e30bba094c1a9836b06da267c4b589c502a61c642a78551137652e425f89b30b561a949099315032a0e544d1417f82fe0dac1b6896b0a9227120bfca031346278c4e48955134e1fcc4a981c904aa09441298309061604d40a2896b2b56089caf9808b133e22bc1a08153109a40e47cf8fdf201e05fc16d828f00624f4a501c25504a657c24aac9a704aa094c4aa83a7072a06944c649ff84aa09441b095f292ab25544d349fd8e2652fa38bc717120527d601c934093c70d9412a830b130656aa1acc25504a20d6419b833513bb1f3c4edc20107d5266e11a928c932f237492648278522209a4acc23b239907260e489bb13360b2c4ac4983aad209541b48d7b2b3a0c224b2c1610101258e3fd869d23924a524b0c9272232094434e910f0d7e01c4317828a92b325944b18957133625644b0497186020a2a4b0ca031365256600c899b045e0f642f385d50bc6177434e8961176a547c496895912560e7c4cb8575108a443c0be91db12dd25864b8869d045e1fec33d8961243e22cc458884511ba249c88793c70d7e00b42f68df692c300641ec81c913360e7c4cb8a1113460e8c4e4859f23b62584ab949718d3a037c11787fb133654d494980fd073e19ec88c8845142223ec458892b134648148ba86bf140a15d419f87470c5e27244e29283273125964cd8a0303920b34268854313360b244b9809712ca15044f2496584a227d24b1c99b059a27024b0c70b28ed25761bf831f064245924adc0df244125660e489bb045e48424aac3a3134507264cd82cb13360b244cd82cd098a07242cd91a7003e005c9918955140609444ac828b067e256c4ae89fd13c6260c06f807713d24c0c50c495d940626cc4d3822b0ffa25c24adc4c50bce17542f185dd297125662ea85dd260619524aaca0304aa09444b0896312ba255434e82c912b6089c4b2828b25aa18bcaf98975068225624b2c69d067e25d431a930312c907264cd82c91336280c26282cd132e07242f385d50bc617744ab89b31382269ca5c89c504561fd4aa24997873e28444d3898f931a0e844d141c99016005c01180d9098a17548968a03296e0b342f38255004a178c50a91cb142e16f4ad7821b03fe080cace81c90d2e1f642b7847d094a19ec4c789972a3e24b41cf833f0611265eace85e7004a472c4cb8983140e27fc507498fab3a179c01291cb131e25cc4ed89ff13b9285e50184c5059a16642f385d50bc617744ab89b31382269c4c689c929721ff4115924524752856392808128a208042c685bc942708aca7e4a1184aa094c1ca839704161f640e44a0d8d3a548a505c211058d28261159538940b0e8caa44a0381e61ac40e449ff82722ffa4fdc10f01b127de2c0905693eb0ddc4f9c653051527c60a2836b061125de262912c836306c44bb49ed8d560b1a4f5c9eb09da13c47a049eb9e8a141c83949e98ff248824ecc7d70f9e0ec4af0839893a30e641ca89cb8cea335a4ccc22f0d3a25d24cad3b92479264e391862c9323161c49e498b8a0a13bc86549898a0213fc27590d0930315fc2c48585180925ee1118221043e294a4bbc25504a61dec1ce49758ffa4f3a4b8d24529f9259e21e906e91d7396c21a8e6091cf10dc221907c912f12d4268489387c24944494481b912e219a408c7d90f651fde221902a8d03203440482d68bcb0f240cc86808bc31c9c19d45d38766496a1fdc03311e90fe61da82d687ef18d486343f5903601f2195c8112ac5009e1d291fc8033009c00c95d52b062662013c3f707f600642918201065652243e785bd2baa560c4c085491429006619580190bca56bc2f0802707ea285caed85d3142623ac1fc87ef03fe1fdc95d8a0c8ba7178419580190bca56bc2e9852d098e27c21fac5e1065600642f295af004e26542e983f507f6577450684d30afe432c282870b21e90fe619580190bca56bc2f088eb004e26542e983f907f6576c4b887ef06de1fdc50692bb0ad60824af495bd112613b485547f78bc20cac00c85e52b5e1fdc01389950ba60fdc1fd84d311ce145c86f45e58ba6274426285e112ee174a2f0c52b0ba7009c4c98019065617942e983f907f627fc5029285047a16f44ec95530fd61f344028221141215ac505871114060e9c2c486ff2a36519a2edd1071ebe13c48654027804e0064195930313160cac981852b0a5a25d44f840278032009c0a2852b065617942e983f507f6) (ReplayFast.packedGroup 6 0x6c64518155073e07241e78247005a3dec9a08763106624140528194804b19f411688fd108a237497e80ff01fa00b490d80a32281007e0e488310d3e005c06e87fb0b4a05541cf83cf249654dc9889257243e0a4433f8781116622ac4588903108a461c493861907c2468c38b802d088a028439b9258802f007c4dd8017131a166c942401f839220c435a8384802f255c00b8831036226cc4e487ef0b56268c3b18197043e072406e81b50d3e0f3c0aa825504a24fb44b088a110ba1f2c980814d06460cd44cf40179062005c4d395171375005e0aa839f004a007c0118017136626ecaa384c5136106c60e4883103621ad40aa82ad07f227220d8c9570efa06d40aa83b1036120c64ab8d7d137620c44e082d1136605541cf81c9131a269c3ff921f24ae490c45988ab0af6030442288dd230e0a3c1f0483190620b444e048319afa255c41889a71376055445a83c3140122d60e48155073e1ffc921921f116621141f0802d1156461c46e92570d4a49ec926927523de22d42ac828e916b10ec0aa839f243e22d43ff85a503920f3c485851722e2231c468857719f520c64dd8155073e269c2c19256851f49ec926927523de10ec67d88d7119e20c4462937f0a6e45c20d8c155078a06c40e480dd079e17542f189b9131a27244d989a70b4e1d840cc821f24761a943f985e5115605344818713051e277c4cf4dcf88663c0a6bec4cb138134f630086949a2b54ac53c853116c1324603593dc8c8f191c32085e8980b260c0f44bff81e200a21aac35525352e6e3d586eb288a473a515c22d231528761248d149437089403b8a19a41a46f231fd41d29dd18f631f85bf0c790ea601783a88c47188caac470984fa0b1a00cc0190e11285e00c8d3c935300644d44a15803256e2508c0192b69283e00c95a0940f0064acd41af803206ba502c0192521280e00c955e93fb006490549f7803255aa4f8c019249d279600c950e93c70064a7849df80324f624ebc01924c5020e00c808282cf00640b349c58032476a4dac01927a9263e00c91f481d30064074413d803204f24c5c0192371260e00c929e929b00644a6497d8032465a4b9c01922fd25be00c911292d7006488b4029803200a22f4c0190bd1257e3c4868492ab1c948e283070ea921362c393cc904f00e476147958e4a4aa23b4c20d2bed1d76280898a8e2f1a7c4af46c180da373a26ec5d909b9133e2d895a4871304bc1c444c38ede51aa1adc35b1e150f8e2f98cee82e708bc515416382c605ca1edc019055a0724903437f874a1e521afc22323f10c6e2c0946685b7087436042638a12546a0cec721293905fe1a091b282ab067412a825302fe47dc4d1826302aa167c11981a713721da426689bb0ff6169406a910d03921a7c1e785e7004a175401185e30bba12f426489b3296e11f4a5c80e505b619ec35e928712561c4c46e9215284226d216dc26302fe167c2ea8017225a12920cec9c105a6055616d895707b60dfc2d3819d0456072406e83cf04aa094418d835f12d627143fc834707c622cc0fe815302aa267c86789b486ff0dfc0bf880304c61a448be89b887b70f6c1bf84cb13be0c6c1af89730a9e27921edc2d106ff05fc13192d9104d0d7e0bf82550e160d661b6830a8637098c12a89f084c7098c4c642d586ca0b5a131c2d512ae133413142d584c6544c12a825302fe47dc4d1831b06be269c16a82630332169c0e4821f01ba0f3c1bf882303fa0d6445588831146267caa483db0d4e1ef418a892886ff155412a8251029a0dfc4cf90cf066a26d40aa835512d50dfe0a685e7004a05644da84cf09ce130ca5b852286bf0c6c131817f13721b4c18f4359839203741e7825504a2208c455954907b61fe419f95f313890c7e402926c8637072407b838485ab0b5418d83a1134d0c6e12a825302fe47dc16a898f13ad0b56a8982628523487c8c482b684c726ec131825504a605fc8fb898f134e471c4c1896b0a9e2712131c9bb0b4a2634111825504a605fc8fb89a3032e21340e483cf04a2098c7c68f9b05620abc14889c10ff625744cf8359063d0a4612a825302fe47dc4d18f9b06fe07241288f8d055e0ac4148899f13c616940e483cf04aa09443ff921f116622ac0fe89fd12050a460e482af056216941e789f684c726ec4c6822304aa094c0bf91f71346065c42681c900460944148826306360b5411f89c10d3e16147f5835f11060adc06d8717298e26e40e785e7004a17542f182510bba139c2a18fe912de134c89789b48e2f164c0bf435f91fa088c8ce431b934e072490f88ab230e47bc4aa426381ee169412a825302fe47dc4d181c9079e179c2ea85e30bba0ac4157835f133e098c16789a70ffe487c4ae88b303fa054c18d896f2072024c1428e4b208217cc4be435f83920abc167831f84aa094486789b50b4a07241e785e70baa178c2ee89a7243e22cc0fe814d02aa0cd41af896e852326ec4c6822304aa094c0bf91f71346065c42681c90522008c00b80d9063e1ad43ae87171daa1a4465d90428e2f0724158895701ba16941e7837f0e2e267c4fbc95d0ffe278e16889a68e2f16940e483cf04aa094486789b505a2269c3ff921f13fe22ac38b89c48ebb1ad400b802301b205fc1288ec90d2232ec7f6431f8392255c06e89bb0b4a088c12a825302fe47dc4d181970522)) (q (ReplayFast.packedGroup 6 0x54f4388485f8bf209620f2c1e51921188e0f2862290bb079460243f983ca0fe2333c1e50ccd211e0f28d949067079496d483183ca26923f4c1e518551f860f28d4c8fb70794adf410783ca041a3e9c1e529b51d960f295568e9f0794a6846ef83ca1bba39bc1e52add1c760f291088e370794abb471583ca452236ac1e527f118a60f286d48c4b079497145b183ca260a2d7c1e524f116b60f291788ab70794312453583ca25f228ac1e5227907c60f281f089c7079443b44d383ca1fa210cc1e504310f7e3f6946e851308841d083df23fd09a611893f3031909464fb8754842b0794648842a800b003400280c4841f079412887970f3e1a3431285e8840f4bac38841e584d214d43e987e109c610cc107851509a6156c9e08289278a14d422c82150b5a16c410381e5156d156e29a845904d20ff42d685b11b2632bc38a852b0a622f8c38e8aa689a7134c2ad44e38b5e343c29a44d389a6126427145af84d20ff438a84ed0e35083e1078269086616b42d88be30a6a134c271849908b2156e13483fd0e2a13b46db93c10ab5083e2d7826907fa134c27187d30fc21c542768db7278232bc42f83051ace083c3ac45af89a6138c10a85ad040e1f842d7872906de168430dc145031909a631482688b67070416e4579a37e00dc9a7426984d21c5219cc61b10c509a626984e30c5209a424c8c6284d34f043148d810a6a08542d685b10fc216cc6c98c9f04d2502c6ba85150e6e2b0c17f81870af20ce469a8d51111a0a044648d030aba0c5429f8b968e6f18a426984e3278236042d98535281635d428a885f1ac2083c38ec4d309c616b42d7870b27d5083e3e9820709a6138c42f874f07d61f6c2d8820f0e3a2a5c17f870b07322aec1d18a8e8e3b16b42d885470a86194c5f045358a6a0cfc10a8207032216b42d88d148e374f046cf45578dca0b9a29ac53506da155a38acdb70e2a366466284ed278a376a38acdb70a0a13bc8eb8c9e8e2700c49394535840e08543898135031214d42788d528a6b1f4c2d685b10fc24f0429a4713992a4f146a9862909da3542368c6450bd11b160188da88c7f0084154462989a6124427145dd862a53ba2bccd511a6a0a043148b0c8abb14548b844eb89261ed2269c4eb09a64f0461c84d32782182c2818caf009644b422984950ab709a463844d38fa61f6c2ba84d30ab61eba269c4d30b5a16bc4c0855d0aee15f4583455d8b5e16b44c08b050b062c0a2adc5790ab64f142808cc50a1a15722bcc4f509e615762498d988ab7376c28584931b01156602983f489a7134c2ac93c10a0637c22abc36b0aad1566269850326d1155e2d685b11585134e2698301028a0c1c3e985ad0b621f8429ac7551585145e35392b123dd134e2d7851709a614662c1857716d9134e28c85ad0b6216bc5b084d316d1146628b8575040e083c0f593c503da16b46b38519090a126c2ab878f16e514662d685af16d1145e2ba8207041e07b43ed87d31a3d12a62cd930288c31f7c3e886ad0d520f843aa445f9516297c1d18a60882f0c0cadd435186a2276452683390f9a276a1fcc6d10d890fce346869313ed0f8638687050bd10e162a4854317f10cf625d82d6864b0dac191c097052305140c74017802e12dc00b84b90bce17542f185dd135a14fc4df428f8ede509a123c7250ea906c6ac491be81fb46143929326814b1fec35f402581ba28aa00fc3e505ad005e0e48831002e007c4ab8025045a03743fd85a50d3e237c46c8885108e24848d182b701fe03f498b86bf00aa00b432e85ed088a1a1c48a891b10f24484417883926762e2403e9341032e34c2012c831003e255c4d98017045a07243fd85a50d3e486c9e38025014a48442ac855b052102960e4832308be11841f880dd048e06c49028a2b2792495447b802d00ae17b430988e50d0e457c48a8765014a0fcc2ae41b183920c8c2bd85590ab606c411681c901ba10243fd85a503921a7c1e7825504a20c9435f913b1256248438985172426461c0a6828f056d0c962f68613087244dc48a891b122e206441c881d268218ec0008535082d0c8e230822d01ba1fec34f91a32992220c8c388fd108a248489380ff262e1afc01685ed25010a4620481c90d3e0f3c12a8251270a1af4943892b0e26145c909814d051f0c9419e852713a506c611681c901ba1fec2d2869f079e4a54944883d251e14648c38903056e0c9431f402592ae20c400f89b32436005c0e487fb0d3e06c4441892b23464c5c35f85ed004906c60e489b3045a037442280fd01fe1fec90d93c7014610ec29580dd0d3e06c4490918723460adc67d913122e106c634f93170d7e55e48989330804b33ec461912a803f255c00b822d10621fec0e4801f004a49a406e869f0d7a24ac42280ff005a24848c388dd02aa0e7c97481c9051e26ca012c9b3004a269c11687fb24ce23ec0aa83e512c100960e4869f01ba1fec4d98025245a072406e869f045a009444182b7234619f433f87fb0b4a0a4446f884701fe03f402a895303610a460e480dd0d3e009444182b7234619f433f87fb0b4a0f3c123921b278e0fc4053805b052210f40d89295279220f42bc8781120612a438e871b0c7d0a460e488832346486c05383f1278e037434f82b70c2a19f433f87fb0b4a0f3c1238a2b087215e43c08cfb0952241446787151115) (ReplayFast.packedGroup 6 0x41a3f2c2d30fc9275e2fc8ad48e131ac438447318e62275a3bac77523f5232640388c888a31144ad652bb88aa5492957c0910112025400b80288d1f1a3c34582d3002e17a22adc2610ab5223e10f888e977b2ef4040529f8fe64aba935c3f124d517962d385e4909f0f3442741078036041a936c1312af52d9e9368b4696832d9c5a0517d89fe45f27becf7d25c145f6282917ca1a30c341c48310a08713dc82190d093e3529c4f84e4b887641ba4f3c9e71c954a7600c8754a53704bc10c51fb85e20e5a47fc13f0319050e3f9814311fd2e1e3778b86a3db25ac2925041a3da41048fd8914a52b2d5459e834316414a4e4b2816128160642948ca7916e20d1c5a14d5d9aba134a931d26314dd4a365388b550a9e2d4292cd2591685450618683b905e5034e4fb91410f2e134a066c0cd01a600a2921d24314dd49a695f922d8a6e48b49348a78a50352ec53c854716a149e693c8b510a8a2dc293cc53f0a822d52936cadb074e2de2571c3a115c549a6916853b16c127f64fe8d94a4c729fc1d18a6ca4b3517c5b9525187462cd25b3cad3074e2d9a927c141029200a2921ca7f074e297291ecb57074e2b3a916c5370a66153453a452fa45a2dc42978b60a45b15042958b64a447051c09f80288a6f29c45a885371699487e8c189c8a3eb28148fa521596a214ac5a649fd93fa1c8c9cc455b839e156a909c3f125f148462be8b6898570834615520d89ca2502905c6070e211e1e3c3811ea40f181c8fe51ff89c6052a8fec7370e213a9e01e8ea68c5b1cb431650398e5a40e2867c1df219d2c162bb8b04885f01ac0b0842ea3f3138ca4950cf85f6433a8fac1a90789476e2e685d90e21475e4b7802909c606328e4c675054905b6151816d0fd146e60b08732a36744245bf83d30c462dfc1c682149f23187c3994b8f88be299a5bfc2a50546175ca604aa996fe2aa4541834315251bd637a830a96ff2dfc1a08347171d38460bc817d1c2137e66fc8f90a35f012caaa5197816a504a8c8c51b09a5462e05a82a8a313180488e45fb8bf617fc9f18fd2a2ff180c3cd8764873b0e743ba8fdea2fb3df47c151798c0255b4a9887a50f3a1d928bac7df0fa21d528aac7750ef226a28a5c6212ae145263ba839c9e173c2c3f4514193ee1d4289ec741204544c63f1821329bd44ae33580baa23b199c34a51098cea442288bc77b2849444e406888c82db006c0b65109871e0a9286fc6ef2395433e1ce83c4a15f173438e50ab83ca10b2850c55b0e39421639584d286af0d5c1f08752a0cb4194a8e844329e941b62ec91caa0d3125c94250659de23be421e8e00a087143448a5041922a14448f6503f8cd21dd42f44d5d9aba1cb42f44dcf9b9e3bc421c8ef89b9f10fc6e74fbba07e3eec21c8fc0a07f10fc2198fc6a073107c3164bc98afa2f22725cb851c962f3a5e5c5770b062f2a815c22914493fa62c191909fbf1de42f44f079e0e3bf421b8e0c9f3705f40bc8e209bf346bc0bc8df89f2718948e54f91a35e37f27c7c73f1dc13e367c6850d0a1e41ea7c6d0750a22422a7bec5070a12140c86a472f8c4610aa395c72f0e5617a27bdc2ad03920f5c14d838d12de08627afc1af0ae119ce33984d29ebb0ab40e48387053a0f841864f51888a10e47014f458cda17a20b6c02102d93cee1c680b50cc13c2e1c682189dab0ab40e483d70f4a1a3434986ef0bd13a263ce87a509a5395e25d95749c970d1454d4e41840608444d981889afb05f46be4df79cae418c21b90648fcb1f94a5549c180d627026f8ce570882418a6edc0b101e936666cc87470e8642e26dbcdb7212e10e48484db7886610fc8504da9a87a504473f84351d111fdea3d8da90fee39026d4c435086e391a6cfc9f70ea53666836873f20d1207e3a085ef103d36566b387d72731364e05689d10545360e05580d89b0334d434a4d7d82f238526bad4f31cad359e3858d6190021ec26a9d08f2112143c7a54d518fae1f343a944f39f1e3e4c2798f909a9b04cc4a64d3593ee14d268fc041145a4b2c4b788329a231e7c39b4d0f80aa18549b54d03a5521d5c30389f6998b281410c4caf824e00a2081c10d0206086264fc9730f5d32564b79154946f28ec51b834314913246a16830c98e34af44e44c63817600a25c3ca0f0ad52b1e688825695132e1c5448ac697272f141a08b929873178419d861f0ca930ae3ee857092bf46fc8b3895e980b17e42fe8f88972f00dc6c18aba961b25ac2914abb806e32aa553c65b19752a5e32d914a816f02dc05987148ed319cc23e45698ad21da2547c78f0d092a2e5b38b570a662dca52fca0f0ae12806051857893b706bc23a80ba93a70dd44068754939351fc5f141a9835a06a401449c18a3e4a724dfc3d502be0862073c0ed01ce13424dcd34d29d126ce09f814707b5137621384dd27cd0d4617483b106a126c614d934c8b1f20142c785bc935b54540c845678a3615942b384d303ca12c21efc58907bd269e11e89a582c206324d1c3b11665267e4c5898d87b60b1a4c1c2b91b3525f62f7894692c317bc88e4957a3e6254e8da84e4922f074410c4915922a245c7be850b1eb9245e27984f51ec924569798f8291931dc41da87b2916b02d410c416786a6059a446c7250eb1222e445817d02ee3c62445ce2502f2383a442c71110ee1b9c374862890ef))) (q (q (ReplayFast.packedGroup 6 0x569630086d0aae755cc53f55a1898a51daacdd54915855636914876f25721982037c44d00dd2e061a38b80a18b082410890c4ab132044a55499f85e2267aac1c9b90cda521a563c037158d55fe50281ecaaf709c4163540da81a084496b557784da2632ab9cb790a9e2dcaab7c66b1a7955ae2cd81eeaabf1ee416b4fcb8a0a3f2aaacca490a9228825dbc66d176e4982aabc28329ed147e28f8218aa9f09b416b42c385860b5aaa4c26d236943e63e790f8a8db08b4a36503fa07e0e6a4efc27d00c3018413b472b8e56277aa76c337066a1f3ca765545a1161cfc843553f84fa46d2a9ec9e303210cce199926eaa730dac0a541a3834602ea5c3c5d918562e1aa95c23d0315548e0ed81d30b5950fe00a943eaa3b33940e18c848963018c22784b0aa37530ca6e91ecaa2b1b7c54fd35b04b124b6560892d153d543e01880789d073a0c74784351ced281e50392bca9fb080c2de54f5a2960204ab650938f2e1e7c3b2492d82e624b252cc69d14b11af63fa86bc939b424c4e645658dde1592779ced111d23bcaa79c2f72b610a4e1bd8292a9e323a471f4e0f806600f470754e58e7e1c02187c4e51c8a0c3a078c0f104ed51c60ea93e2a77f48d47fa8d06a32347449df85d914bd396e25f8e5aa1971a7c4824bff81da2ffa408c7d11021410e82187e08c5b108c31641dd80b2110421f8c4083ab07740ea82188acb47642b291911c89431605d896a8b67028407b85b298c71cfca57441d883a12cc2568c62a0431cfc6b54e9592e61eca746c76f28e1393e7dc94fb21350e5e1cb83950f9a07fc2de4e458dde4742444ce951c9e39b472288891d192626824902121962224862475d93121d7287acfb329f642525e8c7cf29c91bce9a694e90de51d763ae90d509da43d2379c397072a1bcca224bc9834e15b2583cbc917a12c0e583857d1605225e2418896933f0bbc4cf54e58fae1f7c6ae54db892e56ba87cc7d70fbe1f8c6ae49b993724c72866c6230bd13de65af8b3f07462cc231fd0f9219a3de427c8f60872719d41c9863f0fc15346507857291eb00cc02a88f4a9971b5c14554c98e861d1c78a53f188e64fc42f454c796862dc41a18b24a98325cc3d854bf859a335a88bc3c505f6445aa5dc3d321be492245ac0b11169390672082c6a9730164a7d889aa2cf1a148b3885ea81f0054a075469a8d23c2aa5bc0d701a225ba956c74f2559282e50585e092cf259c704843f1c01259e22084451df123ae59e8b2f07462d5a473c96711ce23aa9fcce65088241ea0f5c72327f1079e0f5849903cd2cae53f8b2b16914e9e9d38a208f231fcc3c854a7a94e29e2a59d10f296603faa53cb4306822c929d3d3a71475522ea458a70a93b366c252547f82d251faa44cc2718921e2c62246f58dea2e92a41c65d18c951fe07894e492cf41dc4b38e58a8f728ec524834714411a3e68887970c461a3aa37c2cd1b354e1e019803f1c494ce683a94fb1f4d45068a0831085e70bcc98e9338a6a71bbc2704e4b95ce15044ea4ba586164e1c1884b8f974a392c72c4ae9a6a6096a548c0f509c5117e22f8b8f15420e8454849d595d22752a35d0810e7e420a5a6ca710a6314c45a651d58d3a037c3f791d4a8cf1244942545f869e206c12d543d8a4e2c2219dd575067550e62228e749383270425a542d8c4212d2a13c25327b20f82a12c20504260642a11c65d197550861f4910909a5467e101919ea83f14cc5a0541d8c4242aaa09c29f058d4fd635887b901e6553a213c6d50bd10cee8da842727ea189c19d54118fa226329f5c6b127d54fe6392842ca7db0cdc4e08334a7d703cc16353d3853a4f4a4eec52113ba148a9f3c4d30c461cca9f1c0112b194f763958336a7b319c433a851492a7254c98e4123a926530c092812302064ab26b3cd670fae520a199c20b058d0b161f483e72212331ca5e82c509a60ccc78553d5a0860bca8bed4c30551441e025955a9f1f3e3c7714e5ba29e116a5eac2bd29952e9622084331cb52c16406925a847f08fc40683ea95e32e7460349819302160c58249d595e22e941d28bd48bb7441c2ed850313a93df68be8f7ca5b7177c96d4be98aee160c5f44d298be6185469453d387b627b29e7cad7032e2cd29e2c5fd22052eb61d38bac9f8b4f147e2525196e649445a14ef589de3bd29e2c4ef1f79424e28284ef21254f06821894c95e32ba457853b9a5da096a9d1c79f0f2e42129b5d5b10b4147ee10491faa6d306bc2b9529b82aa077cace50998fc61f543a8504382564a6a820d09921361e2484a4915a082245428790429653202c59447538fc61f543a952d98c0e199c3cb8694926b03dc49a5111a846444496c4673a9621cda337c66f0ce54d3e9b8919489bf137c8ca5327901a091a83ed32720ee10cc83e5327887210fc83752ed807e4bb2888d4232222143487f525d8f8649726cfc8011b3d4c96040922ca47b48f459e532390021eca990c203096942161ea9084a5fb514456152f987224e8c17952f387c245d257cc5850b062be2753c0391d4d4bb601b803b1d5d4ba638587b6a5c71f5c3e68750a5c34b849b751698f1645a2970d5b127cd034e40080d2a5b7174434a52d9a1b2143c869437f8b120dfa96ac11924d547ee10081e689bb176426e420f8d26083a6f1c43b1bc525561b789548bcb08842f241078152) (ReplayFast.packedGroup 6 0x1fc434e8ad906de1932ad5d47d14ba53e6392872886af45541ab547da9f251f2a82c0dd0d3e286aa7cc547098a2b3aa79c33b257d53564b28ad2a943131456b547d8a862b5a6b0c44d2249280e5018d60a8a7197414c44d980721362a23c66b1a453a9e9768ea68e2f518c38b529d90020fcc346929c996b32d45a24a9f8bfa2a7a68ec05918b63334a828d1c996b024c1698cb5164d507ea298a7890ef180c43b541183862b1a984d3291f9d34d63008d352ad9361e310844d1b0d44568e591d1025a0632842c085120d3cee01893089067094c4b782a9054e0f6c4194a61a8221b4c3d487ad288e50443d487ad122a504479d87ad242e1e943ce866d2686094c88a8e89210a507c1f98a6100421ee496954478d6256ac25e82d6a83f1bbc6ae84e8a82312ec4885409860253ca496c92d141b1b4c995492d850a0a0c49640f580ba03d2496c92d141a47061b58fc6941b13145068607002e1b4c83482d706d60db48e08707100a1e9c3cb898b0b7a080c39d866d1aba2c228e0c6d306da4dea8bec4230a4d3a1e22084331d0d3f1e1b692e6941b283424984971ef9283624d8a0d1d170dac1b69476941b0c0433d836b06da0d9436995a1235e3a2c7e3849709720c041b2836d06d60cfc13c82d7141a05040a4941125f53f1e2cc95cf1022080c39d4e8b86d60c04369866d1f8e20142ce85991d15439e40285990d263a527e3c66d06da0dac18095a1235e0d9419f867b092e12e45068237238128365068fc71cdd3a2e3d9877122f938ae8738439088a3a2a5c5ce2b171638c29f7d0010949439e873843b1d4549d692694d524e91be63e786f8a6af024c0914675854e0a8c33a9408a4b319d4153520da9f6389a81fd531122240fa88ac7a50f3a1a346ae50af80420bbc3305065899a13247e5c09325013f1e5b3855124853c1e049836d099a13249734ef596aa2c8459e817f14e1359e2228be3887643925c5c43b1f8d2a8ea508b449507130ca988a5e92274d5c5a448ff97162a8c0ac8a828ed30a3c3b487ae840f244c31d40938126081c0a294b482b7056c47f42eb855a07244c9921f07c108e6906830c840f0444103823904260dac0c842078222043c1b5818f040e3d1411c9183120e0bac22695dc85d7081c1b582cf04720b2c0c89183120e063c16984c9099a0bac17f94f9028e57ec77a911522fe359ca0f925885d71334264820706d608e4317918320ca0c2c27282eb092e1d72175c18f028e08e40aa89e50136460c18584e5059e03dc7e58be3283650cc2bc82eb1e0d41961b584cd0992081c31782392306241c8cf82d3073e3f2c8bc8497090657a42b887d30eb93f2e11c9183032648547e5941a9deb08e43179183242a506ca1985f91f952f8e5f18d6724790bae1758ef49f97208412d886b113208e4165918302de0b4ca3e8b8f0e6a0d3c2968b1516c6511c5694207821e0dac0c782390322057c48382cb0992081c11c90af2b3d081e26684c906d608e4165819102be460c483919f05a60a2c38e85d91f26081c24b9531041e1d72103c28b0bae08e4165819102be460c483818f1f960c1c17f8207235a4fbc66390652429081e2ec85cd0516081c8ed8be3198e1df4b004fcb8472460c3ab89c89f8b3f2c7e2526da61a49b4ae94a0d959e2d4c59e8a0d169510b6311842ca12b110421f8e309cf313bc73c45f58bf217d24c4c989212958460519578ac1f1394186560bac1616142c18adca71f177c8a045fb87a60f149c741938bf6064ab06c70b0d2657fab05cb730b122b5ab04c0311ab24f12b03d48f282e26d2b02c60b2b3d40fe0aa903eac072cfc56883a1166157ae17e839ca0cb03dc14595eb20ca1fdc9a8944cac030a2c6838da9289a1fdc0d8906486870d0c59f55ff82aa25cc9915133a1f214a23bad1330ee94a8e3ea92a2a22b44548e7923cabfb082493755fb82aa181c17f848313c657de5db8910abd701b431584c9097a10aa7e0ce29088a3f02a69d235058e4faca6955e18fae1f3496c4ee1a10e3d240e18ee0a15f42bc14555df8be61d1c4a455dda83a3f3e91a828a8beb56b47e785f51fa156b62f985ef0bda3f4a3bac7750bd138ae22284391c554f1612d950727894bc697895aca88f1a7c9e5502b8d6e511a0b9c1732055576e0b995db044a294aaedc17320562a6a59acad716e60e9459a492d8da612dc262836d06d60d9433d833f125940ae116902aa19b199c86640e581ba039451f55d5815203d2adfd40f2925298637793e6943f287c5304a85950a2a52addc907233e02ea5f9c5a50b5216ac5f955b9a18a0202adac01913ee1f6a5f3c55b04ed0cbe3a38be682a7054c1974f1f89da3c7aa7bc203042226cc0c6527da4fa0c42681c6cd1a0553862628ac2a82717cca70863aa76b194c3ab4a91a9862a440a54b93809653da1abc9ff06ad2e065c08b92a5f302d497c46ad8bfa4ed2316c6ad0c594a7e405888ca43f03aca094c0d876a303226fc16509bd1c2607987089e8b114c8834caf84aa32ba3e0c2531e8906563e0819492bb0f2c4ae517fa43e4b9a68fc0171a3d06c62fc81b098e331c49734b038f4645fa1abc72706ad22163018884942b181c50a49fd844e4a7a4c0c15513f91a6e4c08b028d331a6434d8862ab5b2dcc5b4858115ad24b6560892d0d3a0e145598541156156ae93088c91221)) (q (ReplayFast.packedGroup 6 0x4a8a82dcac320ab13145845051850a319663284c7227131960e7826118ca0c141454c65ac0a319405e94b898cb016405e889b007e4d1421f8d2d021612146df8a0d265619946f586b518c932d69c58dea8a3314649088b7290e30b4c65a45c3888a171c2e193b687571fbc3fe83aa8ecf21c45c442df8ece0b7c955468b8c0e1a2c849504f8bee44d2361c7e70fa21f7c3619188a07b0a1c0c75031846205141bb818d25be40be0498017296d40a604980170b622792809c2d7201b0ae414546b3857a1aca785c209041a3c2a28fc51f09a53f760d784e69faf00dc9bc40d39f86034a7cec21d044229ba1e4c3cd07922c7a7cbc5e91316487a501c70b1406365279ec9a91aa13b6e2fc8037223e21a412d4bd197a21482769c203042206326a3c691219d2b6e00580732285197e01080130536263203ccf970cbe01e413c8fd68cbf404c56d902d0cbe351c7214e558d8248d26a3c0310be603dc222817d260e01fa56dc07904fa3f5a32fc07904f63f5a03cc11104c203dc72180311e0e404c32f903100f2407c72a8d4880f300c402a8adb10da20bc0be807895b72b6c6a34e558eb6219c1d64d478c16322476991bf092640ba6a2c1c10c992b6e018817d08a6111c81695df20511ab601b8adb0b9248ca32fc0f720261ab4436882f1fae01540be950e87cb0b5c1f2828a8af3018c225809885bb3e746a2886d117e0b7482782730af2110472a45799a8a21b445f8f9d05ba413c1398287087e417a16ec57905ba41847ce85f91a8a21a448c8865118611fc248905520b6028c89b8d190b0255e216ec493209e197c82f8d4705ba3f747ce865f20be0a1c72a803f1a8a21b44178d498882135a32fcd4510ce2074436882f05ba3f747ce865f0c2a110c3628549272135167ce8d491db646fc83084931a8935267ce84951a89351e142903c9a8b0eb4827465f9caa0a0c8a8903c8af3125476d451780124eb216ec2dd04fa417a16ec2dd057240341568f9d1a9235142f9827b1caa09e481e85171db658548ae886510ce21e440e961311d20a5c82a85c50cc6197c2bc86390c761fd439c92868a2f09ec72a82791a8e3cf413085170615351e7ce83e310da22fc60d96008af3110c23f904e870717cc21e80571e750b761c182790616585c76d96151f3a09f482f85f3036a0ef413d82dd1caa03dc2bc82d687074d5c13e905f1f3a3564436882f04f240f41858579070603dca9090510d8248d4218817d00fd0e0e1c182d68af309f482f8f9d1ab221a448c85f30d6a15e436990608af31a0c8ad91590cae4154950900c87070e7c13e905f1f3a3564434891910da22fc43288792c2e3b6cb0a803704c2351c1d8864d058a4034afd90610cba275c63294530af2466435b81970ec60e0c9588928abf7306cafd5395887a4e52b0bd61704f20c2ab0bc279061a09f482f82610a2e4d5e13d8e548a2f011c0ef839f1f3a3564432887911864d5c06c91e1015e403482a8cfb26c223a428b91a4a6af077c6a39356ac270ab415c9612ac2b028c050905513064032b09d3fd2019580624a904eabf7124c827538da37e32ec43385c52719447e050911f106e246499d80c9074a2b52aeed5671d4610fc74055678882111486c54d59aba10b26d7c4151b5e3562a4ac4ad08b551f60aa88010c861924a60543d8e0626a24f0c7cf13c1280e0aa8a02884f1e843cc8737084d1d263fc874895d317e457453f5a9a61ee29adc26f05ad49de16b8fd1857e0a2a7dec7af1f7a3f3e6a887ae9f7b1db43b589a89a3300dc68c915c9e3f2d2c59e8a3d14122d4a56dc5fd26b6096a4e0c21113811826089892d0c1128162928b0890bb0dc416b460995b6217430386090ba2173424b84b91f7a16f43e78f1f02b652545024fbd95b608f478fc85d0c0e1804669c757292d2b766828fce908f149c29187cf0fae15c44234adb90ba181c3008ad78eae49e242ec6930906125c56b86070c021d5c42e86090ba22b6c56e95a083670ec40d94add812e46140c7954915ba48a48ec875c95bb0f145d24adb896e18243008adb012e32a422d4adb8c0e18043ab95a095b349dc3a387431fa12b5e369811305ae181c30087570b9a1824ad0809722e6277c14541138992044a569c33104ed044e0888f070226133430086070eae45fa502d1cb0eb92176303860110ba024c26484cd140a2b463ab92e6940b3c1c42ec92d0c0221743038757140a2b3ea3b84c5292d281630386010eae08c48c1949b098a14ba42ec4970c0e18043ab85d5140a131411b92fb09361f3c3ea84b9234e4584a1f940710ba0824a1e4a058baa2b3c118808d010a281424d814503d12b3e3008607159b1d5ca3b4a5d82920132517d3f505ad1fc63f885071e3d1fc67de84f11e391a2e40186030f2e1a2c3618d11084d19363268ad70fe2132c56c47f18c9a2b5c5178acd098a2b3c569864d15ae12e43268ad728fa29742628acf047a0dd456892930fe12b46a3e8a5d06ea193456b929f0fe128be3268ad7294251f452e8093145e2b7456784b915a2559c66986350812102ca6a8adaab5746fc71254a180e22b745678ad315ba2b3c3268ad728fa29741bb93ff0fe12b7632694a095a7151456d47f18a5a2b4a326d47d14ba024c517822d0b6a1504295853f15b62b4c567872512ca0584894840915a2037cad58add2c16) (q (ReplayFast.packedGroup 6 0xc2a0bac119027504de049934880f3571c02c4005a55618bc02c83d307ae0e7c09b813505f605d401f85ff050a0a1c03c825b10ca21b4890888710724d2407b80930a2253eca1b80c501360a8c68e81b1000a3082132c21f04c906c62ff803f04b621b441c8d1b036227d410f9378800b073c02a83d507a20c5496482670b8a171c3518cbb05ca00340028ac700ee4f2c540451180b21e1c2828c8084cb45649fe933b13ea2b542c487ef004e21548bd41b18bfe00fc12d886d1072219443c8d1b03624cec95989f480f30164955813702ea53ec2ff803f04b6219443c82fb073e18bc0e78213040a0f541eb83d104ca34449a480f7090601e460a8c5918ae316c6349501062a21c4474817b0e2e2c7a03cc0f70bfe00fc12d886d107250dc55d807884cb11046224175850e01649558c5102ea03dc9a44175839e307402a803907a60f5c0ba934326de33b466e918d2aca10c421b84a716fe33620bac039039e30746649379050a20d4666875b1a9104de09b8287050a01640e78c85183a333402a817504ca18e46764265839e0a1c60e8055050a333464293a1023e4aac996805907da084c10283d71a224d2466480f7049a20a49d84137823e0164109820507ae17fc8ae886d107204dc688934901ee120ca1b8abb1a4d04de02c85ff023e4574436883925560a1c9968205042609941cf862f07a60f5c09b8c8f054624d49a441378bfe4574434891910da20e4432887907da0f44a1b89f5026e508c9fe933b13ae1a7c3f78589255a1afc288892b10ae03dc3f28026826f04dc0e752ad8bfe4574434891910da20e4432887907da073c4fa92ad026f311465e8055026e0932956d42327fa4cec4eb869f0ec61fbc2c486bf234246aa647d271191d4aae05e92a38942047a898c2c727d654a2225d1312c0a0c043a984cd089544c6b0281e3008602642bc95230faa426497d91309f031d045be41c5838a3d5c75c81c71f01458e0e18e9c9e1f11141d44eed8886458a0e2ceed038a07047874eed9dda070c85952a1a16243fc3c590fca4e3141c02c433987de0ce28a9d4bd22a51da63b484a4a393366c3f491c9297a270426952618e4a48b292cc69f056d4186b0692e88ac31584005826a9f2f0db43ab463b8c2610e431d49db8bd225cc33387b48047008c4ed49ff93fe41825dbc7a9176d3c2e0118f968b0317e42c046b384163c2a338c6710d6535260198d48a47f03cc9fa43938f9a0e4a083c4a1020d487e92c923ea12720148494c05889e30122bcc0450af127063ef89c098bf0ed462f517d8e5a45f2753c3fd1d4d05ceaed85b502e504be09792f8a41319b490452118d56487a089c2d30225036602380d9122f0764250891694cb08bc2da8a65012651b24aec3d727810df61be895c933f09544cf5189ab3a546a8a9c3d12841276e00d89daa2a3164cac651478bfa545289cc6cd29e92f2e2f794e4960f2f2c583480389424ab2347c8030d1d0e4e3ec8392a26b0554a6041238942048a857c6072745424e3b794e6a0c31c9c0b347ed879a1fb438c87caa0a30554118957e9f130ddc3ab46d18c961b423f2c21d043e0884512472b8fca080424b82cb100a13147c482530d264d0c089866d125a1cac828905b0fae4b6482fc79d0de9416e34987650daa4a72828c6930ee20ee43b286d52c193e268348113125a404a648c021215e4bac33047e5ab9e0b2e304891082271334089891119220b2c93087710fca024c264849726464b9a648c66d059e465c3f2809305960a9c930945b0026008497583b71e0e052c6484d118cda4d0ca3447e582221f925dbd3431a221bb415e8bb68fcb3714303866d04a61f948c793430f2e1e7c36a85e90dda0b2c5db47e585961f946e2860705f257da3f2c7e50c0e24449a18d11041e0a2a3f2c6070fc906ce1de81b29f071494291862708553dd6a0c912c814b03fc8a380a48b47168c60f4f65a4464b12791c6070d293aee8d68fc30cf1388e186943126390cbe30a832e952f3aec54b8f65088210fc7114ebb9e462a5ca7d8f64980b12b4a024a979e4611fc7ba84911f06124c7c484951d7630142c0c0a3237e2a5c32d8d190b0248ca2d1c5a311ad3cee21e8f3aa0431d1c0be89489e77015c0188f3b04b65714432853d2b013e1e0be8f3a9c47388c1438f869e43139418a82dc9bdb12043dc47458e8a454a6b8cf211f9935be105820303d1351e0f7864c9a5f48d49f5953b29a53196a52942d0ca9211e01481e512d64f844234ae986f60a5231cc4410bee0fea267c65d01360a5a225c2130fc62b0c973844b0a4d128689c81cf04c2128414282872995128605e8ae9099e128467f44cf8c722ba49a284cf0fba08341e88d4706152ba631c8ae9017a319424a8cfe98cb133c1854ae9a68a133c3ee87d5041a0f4486784990f5d18e635a828326ba133c0e7836b060218e46678d6b184e31943a8c031088a52ba31cc7d50fba133c3d887e30ea24d141e9820507a218e44ea81e10b7a51da31cc1cf15d2522469786152b5a1cfc2228cf10c7249c4b044d2f9bda1e2c6f54ae99a5e1cfc6758c41196a37ac0188ae89a5f33c46f98d2f189200c432e8ae898cb40846b7464f8bfe110460544cf98ca133c3279138899f0c1c8288c65042608146b8815504261f9c3ea820d0fc6416c2678525229656a498c9441142a) (ReplayFast.packedGroup 6 0x1f543ee80452aaa1ebc2e88205041a0f440f485fa8093030c002804905f2046c665932f000a055c2498cec82af062c62880050186581460e935f190a4e841038ceb0c16073c12587dd041a17b4248847f225a33742b8801507e2028c32d937122de1b94670411b8236012400280c32c0a182c103932f225a322462093ab002617cc12d886d1072305400280c32c0a305c1e983d70546085c14c8c208237030c00280490c16322417c9605040a083410b81e9023652846268cb1038e0c0c64b411b800a182c0618c890236356443688390be600c41e983d702ae34ec62c81c32682346468d936f1a71055e002815708fe001430580c3191231cc89680150fba08342b8937109ee31b20abc1190be60014061860b225a00540e780550fba0834935824f1b7215c49b884f71b65046e01881cf000a030cb02820704960f4c1eb8cb71a7e31e408c825710ca21b44258839042e37740e19341027633d4696936f1b7d012602481570426046c6f9818b19020994002858109223792132c00508fe371a109c15704ca0124103821305063104018811b1bd632d412d826510d2246410380050d0e1e242488ddc84270a0c0ab80490316084c1498c1485334d040e18c3a852700dc9ac88691232030c00283d307ae55542488c45187616046d18c3326de3082109c157039e1854222873f0e25062e24a800482af33c41038ceb0bde073c30a8049000a092c08d8ced042e33943c4847f19ba0fc432d84f519c24d2c66586df22bd046e0619555000901260c5821302ae084c0c5800500960114024802b0235099610385f31ab5046e00281cf04961b4c63e8c45197a37cc02a82e110ca11fc6e183f10146205c08c811b1a824d2c6ea4213831619ec35a8005008a012400987dd07a61f5410683d70996124423f87af0ae2084c13286570cb619741558d2684cb32ecaf68c14842700140248205009608340f48c512a3a1a6c672418b83161334995418b800a012c02282070186084c102818b21324b9a103d349099a081c04980c304261f8c292922c840f4d2c10b80050c0a030c896847f002a30ac9b88285040d093e23f8004840f081c186421789220012103c0c3220e00120eecb81150a2aca0ddc5f91945030e26384c9265501ee3f28a31143d01e6042808d005101662ff803904b621b443489191072219443c943704ca27d2002c00500f6030c02c8c4119d649c465b82831aae01e46f58cb518221ad499583070ea60b9203cc0050186016414c8c4080b301e414180c3000a016460e81dd29f501e603c8ccd06b2016203cc07900b200e419781ce823f476c6024079839e185402c8cff00f2226c08f803f04ba12844328c8118b2448418a8560836317c495340c380b201ec00281cf018633fc03c811f094231e46408c590886207c1808c5a818700149c981cf00aa0164038807b04c2030c22181b101ee0a2c1808303128e24c20d8c059000a01ec06181b100e2073c13083d707c906c60e780330d6a3bb20abc6d319d9030e67580c301ee4cac50686b51bd632d465d40c38c9e073a03dc005039e09841278071051600140d89343049e073c02c87e7042e0f4403d8ceb0da61cec07b864e80f706c433d93430526001412781cf00aa0164019939307da1f9c10b83c707a2110c1718c0f199e332405086d30e7603dc049807b19c6081c6878829105a0abc1589121049a20dc35e8b8902ae030c4958f9d037607f2171c1cf088601548b680f712590a4e00281b1049e073c02a805900f2226c08f84a118f23204221897d0da64db2127c1b12686093c1498c25053304445064293800a06c49a1824f05c619ec02c81cf07a60f1c1ea8283274a309c60e8c0918420974432886b10f2229c27d84a105ee305461180a106f60a4c58e829905621b4c1908663166e0eac94344fb983a309c0d89343184200149c9811f182e16cc50642e398820a0c6ab424f800a4e4c02c85111ad633ac01f825b10ca221c127800500b24d2c6e88dd909f632da127cd2d067e073c69f824f062a0dec2e482e28a23144407b8a0d036114460028059067e14442e38639067e1f543f187590e8e10fc04b8a568c7300149bb45c787aa0f449d34511867e073c130811105150b9604983d507a22672103c055006617c430a8443040d06c60e781b10c2a01641f682e519fe01e444d811f007e0974250886510d2320462e8c5918fa24643c586df267e311c9d742e580b206c41728ced087e53ec02c42e5836201641e983d705ca195c32e82a519920d6621f94fa85cb016401c81b10be20b9499b891a85cb01640d885f1000a073c13086830d6a4cac0498111099a13247e3828a8363001402c8deb196a17dc675803f04b621a448c86830d6a06c4088932a8363001462080592b8e33aa09bd43f029501e69518786800b0a1403c8059039e0f541e88ccd050e307400294251a9211044148aa9103244842268cd929de157418a939e800b04dc3298079050e30741428ccd000a333c02c81b107a60f44385817d08822a3454983a3155506c667893c306b101e614281b10c0601e402c81cf04c20a1ca658c25075a2194435912111320b94a7d84311b1e19543108c2f29de0c54611934b271230dc27d8c1685cb016439a94fb039e49c42a38c17037e0bfc61141b1850e0014142807900b2312427c8c372696)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37bc98d8d9712fa12046e4891b183d25f698d8d97126219ec2528ce91b6210cca7d45a39262320c2d18d9712ef124423f8de70b0237222d1c931190600dc2d584ff1bce12042d18dc8928f16ac49acc1f27ca235a498c931092a365a498c931090a3722498c5ab0b4e196c231891babea235a2b3d1a9257a08f440585672b5d244e3b18ba08a6b0a948a985350bae177c0af91b8916b0fcc9cc489b9cb253ec712488d812e52d2155c093002e023404282aa910b024c00b84b300c60aaa438c871087e3a1a438c871087610e473e4871a87242fa423c373160920de38593b4906b26a48d6483385ae0dd404b89f29063125422d481f83ca449240bc7a902aa1a2a3f4c5f9245e096a2f8c283220904ae2658599100a4774262812a89d70b0416b412b89d61fa43cd812b0b3220142de84b908fe07fc10084c3225a004400a85f126e2148c3858b0889d704ac2cc880509d6124c3da876d0ee20aa4009897689d7205c2cc9517100a133416b84eb0fb253f416344eb8b32201427548178fd204ac26680170b32545c40282d7058209c427a8973041e1ed2131c2631eee2a5a3f4c12b099a005c2cc9517100a132c26284930f6e1ebc64f82d7225a004c9638405a9fa101212ec25d27891f9620282d68fc335647ca46af9c42458c70544058d5e55ea095c6050d26166430584cb23d6101420084cd002e545c09582d72a9e0d4c0b380cb0fc914a616b8353281904ae34985990c1620143f091eb051e100430284b925de04ac1b59496825747ac2e885cd061a4504a74801d025610ac294949a8fcf1934110821f14751f96a03828a8fc742047d4858121191f8634985990c161edc40284010c0a0c047e795d1292d0016002905a8fbb00144ed47d5800a47223e9c00527a91e1e00288468a3f001428f4767800a47fa3b2c0052051034e00280d28d17001434540b7800a02da3adc0052a451d4e00288b4884f0014213474f800a535239dc00517a10b1600282c48e6f001469a442d800a10b2397c00521991c76002920682db00140b6471b800a2a4238bc0051c891c560029470861f00141874565800a15920eac00503a91c4e00290428ddf00149a9468f800a1a3a1c9c00507251b5600293e68d7b001486f46a3800a507234dc005284d19d600293d88ce7001488e466f800a5782333c0051f25198e002866e8ca30014339464f800a3a2231cc0051ab918a600291fc8c4b00148eb4623800a2c0a30dc005215517ee00291788be3001439745c7800a42822b3c0050acd16ce0028d808207001408145b1800a221210ac0050429083e002820e83cb00140f245ad800a188a1fcc00507f1158600286668a7b00144184535800a1fa228ac0050fc1144600287d289f700143b244f7800a1d3a27ac0050e6d138e002871c89a7001489744a1800a1c5222cc0050da9112e002862487f700142d843ed800a16b21ebc0050a690f4e002851487a30014271438d800a134a10cc0050431073e23687b8825f00140e8924f03b20792034c3d105de02b41e9900d05160a8c1c681cf00d2335c2eb8123021a04bc184406985de0f441e9900d015a0a8c66b85d705160e340e78d07092a09dc00e806901024ea44ef865725a655a433a80d505fe0b5c35a89eb291651346089432871b335c2eb80ad0546272c5ea838d076e043438d810f0d01043600282770e3a04349ef43d594fe150c5b943d387a202b49c1900d054d0f46002825307a24f643a689a90e6e0af466b43d1800a56a437486e707a218a443b43d1ab52180c9c182ef07a200149b28c8d139e07fc10591f924f90f4600286512b521b9c3749383015a4d9415382bd0762134c2628814878f418c276906685df024c056943b01260bbc05683c685df0f449c19365015a035c41983b705de0c221e8c25307a208c4a5b861a87a3024c05691e1259652321e3d2cb031d0eae00294b10ddd0dee53e863514f50d8e999949c867b4d949f7419f82be0d8c8a2819f047635ec17d94fe833f067c1b180932a9d0cbe3268ae312250b9616c92f68513140414442e38e0e1c3c2f442b18ca62232157c005116a475a155c0050462331214cc005031e02348eb42938682050a132c5050a0e2a5a127c119038204ea10bc3792805006600286010e9a1d2c321866700324472109d5eb07890816102843b0866399a102d091088239a20f6cf1b040a3d340f68f57092a11fc2488ead1e9e16047a94205840a385413d82051c2a084c1028e15042e3c6c01f8f2503da3d5c2fb82831e7e0ffc0f68f570bee22ec40e8de8842f081470a843f04270a1c7aa420d8fde4862102d5c71e3507b678d8205086207b4a7d8f4c83db07b495d8e14840b07b470a95251e9a3c6ca7d8f4d040a10fc7aa41ed892608147aa8f4d088607b2103d3311a1a14f45be420589260a1c13e8f4d1c2a3c942208f1b0bfe385402a83fb050a05f479f41ed9e3609cc460886f1ab1073e0aa87271a56576452682750e1a1c147ef418b897a0cf20c4c0850311055e1e790ca82374a3c07f40c38c2a1d9a037c085011a06a2024c45900dd001600284910092081c0618005039e09843ee87d5040a08341458045265e55543d7818b0236055c0f681450895055e0618005040e01240e782610516101c2e8932f07a217ea08dc18b018600141038049039e09841458407265e) (ReplayFast.packedGroup 6 0x120c38e831f107624dcad8819b07fa16ac4698aff172a13142668bad0682232c5ee48d3848210dc182868f060e21ec24084830e3a0c7c41d89372b62066c1fe86fb0f8a16ac0fc89fd15c62b9457084c5099a0e8c1a088cba58a37da41dc4370df61f142d581f90b522bec5e08aad13fa2fd238ec437060e05542d585a70b524c34911847517e11a3e2d2868f0b562d6a367c5ab0b4a0d045e182cf05a21342347c4370d1e11b498c468f895a120432a85a70b4a1484ae085232ba61f5c104856f1806152455e46558b4e16a42d28bf308da2ff22c5c3a528c9090617f843683371b940cd824108fe124c21b84312c0a162c2f1cca7197e251c643458b8922140c4be41f39a46178c00c81f28483066c21886e5086e2a146c2868f1b16180c36b827d1a0209046bc958511a6233c47788c5083235cc310865519aa1d343a58a571b22162c2b0918e84831b5c6c284370e3a0904a238d9084831b5c21b86030862169436786550f461d3400b824113751b3e13e8d010c4235cc20c86cf11951e8e36b84370c0610c432a874d0e96198c1f0471d9abe120c6c88a8d11e61b3e4378a808b1710dc2d385a50efa1ea42c581c71abd1a3e5428d850dca1a3c66a80370d9e36442418d7915e6070c0e38c9d0602357a367c43719aa46fc43688f1151a0c0c6af468f8dca1a3c47688f3118621bc4f98a811b211a3e0cd8445185a10e46b984b10c5e10c421b87a310761a3c367871c8f472a146c2819b08621b9421b8d91151a357c5068c0513961e6c3d185ac941b1b945818d909397353c21b85ab0b4a12b46d38c0526c60cec68091db253e2e4417e83151a6520ee0cd8445185a10e46b984b100c618bc21886e5086e181c2418d792b0a235c41d89cb163e1c745be920b26ce4c7c36d8a0c96fb10dc03184b1090635e4ac288d71076272c58f8607101a54c44889405096612f416b827b22611c7638e939d0eb12c7e303879f0d1a1e5c3a74a85950a125c6c84a85950a1b92581ccd514af251c6bc4a0dab4e34ca0cdc19b098a27be25b85ab0b4a2d6a0cdc5ab0b5216940cd8be109722f5a0cdca0d0336327437289ef14ae36140e18ae294af16ac2d38a57097216345ec4a5793de169421b819b141a32743728af70382357c3d58bef0b562f6c2408d79092e12ecac28d9117d6235c33f8cd510de4ee24f7d58b033610dc2d585a70b4a295c5818be517b627bc9fb81a7095a108c50a84a4960728342d585a71605295e50685ab0b4e295c581c23703d2069c5be4a57833635cc50693f30dca10dc2d585a70b4a2f945ed89ef27ee069c50886070c06295a508d17d1421066e50684370b56169c2d485a50c16066c581857508fe2dfc58f8be517b62f844f793f7034e28444da81e908464c8258fc57527e607bc21b8447163e12dc5f94b1f8c162c7a5bfc19b27e616ac2d385a9046e07a40d38b7f088e12fc97d930b17e12dfe2d585a716fb12e45ec4b1f8a4602041e1931e960728342488b02963b1cecae093829607066c0da86e5196600d423f8dbb15e7561489f8c8a83371b94249847f0922066c57181c312fb37844be8dba95c716ac2d28ae3098a12dc57e419b95e6124423f84930b5632cc65f8ca72b0a233c462819b1942111c5718589190e17e44304af3886e2bcc56f8c1895e7124421b8adf0a0630f2571c5ab0b4a2bcc25c8af6941b28342d585a516a22aa625c8b4a941b1b945068aa9086e2a442278c2d14622aee6ac8cd4955310dc5488865118656146bc84ad0b5616942628b5a9523111cb024a0d886e28346b9960508fe114c22a8d9d1b5630c4ac288d710de356466d4a8d8b4e16940e3878f0b1528365468a91139e232c4378aa9141a36424e7c4190336273a554ca8d15012a465468a9114af295c6c84a91951a362c5068cf894af362c67c88cb10de17b452b4a8d886e581423f845308aa287c46588c710de2344ac28dc1186a356466f4a1f99f2066c62146e5886e287c62786e518c2124cb028c7f08fe10c4223845318d6319c63d8a8d2b0d1b9627f8c7509da31bc54888d710de1b92548ca1f189e10dc37586e318d6561c24b8c7e8dcb0eb462944db8dca048426d4a1f943e140c63a4a1f8a0e124463049358cd20f4a21bca91143e24d421b84910a0231d2548c495143d066e2d585a90335287e21b8a91143e14046c2491780be017448b49df815e02b44ef4a91926a126450f8c60951b565c4674a81a37e33524bec94719cd24d64be84370b562a0454685051b0a11fc67389351b752a364be84370a0a1244542ca85090235e2542c5ab126a33523a0c5a70b521694600859317f910662d585a908311ab63a086ac9503140421b497d92fa287c6c8897d086e14042488de094af457466a4a31888e11346c54a1f8a0a10da506c8c711a227ce24195851af1277e69089dbab2635e24e7cd01050230b24e5c253002e348466a80f71fad25f64be8493093610dc2828c612b0a235c4378cd50bfa45724bec493090610dc6bc850b092e36ea4bbc80b048d10d621a8cf8886f33cc21b8df512fa312c2498d970906372424d8c83088225da4bec4371bea4aec6cb849709fe379a4bbc5ff2b2910de21b8cf2926300e42d1c5f707fd10de4988d9729f6168c49884411b2d015e2d585a900ae10dc209493192ee125464145a3989624c464185ab0b46)) (q (ReplayFast.packedGroup 6 0x336000811f00cf12546b940038002047c21b80030dd6066c02391d100ce03a406684f703ea058428e8d6303be5372066c11f008e10dc07486eb23a2033400b812900520c1414091830eca018c9364281819a005c02380e9288253742de812f0f9e51e20fac11f086e1bac8e880010b5602bc05682ff09ee147469b8d2512763672074c23d046e5372033c11f086e4c64023806705fe03a40ff81d929ba060c11d83072b62047c2d281a7090a126c90b8ae71aca35b46148cd1088207d20d3c499023d019e08f84370dd6474406680170252011c00080a90052019c27f84991b4903a608f84370dd6474406680e9041202ac06c40e9823e10dc37591d100020864269851d288213fc6d240cd8252011c04994dd253607440ec80cd01d205a410c419b823e12640d34143889e018c51640578c0618849dd4003823e13b427f84991b990006000819b0812015c4388003143d015e000837f02860a0402b437f80ae10d4140c4330007015c08f8499090a000a0a1c41904f6344a02bc0010336362c21c8cf9118e23440f44001833600040f488cf118a050a000c11f090a126400084330007015c46388d10b56169c00185c108c5015e27f8dba8003047c24285ab0b4e16a402b84190866104c2088009000216fc1ff88b91186119461a82811a110a4e40b879707a509064c786032ada24d42f441f5ab0e233413941e9823e126c2428d912b0e35e20cdc495023d050e20c8d01028633e44e78d8a828710ec21c8c2d0502362a08fc1430902047c0fa4143823e066c0a181a78a0e07a20a1c1430b1a050c08f819b0dca10dc0d38ca72b0a13b44618cad0972125c45c86eb09ce32fc99a8b7b003a32e46b08ca0828716942d38b690286125c240811f0dca069c2f14143828616ac2d284bb16b507e6303879f0d1a16b42f44143828616ac2d284bd16b5050e0a1819b07fa10dc2d485a503f227bc268846d094a181c3268b610cde09042b582930dd61ea490586950e4a20342b04293823e066c1fe8c988483047c37281c1038e32ca0fcc14303360ff43e485ab0b4a2d6c5b78b43148a48ac23693db094a19eca9b4143823e10dc0a184bb03f2125c0f7824108e6348a120c5a70b4a2da20fcc1b5033607e42408507023e1b940cd803915e6329a0fcc143097a005c25b811f03360ff421b85a70b4a4fcc25284af095a11b432a846f17ca149c04090f91806180c2a8887105562af20a1c11f028612040fac19b034e07a627f8cb2834f141c0cd41438b4e16942d58bf7034e2fcc08f819b07fa10dc37d87c503ea165c5fd8595094a07bca2a81e90cf60e7c5588235082e2f0c1498b90823f10dc183811f03360ff412084a5086e106c2b386eb23a2050c25e801703f20bfcad8868f0c99090621b819b07fa047c215841b0ace1bac8e88143097a005c0fc871d0b4a181c24b8307241626d4914872506fe15a4406824086ff10dc2b3871d060a106c08f84972452050c25e80170dd6181c4da830703360ff421591d103f2169450a857108461f3425a82030e8107e63758595034e12943038307221a28420a1c71d086e159c37591d1083610ac08f813503360ff437d87c50b5607d42d289f917f6162c0fc9229094a15c417f8bab0cf6181c183920b0eee0c1449b8b9106fe2bf4886899b028a2ef45e18ab10d9e0e8c0a1437f83ea1efc1bf41f98b4a10ac2d5841b026a10dc37d87c503f207d43df859515fa1a3ca32839f0b1d162e2d285ab086e1bac37d87c503f207d43df81a7288a2bf42c58baa8e3b10dc2b386eb23a2106c08f819b07fa1dbc26185930412129430383070f3e1a340aa90f90bd21cbcab84567826a047c215841b0ace1c742b5856d0fae0824292474187d6090657382408e3b106c08f92490dca066c01c868f15e6066c08f84ed1b691a3e20d85930aea10ac09a84370df61f140fc81f50f7e169434781cd10ae250c3c98b728d1f10ac20d85950b4a164c59a4567a49210dc37d87c503f207d43df85a90b4a2ebc34787410b2a159a347d2490b4a16a45d784370df61f140fc81f50f7e33dc5e48c010acf162c580441b8856169c2d2856717ca106c2a38abc8acf169c2d2842b0b5612dc5fb441b885616942d385a917fa10dc98c9231180616ac5fb95d3083615145f244db91c2136a215c4370b56169c2d4842b047a12e42b3931917e20584ae991a90e5a1314a0289ac8acf13142b3458f85fe56c22b3c437085612e411e85670dd647440b0845f0b1e476c4d694050b1a4c322b3c11f085612e409a858d2492469c67b856b10761f5c8d4445f8e4a159a215c5ab0b4e131425c842b0b1a117a215c437060e12e426285ab0b4e10ac22fcaaf0a8e2f62215c11f097210dc2d592290b220c1443d96030483066c3728d6519a2246cac2411f8d1e12e434784830902090409a8437060a0c1c38e831f0b2256c441d845f085656bc08f93fe88574f8c6c3929f23b61314215445f826a120c3478437060e1c7418f8591048256c441d848108be4c349f1483b886e1bec3e285ab03f207d43df85a915f62fd42c58ba88e3b16ac2d38b5888bf090421b83072b62120c347831f09021c74182887b026a1bec3e285ab03f207d43df845f10762bb45e38b9f28c9117e21b86fb0f8a16ac0fc81f50f7e298c55a845f28c920ee1208437060a1a3c183887b0902) (ReplayFast.packedGroup 6 0x219446185fd006a02f40e181bd1dc235547f1907f0c2a196c5009213183e456c91986dd221e1ae4235883c8cab124422a932f0b4614dc2878fa68b5f17e468c45a38922422c28185378a6e168c2488f408b47168c7a483591e31168e1438e13088253ec78c45379e8e14dc2d18eab1e323d1c2498f4b0b0211fc7a145a39e8e125429bc4ff1e8100ce2ff8033088220942d142a1807200cc01f8dfa835b0cbc0d68c8d0bd20a84937434796ba29cc1a38b3e89f708ac1128a6e88b31e643d0838c872345548d64253847605841ba91292526444a05ac2530da619b405a81138c121a5205ad2d3016a044c36982d70cda0a9440383912b85094e15c8459051613ec32995a10da619b4304869504a60ae422c828b09f656945db844d0906125c249811d140e241c8c8875c88b3182424186d30cda1a5415c8497057a4824129828701a614dc32f8459010a02340378c91005111662d786d30cda182434a9209057a125c2418253050e034c29b8655100a116232ac25302264f5c3dc8063163e2b422d7c6d30c1219b434a8253050e034c2a945378cda182434a84930a6e154e04b95a08a6f198400d866d231618240898253280e12848ef93d70f72298458f831089f70af4089866d04a61b4c143918f03361cac24187b927ad11663b882bd071a0ae424b866d04a6182431c84fb098a14dc1458459005e0ee43d945378cda094c4fb855289f70af430484830da61dc4129866d0c720e344fb84970722124c904811309f6403429b87b3232e2c2425091dd14c24f5a29bc3bb0ee2044c12987a9073254b403793e325890e463b886d3022619b412983870722195416b82b9057a197c1c685af092e1ecc30395b5215e120c31c86d519221ee47c8900d255e14dc9eb4655870e1dc432a8691892e1eca32ac38707d608041c887710da619b412987a70c0e1bb424187c1150607e422c94e92266256443d8253116a2b0a274c65b07e2096c3f486fd10c90d8e2fb886d10d220e448c89f50b122b5213fcded09a107c623f84b482af13347e540f586da03d434894ca81eb03d413f869081eb0a0c24a86d30caa126425d84c70dae055c36480f51326121416980170d9d03d640484f50da60b4c0568569059a528c07a8363243e347c0f89031003a1c9406c84e90bb5055e32a84950996131c36b871d02ae09e43484157a9960ddcac781568e3b1b5c14187568dcb0dbc367cebb07c1019603295d48d231b5c3ab827b0da61b5c24282d3002e1c2c03492a91d761c8c1f0468f8cba2ba232ac4c7097655d41b694cb28164aa49ce94ca8bc7178c220843f1d41178e86b84451cfd170684a8fc08b7f4cbc3ab45ad9ea23c0c21d8e088b57017425a40d9a80e069c962805d01b116a60c182ae8b4f29240668a448b4b1e243c7909a8b2f00c4a84458f895e03d22c5ce7b08663a122b8c23d137d15ae0518d19191617049d94569815a4b2a2b3d4e91735158638490010f71154e04b8ac28a6f477458444f7a7d6062a12ac3c304a9136e15d82a2897b549c97342558b3e095417f81ee84ab121406b80d10b2e4a0c385859d04aa2714a7491ed15850fe625e87a90f4e126c0f7910d07f21ea40aa86070f2e1e7c3d386eb23a21cbcab887dc87f312f43d487a709360fe4385910d0b3a14944e443f98f521e5c3cf84bd07f2132426d82d7046a0d941f544db8f2e1e7c25e838d0c0e1c1c24f44bd8e161ea40aa86070d1a43e42ce8ac30f521e9c4e243f387e60e3224fc2ad0392262a244c2bd2979055e4388536800300040ab447380021fb2235c00120550df6000837c88cb00048b244638002213a21bc001227510d60008d308857000498a441b80024a220fec00103f910660008822882f000442d441380021f2a208c00112150f8e000890486ff000448142b1a5020ac468a42818e0e1c3c4da41f5933a26da0f4c8011f79069e02f92c483371a3434886210e6d04a61b68d94823f4c9497340cd8a9e2882033caf917de162457b402f8c0613d42f4400396ae292c03b8a7e8003000c000811f00ce04a40178c2d019a0a1c66a8d8b03d20f8a017c129019a047c21b802f0336362c3108cd503ea043c24d869b002e3644690950710ca069c46187a313b507d621b86d700ad066e094819a834f10dc09480cd09e235fc3758177005e069c2d585a70b521694432886d118620bc47186c500fa154c68080090a061cd46d38d851af24e04235865b1b2107a643288c303d1069e094844f185a28c40cdc1e911ae21bc55d4129823e04a421b40cd8002047c21b8003019a327465081298c1603a62238c88819b000c08f80cd03ea076407494c30306066c4ef8cd5185a235c018886f023e126ca838d9081d3047c0ec80cd086e0dfc08f81ff019a011c21b8093030608f40c28017034e104401481290502581424480e88823033421b8a91019a01b421b828129961bac8e88421084a13420fac003019a047c0fa8093002e104420981d103ca04f2209c00303ea024c00b811f008e10444b7880285030a0421b4411823e10dc05480af0156134c17f928b0822127c4ef8d7f09b634ca208c5ab0b4e16a42d2856d17e212e45fe41f5823e07d406894c283eb033421b81f506ff2a4421b811f008e5374140cd7f05fe34cc26d81e883eb033408f812f83be0554097419b952210da074c56d2b21))) (q (q (ReplayFast.packedGroup 6 0x208c5bb82db168a0da4593834113222dbc2a384c516a50da62a48b7510462ddc32682db168a48ec456891f1156227445988572892088216dc2e510462ddc326836910f60e7c1d88b37032e214459388431146215c16d48518c9a0b941b4887b07622cdc0cb882316ee1d8c1cf821d0a922dd44bb82cf0df60c1c09c82db2566291ca32853710a20c543de82c9230e24a458c436986d2216a421c843126d208e42d82e50e16208a42dc54916e90b962a18b6e844319345bb8589168a1fcc5518221166e0f143b1802726021e4c09a82e490870b641749301166d20ee1f382d6901f27dc3ac45eb8bd60eaa3eec31f0606424a2b8c907233e15c23c3c14504622692134c14504d103be13c80ee83b31cfc54f40ef86ca011c24281df02aa07840e881d9028a05041b680ef158603443c340ef86da043c0f081d9028a16f440787d105ae11ec077905485ab20c426841038ca6441a077c1df02aa07440ec804712d6493c10c810301de132c16a42a3aa1a0a8a3e9c6ed0fa51b36248845a8d8f138c84282768bdf12b425245e78eba46bc131458f86ee4ed211bc0bd046d0416082858e8b2f05144bf41f38d9a07ca0c4c5f922b105760ae8188867317bc7c0424b84960ce2162c2b90589136e2f388428047004c011412d825a20ea23dc01308f50fe675387dc816302c426d425587f209520a1c03f0b2d042e08581428d6707fc35946718d8e19c238dd3e30e35213e00b8f64884f180c213484982aa439a3bac1550ee9210e2e88b86866b0ba419a475b8eb64f8a41dc51d20da5572419c3b110f5209e92e951e810f021c4834825a4760e9c94b82da90470db44bb46e58872265a2eac1770a6d12be0c7931b0ead11ee01080ad131911e6283853688a301042b48dd7122e04f2151ce791d010a864219204835f022c9128af0826f10c46d3887080bf29fc5ab855116f100ae405864907a60942003c5f100be03b400384b72c09001e02f81af000e3b1c0188e0c800f001c01881af00be03b424885011d85001e02f85f1026e06bc39a92e3000e13bc702400781da00ac00384ad088e1244acf85d10baa47448ec84251ebd001e6fd85fd1c12129c7018f51000d06be25b802d00be00dc71a85f1094e04dc71885ef01da46bc2488e331c5e1e2423f88611c5904de7a280ed85422084714802d1d81017e1419561050e017a05bc0b72445017e13d8451050646b42f882ff0e1a1c141838111002e11840d789930bd2017c10580ed095e03cc1cc82a30cf1017e3868111002e1c14228828308c2264c2f485f1005612d423d867708f20b1c98c8b0d00be130425f88331a29017e00b8f6500be021409b871526063452228c5f10506044400b8461035e00ac03184ad0966113c9ce80990eb2060c0c082af0dca55ec34041af822212dc141802b035e026400b8461090616aa0d7c017050617c40158181027e11845ff84a1090612d42d581af10460bfca748757232a1142411c5f10056005c09f8bff09420a0c23081450302060c95d8085035e120c15784b5273a1ca414388228fdb1fb477b80371f7d208e2f887570eb20c1c98c880b092e4bc44c487ed807e209a1f9c80107e5069e0c081a68be33a9c3ee910526361fb42f88ea70fba16fc88247ed9d4e1f7422a91048f8b005c3e284d08fbb4bb476080351e391f2e1c691ad0d361d523e4c72713e10eae1d584e68bd751642254129a8fa04a22b5c7f90fea2d12274c7f3128a415a11bc1350aea070c6a342338bf24e320eac0370ad504f60aa91e1015a07440ec8caf0052364c15d83d08107115404140d59f86264a041c283265e0c44022912d0bd65554997931b0106125406a8137030e36643ab847f09221edc3268a4913862d545bc858925423ba485990a5216a3ecc9c680c10c6613a206ac0932aad020e0aa808303b2074406a80d107da04f406c408382220114041808509224142041c1a7008a026402e81d5265e4c6c0418219046e0a0c5684083828a020c2bc910d008a44b42e881310a46011498d82831eea2c22041c155010608ca312c0850c4916ae03185aa8f8b2ffc0f847c190f635ec93c47bf831e05544d5804119291cee3a3944a8d1711144b04293836a3462107d13d204d066e349868d002e1e5c3cf87a9096e120c25c87b903361a2c4da85e9041e18e425a82931326080c1f587bf156d1a2e349868d002e1c0c375873b1391066e241955e811f023c4ac86532b41023e8e6820310f6005c24b808f00321a2a047c0171022066c44b4087810e023c0d447bf812621723b3c201042244343b3433186622f9a3d1ca6512f62bba3d0c64320c100360e08cc1001a450a26ec4dd23c91e6620b88de8ecb35443bb87730c8d076e2189329171d073e0e784d083a7074c0ed82188e8311fc22d4737807e383a01ec03d007650522e7c5d70b9d1cbe9f991d2827700d4397813b017e2872397c84910d64c3a098c13128e51c7601d8c548dfb11fc7e446dd8cde1e7c27a81f88dab025c48346cf85ae09f44f64655991a49bc36840cf819e02b405487e48b47503c344898c88d7294c512854f14a9029611680a485c3037407f91f124f506f62488537037a115499785a3092a143c76f41bd88aa09ec98d92bb00e24cbc2d184910caa11fc6a98537006a0b844368839037a322c287907e837b14dc17088691232) (ReplayFast.packedGroup 6 0x133415840498092194c2da8069805e4a02024c02f01ee29e432182870e960a1430184a90092043ca758499002e0b5caa983d700d20b0a024c4a90c86180c25c8049099a01ec942955302ae005c161c1ff0425055e266801700321d2c3a6943d0256198c252407b895212e4266839f0ca600643a6802f050a1bec3178575060e1eac24885bb0b1a17c41618697072201ec0ab842709122b249e58a6689131fcc274808b157e28a49228aae884f2a745508a992246468496e43918e6a0e42161c0190e9a1cd414282c307230f6416485eb187e1fc44f585f928bd0b0e00b828507a60e441e2415795562a942748a9281ef109c254864302aa0f8433a870b02ae03dc142887b050e194c3a6802f0d9e0b5c921820b04060b0c384926f103e16f41e98491071208143bb4157805e28843298156884f00bc53c40a58d3e0374052418b8baa00e2024c74b0e9a0a1433887ca805f1b5c3018049005e18841428dad050e467c4838093002e109c91886a30476062c1f04427850a180c01780490c4236b4143818f233e024c00b86eb251626a48c2818b8cea1b3a017c285207a0124142802f0dae062ca8894d683170124017842705fe062a213c5cf0eda0f4a0c5c02f050e1b5c14289070092024c00b943d084e188c8ef87c1031500be1438285233e241c02480930dae09f443b869b091200ba34dc285117512263ec864305fe005c1838399268e12244f683e0805f0a1414386d710ee190c8cf8093002e00bc34d86cf050a063c45dc3070f81062e8e784d10ac2062a415c03110561b12024c8bb0092194c1438285230a0c1c599852e8093231438388bb028e04fc1428287233e024c00b86d104fa4d1c908896f009200a238cc7190e91231645d8307050a180c45d86530daa051446285750e224c7c374856f098a4bc2462c8bb0ca6231413e8287003210c40b788c7050a22ec32986d50c8a051404984c50c064c7c00b85a109025342463ce6d1fd642cc0dd8fb2918b0a1436a81450c061c44646832e91770a1408e43d78e06127c1eb47498e9224e459d422f845608bc52248b9a9222d1a44dd31f16392186490912289bb1a7426e485d81be216e34e9181246d00f601e8f1c90b34c6418448438d3e13763fa86be80730064731803906c7124423f8e5f1086397201cc3631cbe389442c8dfd1cb217fc01c862f0dae096c110886510da21a446188391232120472e85af1956307c99f821f23a90d8e71288591bfa19ec72c85ff007215d4252825b11360d8c21884dd1c79216672c885189fe126472f4843892a124c6fe8e630b02389226ec60308fe210c23f84dd171d210e42184831cc5137625684dc9087396449888c110de56aa061c0c3125120d624b88c88237037c08d43f3a2ea1d54af483f323d5209632494189047194c1b99112902f505c24f47bb8f761f0c35f45e5967a2d2c47f8b57147a2d3c06f85e48d171cfc34541a983520e6a407cf07125906c630a81b08eef29c43268b3d16ae2e9c41244498c0a11249de47738eda1dac79e4739828a26aa30dc80128fa57922cfc70b0dae1b4c2cf92e322d500be017874d1b11184668289070c3515e65a88b5714e250a45a74569847654f22b2c80d101d15764068250848304242b441f394de28845048a728033006436b86450ca6132400b937b0d1a0b8a00cc6d7003207cc120864323b509063658705048107ce0f9815480331b5c40b87a902aa006226ec62109b9144e39c861124e5119624284b486872c8c1a18b5c88972b2c1d6930f1ec10ffea6e875c87131dcc3bb8834855f4ea4b074111832e1d8c2324099813216ac26840958432112c7ee403f807e124488080950a062a5a04ac03f2636440c289843921d20a0c8d881110af23e2400b8095028a0e2425082af00de42ec3db87c113a90e2625991612b3d0abe04a803f2636440c289811104f610e48748283034e4fa42bc8183201218548d8908f08fe43cc1f8816f002e018c1ff8f171fa60f7c022824909420abc81b8ddf0cca2194435886311321b6c0df838905b9144e7e983ff1e2e00dc01f931b22060a0c8d8827b295e40221ffc495007f436c01f843f0a2500fe7e990db007e064c1ff88bb103a0a0c143827b211e440c6f49008812b3f4c04b80950a270a1c8814095812a436c141862f089e46c49be90e8812b0a0c8478095086215e422b91b121d2440c1ef863b121a2064890827b201245c42ae94ef0a263c8487d43df8bf254621b4cd7d1ae90d9e19790f486af055474a42db8036198469742758c421b2a129c3b71a560ba4a54827522161de41ab422184a608845b1852b16dd094e1108b63098a14b45a9422184a62dbc16d8a7b04424a142ba88130126291c8d3864d043e08f48e3836713462ccc5bb89a7166e0e7c4aa81350ec6009c5ba885907bd088616d8a7b047a08845ba95af2462202c4b2836f238a4ffc258856484430b6c53d8b4506d2469c3268b77247622cc42b88ab113a22b448f82210126291c10f858915461bfc2748b6b0a8a2d4c04b81612a5650249ff436985b6574453d425384a60da441182db0e5229ea1b4c7251045094e5bb85831086208c1b482db14f6094c5a28aa324ad210e29f8b5286d30b6c53d8369067e24f45a28375104715045ba436985b61e1c53d42e5850a54fa16dc2e505b612a442d42db8c9a)) (q (ReplayFast.packedGroup 6 0x164c2659278819b132c2cb832b019a041c04b9278820f132c5b88b430ff20b4c038856b2522130408340cd8b2e0b4c1928a49019a05142cb84cb111a49e2192c597099649e426083250b2e09ec2658461236a2b0a230c597065601c44ce85a908c208b494c910e88c3118453745a996ba153c5394597898e132c2b581450462471490a852d8a7e14b45b04535847614d22c9d39d255115ae26592e70dae132c3ca922c8acf010c2d44557811a08f431242e185c24dccaa04107968629144ad8b5a81b3041c06c4525802e3d7c91c93de820f05140d381072595148e15c8cc68a2308a41168a26866b4194009851105ad07265758589177d004e29182ad03924a5419f80132a922c22009c26d02c6057c065823d0fbe0cd400987532aed0cd606587df04da057c19a816300f2390415485cf0515148e94a833f2a922722288c4cb0a222722290d25716a1144619f9295097653ca271c7f30456022c45988dd108a1a74a9a8a09221e4f1c9e580c10cfe2522257c6070da61ea46e29531042511de0a2872e88eb087c1158aea88e30eb412b8acb006e3be222bc6c1229d10be3c887c32a3e2ec20c8c30b2c0a0c220c2c80f0169053e043818509c6012c0438183030a08ec0498017027e114c24a847f05164d6c16b8029201a56ea043c377010d03562229220810f053c4bf814f0096021c06a80970126005c8c189e50e8211c465440d58126053c043804b095e005c302864108ae467c8c189e508ea11dc28889f70c8e0f8437c8754810f053c32985210096053c2cb8093002e1d5c25b870b060e35ec06a83e1032212840418087065d064604980170322279421788312b760a7c16b40d5829e1d5c02583070126005c8d684af0bae11544f289070732111c24a80d5126656ea290c14f012e467a257c521095e0bfc2c74521895e0dbc271d1072832567a257c4e306de12ba271c2f915be063a1efc5fd07bd053e0a787572c0a182c203818e829f1814acf818f263616fa007c14f02a2003a26ed313065113360cb81fc8993419460f95ef22b512fe13284899d02142470b447b84ca4ada235d1b509ca4b0c8e544618a9e2d1a228d4630d75109e472948087e7140c2808a9683bb0774a3b43d7a77e14847fa85230e5a082427143d38ffa15ac5a3439196521c9c00c93048713077c077887a870b01449884103901e040a090c1210aad0da60b7945e8213042422843378c0a36b218fc7850efe10da18dd36b1c9505d60bb8174859f0f64a2f42c38c3e1874327953085031c24a66423fa3b609da0f5c29b2446063a0eec0811a29062e2d0848126d1055e00b82810dba066a0a4c311061a0ec498e413990020fca081c66d1a06244203dc6d91029015e1b980190c9220340aa80570bbe094202bc05706e608fc32986d710f613443248019020620341f5820302aa203412389412396007403d410386e600649da86d710f608fc26880191af62c1440683eb04064f8c0aa864900f745d43aa825103d601a623784b480af0dcc081807b0621012633b89ec805f196c827401980321314024802f28ed006603480490dae00643018dad0c3e363c09c8057005e16c4584831f28a104e602486d70272132414280490dae09f40a491b508a600640ab807b005e1bec317817303ba062c25b82c3179a2e6438c8c06858705cc16182cf14b225d2167c2c312ea4f443e3874917f10b0e5e18a9b179e2e145ce84dd124a4bd20c5c62f005e012436b807b02ae0e7c167925708d6062c25b925505850b3e01780490dae055c560862f005e012436b807b02ae0064229828504fa05248da81dd02e61bec167846b133225d43e38749096e296a167c285005e0a1c31780490dae01ec0ab801908a609f40a491b503ba00e40b986fb096e0b3c05e8963268e0b0c4ba87c70d2e1d2423d8ab31a2e1752167c5b70aea0a14017862f00921b5c03d81570032114c13e8149236a07740b986fb096e129422e885d058625d43e38749070a2aca161ca950a9e2f120eec9e71512288c3fd84b703ba495406f89630aea487442d418b953a2f4c2a78bcc829305240abc4c500921b5c09cc6230b6101ee164813902ae204c03d415782920b3c36b8139002e012402b8603113504e609c801900921b5c02b828502ae062c1df91cd13ba080498e85272506164c42c418b876a317c4ee85930acd055ea8b8149809200bc5614139809209f40178285236a5384142860300921b5c13e82cf002e015c01785cf27ba0bf443d94d8821f4c7c38886e70a4903de3b78d6880f71b5c02486030e2221dc25f865080931b5c11086430ca600643a5874d005e0a1403d801701ee0f8433180492c0a04e4adf810f094904e6ab1814102924d1c1ed86ce821f0a143a5827d05fe0cdc3018643060e1dd43299605002e0f84385810f10f616841c483d308c21342087c64d002e190c14386530e9600bc14293470d9e0cbc38486ab042253341e98527040a0e242f240498ca600bc9408049050e0064329810f1f360a14445864300f6005c1f0865701ee1bec0ab9569250a21eca75839f0be21fa432687ef043a04e418d858d0a8e2d3a0abc643002e0f843858049050e1d341428603268e1b3c355820b04060f4c2de859b22aa084c1978368821f0a140c540f780f6005c33a82850c861d343a592f30f9501ee3a6802f050a) (q (ReplayFast.packedGroup 6 0x1b4ca558069101a19ca472c2d704f627b204cc0430da6120c30494ab0da6203c04c87c111c709ec470c6d3101e134405a84f68e0753247c741f7aa8a1d1c3a190fe8397072c0fb911a81e31b4c26080f1112d066e36987030f2e07e40cd44c18d6203cc260477981063eba353c7250d4d1ba637487790bd1237e0c7814f08b5105e1e780dd082d1cde36986b520f240447d094231db9074e0e993e28bcb08ec1b8809723050a262848288828708ac2f2403d8e6e050c01e47e59cf6141c70e4429a0ca10a22d3d0650b4d130683284c0827b419409e41a9a0ca06a2192d0650649149683287e48a23419428844afa0ca149200bc017095d155e00b8556845f41941174103802e040a0abd06502ad062e00b818a83d7005c0f541f3a0ca07ca2b2c0170ac9157600b855c80f3005c03c48d7a0ca50aa2b4c0170ad104e600b81388ee7005c3b94253802e094a16ad06505a917ae83285ea812b005c04a42e3802e0b8a41dd0651075007e832801e8133419404c40b7802e02da015c0170055234e00b96068f8b41943e247a3a0ca1e8a468d06528b1094600b82508ecb005c3b245a3a0ca168a32ac0170ca91b3e83286ce833741940cd408fa0ca023a13fd06504fd073e83281ce919f41949a340d9a0ca0362032d06500c906b600b81ac800741940014897a0ca225a0d3d065034d1f9e83287e689d7419427548cd802e2c720fcc01703f122d600b88b48a53419429441e9802e07a2109c01704250a6600b82989197005c927406f802e01ba368c0170da1001600b800491934194aa7484fa0ca213a463d0652589034e00b80d287cb41941f248c5a0ca49da45dc01724451d3e00b874e9143005c6cf489b802e44ca446d06526b521de8328a2e90bb419478f485b802e56e242cc0172539215683293d69063005c64f4173a0ca05ca40fd0652ab1039683280e48e37419438d4809802e4312401c01717fd1fe600b90f8883b005c20e47f3a0ca376a3e5d06510051f0e00b93f08f574194a3d439d802e0e723d3c01729a11e568328a368f2341949d34785a0ca4f7a3bbc017161918e600b86388eeb005c8fa474d802e297a2d9c0170b651d2e8328d8287c3005c1f04749a0ca25ea340d0650d011cbe00b8a168e5b005c4d44727802e285237cc017141d1b9e00b95988dc7005c4fb46dd802e279235dc01713c51a9e00b947882cf005c0b341d7a0ca075a1fdc01707f51a6e00b89728d1341943444697802e25aa16bd06505ad134683284d0848b41941224029802e00a233bd065149519c68328a448cc741945104651a0ca28ea327d0651491191e8328a388bd3005c2f44625a0ca28d230ed065147d180e8328a3c8bff419452145fda0ca29022f2d0651465005e83280168b772e0c4eb44cd879613322b1c56312ed16deb0281bc8b6b527c5a64069a0ca005c4fb939d00d116c65f78bbb09d22f92214c429134e13422cbc4972aa5024e0498e670b2e124c73845978126399c23f8e6b0b6237fc2cb8e6d0b02389a2cbc0930922399a049ce270b62024c02c859710da22fc99a8dfe8b63024c24a8e671cde48322d4d0652025024e71385a90126399a2d4c0190a0a39ca169c2d30441167e37b86e28b2f17cc6ac915d1bfd15f621896051cdd024e24a8493092211fc6ff8e71012639b22bbc7470c75148626384cb01ea49e2169c4cb05a649e223ac22d044a11d45dd91a715250b4e26582d30aee0b442be806780ce14822bec36d0b2d159e5f48be50afa2fba290d23d0a410b4e2bb82d117762efc2c182d305a2294411685670dae12ec5dc86a501ba2efc93288f711f6461c88c82b7221e0984038836d051515de2bb82d1167915de2cf85a90dae16d457b8af50aee24f492b833f0b6116d636b836d0b622d442c292568b630e7c4c045a98da620242c9c70b051d159e1668b108ac7006494f40fd901a03f2260c6d30972225a245c019051511865c983108657161425540838106124c7db408381060cac0f6960509223ee42808fb28657020c19585091f710cae230860b19120caa230c4911f65020e24880831c4e125475f802d08a601642f684471f6240847cf8fb308c20c142808fb888c312547d981ed065708dc75f40938b0239aa02cc093212e016428381ec82ab17dc46088d7123a24c421884c8812701640f684910a0642c202cc0931f6a055402c8493212e39bca7d41558126055424a909682ab0ff4737815481270cac02c832b0106024c84b432b8106425c832815508620362106c283019907360bb81ec82ab53ec7da4093812613fc85840939f6a17fc775915d10ca230c40786d301260c2c3d3860702aa244480d41558916429c67d84ed0aaa4c648564093824e0b647da8155008e078417f90b90bfa524c049848d0d12128c853901b216e1994608825910ca21a443c88c3123223a48d28cfb26c21a1c35286a7041a22820aaceeb00b23ed401b82ff217217f4407825b10ca230c24e909709f242b42b194e9214e155467d80b52035016677581351f6a42dc0e68059203602e423f909729f639bc6db81550902018c50b95d680b304d402c847f212d07368df8869123221b441c8865118617e401b90a70b02028c32d8cab1916307c8ad86872af2087c0cc869d039a2154891413d808e04f20d4c01700821a240d44325802e069c2b341078dae) (ReplayFast.packedGroup 6 0xc22069c8232b41020603380050102154c4078067299e001404086d30c1209f403089110a4e1f7c069811305ad034e407800501024614a3b4067800a203c04a80672ae24afc89c85270fbe034c078828a80cf0184002806701ae181c08740d780ce035c304880f012a18acaba806d000a1b4c07b82d704ee461425e40f780c21b4c00282c9092e2054339851b0bcd035e407806704ea0254145406780c20014369880f0e4a465403387570eaa180413e914b12221a54340828113d9019e0028725012a203c00c87050eb220340a180610da6181c4888019011e18ac24b849300ce084c05ad4450789019e04a808f00c21bcc1978e6f00ce072487a408f80c21b4c04783b7034a182481f408f901e1b4c04782d7077a496c3e687cf046a018496d8005016a123c25180d701a212bc0d08697288502d603086d325b6023c16b880f077a496c3e78235000a125c0d0910d1336510a047c4970c12203c24d826900c20b2c04780610da654c400287c30d2a126c25b843125b602d48ec81311ade07bca2b88e5073e124c03086d3101e19ec110851903e64ce40be87e4816b124c03080050eba126c24984830da64b6c38888cd232a113c05a8808811f018416586d32a6200144078095011e0b0415f84830936134444b84770346109446581ef073e0ef413e86090f8603dc37d817300c21b4c33d8ac5085e244c5838fe91536151c2d840f7901e2b42047d3eb01a5018636980f7000a018440787710d1a1a4c39887f905ae023c82f40f78d1a001434987f90da6018416b808f101e03dc40087a502ae56848d492010335055e0ab868d0d261b4c03082d7000a1fe404784970bcd055e07b87a50d1a001434987f90da6018416b808f101e055c138819ba90e0c2a0abc06111c1050e407828a81ef1b4c03082d70d1a1a4c0028639092e1fe404787b30da6018416b84eb0d621a4c34680050ff2023c4078497092654447be885501ee113c226897081ef001434686930ff24af4a3b408f8f3e1e5c3ed82e280c3203c1df91cd04061b4c04788b5238e201c3498497000a01841ab88112b42225c21184d080c3001434686930ff2203c1df91cd03fe120c26186d3011e22d438391c70f2e07e497e4005800a1b4c96d806081d7051c026406180c203dc270849709261d72030c0050da6055ca9880f709c203ac00c86070e2255a41ae85a125e2018422786d32a620d74030827b0e6a10c4249849b0fda050ca7d84f303623f32030c80f05160b24249806082af03dc27080eb000a1b4c407809502ae006430387111f8615941ae85d7051648d407884d082af2724075800501ee55a42d085e681d71b4c16b80eb000a1b4c24184d1059648fa0a1cfbf21a6512c85e40eb8da603ac0a1888d04f6001432995310e11050e40780eb276a0014369880f0c0e3c8c48889ed29ee3452075c0eb0da6050c91a82bf0582225a0a1c0050da654c436540eb800a1b4c40a880f25b654c4165815703361f7c39982c702c603ac0a1419b8da618243394157800a1b4ca98827b04fa22343844143901e4abc14586c302273904ad040b581ae2972002c0b50f3a1e9400286d3077e0ee416b80f30d6212dc44b82db085902d600284b7000a272405a86930d1a203c24b86d303362284aff88110c42190444b40058d261a34002880f092e14bc38587a11141001636980050441040e3a48142800b0e7c1df83c3101e001445a80f70da619ec32687e707a6040ca8f92250d3a22cc5ac898516b5040e45c8b42800b1ea4349868d101e00140ab852e800b1b4c3ce87a5101e001207bc4970206044c07b81ab09061b4ca9892db101e513c3e687d90eca568418780970b2d06ae24b8103022603dc369953125b619bc373944e81ef03dc369880f0906130c8a881ff041606ac8e68525255e418448395a08227040c407848302261ea434686930986055c36a8ac282af194c4504103892e055c30086d302060b0c37c85fb101e216496d956f289d040e0ab860104fa006424b86d32b12073c02b86430b661be4aff81030cd6235436741cf8c021b4c40785cf0d2a023c4704157892e1b4c0e7866902ae4b6ca98856d092e203c40683eb03fe1c9c3ab456d892e073c33481570da64b6c24b880f26f6120ca2787cd0fb20fac18781ff0ad9055e369876f100e1ecc0ab88548cd3073c1df8113892e1b4c96d81130cd219aca2741138da6044a0e7c6d305ae0254407828b246a073a0a1ca6502861e8a2cbc80f120e18243d342cb8da60b2a04cc211233e537a015c6010da6131413e906905ae0a1c01594a50b9e026439595508057203caf49175005619b44f682030b2d1b2e40780950d960a2a384c49317d916ae38488ce8983203c08e40998da6573c69e40958da6130496d8099101e134424b92bb0906182447194ab07ce0fa42d5867313821d3c0ad95bd031a010c40180950eb91d3e24186d309a2130430494ab0b56231c04c88e307d219cc95d84971efa49849bd44c18da6134447680990f3a1e94346869309821ac4031874e91db23b436991c705ad23b604c86d3101e1e943ce80050f522b42069c6d309a1026604c868d101e1a4c14380d311c61f04973411fa7c6231a05ac6d3101e080c07991cd05ad0266369880f0132134405a82111da612cc08f40b58da6182434a880f016a134447287c125ce))))) (q (q (q (ReplayFast.packedGroup 6 0x4a2c98c94dd0f86165420f92b90d4d029e081829102e5016e25c95a2809f00a41438038805304147d0803920ee18dc0de90790052013c83880a71dba088c13d8fe101c614dc05c803b19de0ab443280b3275a21e402d88e920de404408582bb02ae0aaa071c2fb0932094a05cc6370a6e33bc05980cd05ae126483a871d077a418a059c8691232219446184990c9a500483a809b057d029e0278039020a06f483c90710cb600a47d0863720ee09ec8ae85af19762e5c7f08865043e185489088c3183e326c88780b924a62252027c029020a00e40de90791f4218dc83b84851dba00dc02790110cba029c059827b22ba3f8439b886510d2185416b8879223e02e48db906320de0de41f4883b0962113c256833b0e2502e61f7803704f645747f0886500b6092c43c9121049a09ac36d91b7022a0c4c65240a7837a41e432e84851dba02847d082ad01c60a5a027c105090a3b740148d0b20c6120483a81c7046500a60828039037a41e47d0863720ee029c2428edd006e00a40218537237e21b441c804f2022260c6cd8fe1055a18549d680090902453483a404f9f42121476e81bd20f200a40218537237e21b441c804e8053121476e903b037a41e47d0863720ee0424432886d10d2246411188392242121476e81210a6e00a4808804f806a09a2014c4851dba00dc4c18d9b01723f8415693ad112a013c8378029089e12b46e582cd0851048644384851dba04841568d9b202219746bb9063060e41ec49f8268824300dc8cc90111306400405c8fe106f24eb4090804f0e5e41ca084c1bd050241e2053c105207600e47d0863720e20a3c76e81092022096405381051dba06f483c8fa10c6e219443488c30532246424c864d20ea0afe9ba95788533041401c80cd10f223a46e982ad20c60ef416b41098212126429b850320e90a3e08281bd20f241c432d83f120763e8431b90770492352c01b80a3050221944368869118620e448c8c1f2c220324655915b0d0e037c3b0821f01fe1ae435b8c9b107a0dfc30986e110c50a068df8fa084d3120483a42238c2a088a129d06320f241d43c78fa120e244dc48e886f159508ce08281bd20f21e3c7d080370c6e41dc8ae943510da21ac4348839114e24640648a8f013a1ae491083ae844709ec7f041bd9f4241dc24d818520223b746ef886510f200143698497090641c447482ad2a95041623f803908aa16dc24881051f5a14047d341058072115424884950b6e041477185011dbd041601c8455092206f498d85b7020a46fc432886711862074129908703ee41fc119863b0b5e2e5c1118c1e84a716042809082837b00e495d81bd08aa124484496050a0200fa01cc03906c6396201ac1c3006a4d0201cc2531cc6125c01c8e650a16397a01cc0391c49094e1fe88510502397c71282530a1609a201cc03906b23982140c2810a0a3992140c3fd0df61264712825304d3122c73242539bfa3964a7d91bf10ca230c13e843111ce369caba8cc31cb9091e0da84d88483307c73b4223843e326a104c6a90cf107e610f8a1883e7184431086270eb107a632187230eb1003e21a84191712003c43a41db80aa073e32e80a1005a01f41fa8829105a21e4431911f05be514a00ac5851455001e3858f97000e0054094870b0b3204e41808f7c8363004400d93e3047a1b72003c01508621c2c40081b10dae10c42688801000a1c2c147877d06de53e4394917502721c843778499000e1cb432b950b0fd23f1200ac4310e1620040e78605220e556c00a836d2bf24e3c12841cf8e163e5a0e4c70b03d106c61b681ad848e48b20d5c49110e1068e268847f0f7104a638581a3101e04a20d1c70b1002186c3b9869083432314292419b833636dc0318e6e833710c42168db681a73b4c069416b9c223cca015c0190055041e04b810682d31ad41e9416586c2094a0aec1450f7d0256369809482af40bc120414380ce280a098c849000904b641a8c0c822708ac23a40fd86ea03f2087c80f0fb9041633d85f480730a1401c40b38166041201fc03f1d4903de834800481e3076c43840d7873e06b2069c15d053102d6ae690ce812b1cac002408f8c8246b2040d4db0009019e262800480c30a0c2b5404d91b64f1a00bc223043e19c2002c80f0da6001400b821100ce0184a98860912221a5404084930099020600c8dad264e1b3a026c0610da6182434a866b2a5e52ac4888067000a005c0b0880f2a6202540b5816904220804104808f0cf60a2c13b82c9092e126c44b874d101204b428f92f1009a20543ab830705fe40fc444832f0af2262422195d680cf126c3698005002e058403380d305ad019e002801700ce1a5c20186d304220594030860912221a54957804d101e54bca5584310402082404782c90d9e116c24b851d0a3e15bc40a92f10eae0c1c81f836680cf018400b860904220824369891122561a5200bc49b00c2019c00280810842005c16584c11176203c241844f2b75005e033800500c21b4c96d808f002e02d48ec94dd0806182448880d3222e1bcc24b832f0862023c030960b21e902d6249849700c21b4c002919526f61d7200bc005002e4654ad08066802f020403086d300ce4b6c0478005101e146c304867301a62054329875701ae02d400b40d780c21b4c03380050102146c3048911295614a440791e92b06) (ReplayFast.packedGroup 6 0x58445d80d282c3202c0f4823d010e1cd40b78b5700420584308819b07b203dc14394eb1d3241f47dd8dcf006e517a0b0c45f02c20aca0cdc80b03d2469c5ab819d104a17a406b8287047a021c40591a7235a4a7c0408fc303364cf41e282ab053a0562008c0110036021436e41db86a646d20e7c2ad02b102860ed9258801f1fec89388fb124e446447b889d230e24040cc857b045a0f3c34f80dd082e49648d195e7004a4c5c9e680530c2a028406085ed001e073a159d34f12ed001e00385a88557001c47241a1800e0682153c00711bd068e00381a28533001c292414f800e053a043c007010d0a3e00382d48503001c1d5427f800e17aa135c0071075007e003801e8443001c11041af800e06ba134c0070f89033e00380ce84a7001c13f424d800e13aa125c00706f508ce00388c88447001c6324217800e0f92106c00710ed070e003885c837b001c6c741b5800e188a073c00701cd06260038c3882e7001c9724165800e52c20acc00705ad055e00384d082ab015478741538f1224fc2e48a9e824303741128462822b1a6c084c6790bd1041e01d874724e5040e28a88d10e2503d67bd83c481c722a40fe855f17be05645c640a38146038c87040cd88f2013a030c6770c8e0e8c328401789ea56da003c6b5000e131c169400789760b341688017086203340388283099608340308107020619340038b3f161e04245a14007886203d4a599119116248ec085800712ca2a2a085c43124f103d633885330bfa25942a5864e819b12ec1668017019a189430e80f5299609848f786e5110503d606680f506ee151432740f5819a151c33140d58aa2193a066c0d509760b3400b80f51626037c085833f019a0452085c0170216111401c410b886212eca659575059a03d406a86d702160484534853b06822c54585929f24d1048608584310976532caba82cd01ea259458a8533022b132c58b410b859a03d400b8747163503d606a822b09760b3400b80e502160454a598841107a446444891871162048419f94cb04c2224c15987bd0f8e0a3404580f50e8e2d7207ac39f09760b4400380f516be3de491d864d0e7257c40b28a7305b2054c591412192f227a45af800716b9045622280168217005c22286a501aa224c13094cb099610c48e040d589760b341688017167e2c3c32884cb168608b422280d529650426328822d01aa111488740d5907a236421c924c819b1ffc06a40a3888a10e47424017898e12ec05186b505a6005c0aa86d7019a532caba8ec5092a5132066c6b505a6005c0aa86d70ad63b1408384951f75028e35a82d3002e055436b80bd0146532c06684cb0ad619340838fbb0922055c6b840a3aaea09ec35a82d3002e1b5c5c540178dae1b4c08a85211e26055435a8121002e532c08584c705a61b4c21d8e5721c9005e26386d7022a1b4c0aa80170a42132c0848f130146124487e94111f0a055eb028ad6802f0554265852102420334326801700e2042436981150dae40d43328f13014600dc22e82491c36129486b943722ba15d426394fb10ca15ac43c88c3020e411c67d936121ca1034207910f09aa109c41e4121822a055436b86d30d6a04840ab90d7098e0b4c2b58107086643920abc12102121b5c36981150a423c4c0518155098e15ac04282cd097612443f990fd064a055a090c6d7022a1b4c750815529961ad425d84c705a655d45f1411582121ad432d8c1082131b5c35a811500b206240b9812102123c2465d8edb059a459c32b902d054a0a9c3be878b0f1e026c87890eb158e06d417f95b109961682084d46f0dae045402c81890d6a30448b3865d0f1e0424243903282431b5c08a8059031217e412c8869123204820b9c6d7022a01640c485f90d6a06f47b882590076304443688692906195c41c8919205a048436b80591e1205cc66041898dae045402c86d321de1b4c36b8189090a3c4a0c4c6d30dae51bc81a80a1158e071c0e141158dae1b4c08a90ef08fe1b4c36b811521de435c0c48f850a1a070e24090fc83131b5c08a86d321ae386c87782d128de40d40aa84851e260eb4a1b886510da21e441c89f5043e06248dd8481097643f4265858505c22d6a0c4c1b5026a055436986d7211a0e7c1bc8197078a0bec183877d0996417488191470a161cf42a0888f1685045636b86b5022a11fc24281090312197448e8cbb10de0eb477c4109a8de17e40aa86d70d6a408ca7d83ad10d22464342877d09961204819960b019a04220ded46f0bf21b5c35a848108fe12141fc825b10d224648ac90331e6e143481141158dae17e435a81151ee200ec6778c11290621942e48657205a221c36b82cd28b60a9410b9052822b1b5c0de90eb03c617e435a84cb0932124478490c7237e32ec43481150cae2464342877d0b421b5c36982d1059a1b6436494a3078a442401083072976183431c41bd8da615d40de8521094906f636b81bd1ee21b5c35a84c7092a5814784895f21e106f636b85f90d6a00ec6778c11290621b432b902d10721b5ca5f8f09038603240b9c09b2945055ea088f8482ab131c26591c082431b5c35a915922b61a0c547865702421234a5f902c82431b5ca5f9032822b21a448c886f22b20554816410b8dae1b4c35a8ea12846391a084c3ad10d224648ac84411c8d038e21d8e9a817341dca7d8fa88167)) (q (ReplayFast.packedGroup 6 0x10c414280190132441c18640998862055c23f8605050a0a1c0c48449066e088c30f8098831310c40ab8493092211fc302827d050a006432195e922ea07fc25a8211031207a20ffc43102ae0a142498491003257a4321847f0c0a079c0f4c1e9220e006413141e9ab3e388c104948683cf194c13e828705ca178403593088217053c08541e594da0e9453f41dfa04a53ec7cc40b99d3202e4a7d8f3b20dd06aea7d82d4824b12cca66405b80b6077c8d3801f16ce0dac9ff85391681016e0858e6f050a4ffc102843100b5042ea5a8431028a012c085823d0926567c88385cd0356024c02c8083087a12e4248847f092a0794aba821505160494a9c41e5a14642747738581213d06ae218959f0ba21734883810b047a007cb02814503be0dac9ff85710516008456e8ba50d8e26c47158b670c9a1bfc0d581f70afe2db20f0c6351671077e21883710f8106960d2831083a32dc4116864e836b08cc4ce41b1800a04e20d4c3cd0e3e0f8a0d1c2530346162a0d2d5330611045e8cc902281f303e420c8171022e15620cdc07b0c5105b610f821d0cc5059ea47881682c30b3c01c415d860e1d5a0a0c5ab02ad04f670c84431ee104e62f78156825b024c22280588247007c0ab410da34e055c35880f308ca40bc4424049809211f2080c4b92ae903beadd88ba81a305641d882c481531b045f6408f88da055a032c065008e1a244fd80af011e0c04183812301521d2c068823b09a653ac29740d181ee274c41291752bd219e4371408f808e01944fd80a929d61d2c0918d7b0476134c2974065808e023c11a80ef077a2c1492d8145071207440a087cf0592034410880a910060fec0b3812f00ca122c5d281310bbe174437b889b158503460e88145008e086406886971585023e1d8808f020203bc0d2823503cd040604781a50ba61f341cd80ad02ba0b2466b85df1b361f3c43d8847046a04040f0813d2472079497e4101811e0b240d285d30f9a0e6c66b8847025a4e0c188408f86ca023cae48d4301560e6c3e683eb0476048a047c365020220346bd831100320b243c283510e1a023c145812b17cd023e0d48c77011e1ba2080c3650622006443d80bd025a04e43e6877b07d608ec0b08351021a0a2c0388dbd01da088497885a70202507a086c36505920c4409c87cd07d607fc086416186ca0c4409c87cd07d607fc164801928020a2c086c12d06220d448ed810c82730d941648785003206a40b0813905161f3c19889d882c31e140d48019025a0e6c0ff828b07d61f3c526823e82731e1466b828b0bae293413b412d803e201c1da8771000a21cc3d8812d04aa0eea096c771076a04b43c2801903520b241b291cd03fe27448e1890919ae116414585d715a504c607781df061504ae8d680192bd1044609483c10c99043e3b181970796007418e831903fa52b200ec7630796104400e88a5062e4c02076c2470071007610f81108037043c121881306e64a141c8887b092e126416485630e6a0f642c6859b09721244240827f01da006c00c86492bd245d44a081931f8a26dc12881b128be19e40b787f30d6614f200dd1ad05162f9c2e3801b003a06ca087c37310264a140f48243072221ec24b84990592158c39a83d900e20a1c8d68fc30eae0ec418383e1092203342f88e990b1a120437786790fe20da40b640298dea1ec2010c0111175007e2cc801f100a544c01087b70f6a49fc387876d0d3604ac19e85bd04060a62010c01f2a2620140ac8021030a1012010c68d05c604c200fc01f00ce04ac0cd859d0f5200ac0108f7d023e25c2010c01f100a16f4101819b00ce0ee40b09285053209ac12680670f523b542f3401f805209e4262802906d60db400f8805060647ac9aa87af0ed61db41dc810f100a16f41008203058e0aa401084e7140900a640291dd100a167409584b905ae00a438581388053545c014899d02560b3440291b505960bf4a764029859a20142ce812b09720b5c0e4812b098a14dc7c681b5051601c423c802885af0c1c09194c30ed10b3626282d70256545c13e82cd05b50b5e09582d704de0efc0ac42d785ae1c2c0da82df100a1e6c2ad8261073e09dc16491df05c63bd4355827b0572239c6d3867885bf20143cd855b0e160b5c16f8277059247744ce42df84de545c0ac42db900a183441842d784da553216ac38320dd0b4646088bd10de24641688ad5211a35647d542d18fc24052167c44120ed0b36138815885971ebc74689148587237492341db8d3e213201dc247007611543a3847a8077115401d8a9700ce183418692030472024413d81db12a60524711899f02b100ee218803b08aa11eca57827b1e61091e038804f09da13fc06680670862025c044824729f63eaa123c071009e0ff4123933929f651047d2424780e2013c2fb94fb008601c40278fa51d7a1cbca6e809b048d0afe29b8743152d085e683821684bf45a412f42bba4b224a4a4242b38c66218a084c78f0f1a00fa067c159015a034406783c5073a0e2c178849f02110a7e3838114833700143d691de82c319846de809481e34c0401382d9149d02ee1bb80ba81a7063c0a386dc817708f404395af10161cd40b78b5703d2004406993ff233e241c30880810932120443880f102c202ec0ce872d053e19d4467941b01da064c16741619176063a069c23d0022) (q (ReplayFast.packedGroup 6 0x1c40108105257602640a2816f2c0a0f7c02483d9238e519c12c960b10d6226424881f7069d008600a8097050e00ec00a818700921f041838f9707d203dc8e38181030605143e5813f010a008416480b70ea6129401184b90b1a0a047c1949a8093010c13d8183027e06040c3815900420a1c4d98753131a44c43ef8167257a526a011c0e70046168200ac049098a0054141808128ed005601d804902b2022400a88cb28ee0a0c13d8287276a3f0c22782ea802b00ec024828300e203b413d8043029609140b183d101b60884a53864d002a1e42024c03b118e0174047801f0092061407b860905563632024c08f04f60a0c143803b008601c4024810528ce03347ba899c8093023c25c803b118e017406c81a71b7a09ec3ad811f0e2a544c2c884a500920562047c03b118e018c6e582870086023c0ab82690fbe234c638408f800a00ec463806300ba03640d38dbd0506010c3ad8715094a023c4d08777245900ee141803a8103203415840418e8e435a01dc041012e0104262947700820a1c7e18091007609ec22780450d020ac2022c2eb0d4e3452020c287008202040228071020a033c07189a7047a469c2df84b901e620cc40982c924be101c0b98103061903ce19a834304421e543f3869d01be326c50c840b16c9038e0af91e6819f01c408280451b9636f446b827b019a12e423f84910b7e2674121887b10260b241f6925f036643440b284da819b36f402291b50f922c22045c0dd03f10206020808b134e526c020808b234e05bc00f82870e6a006c25c80bb2b5e02043f38f970aea163424c8e990442193437d80cd07f21fbca2f83a709d2489c5a785ff248a2d62045c041019e544c045827b019a26748da8b08819f0a1c045839f008212e406680cf0592027c1de8833003e01c4110864d01ca1a7c0b6805f103e1fbc2c480ff107a20fc422889d10a6247c49580b10d7e078459740cf8896206c06140cd80e20332061c221066a26743d5834703120c4caa3869d01be286c1a540c182da08844e38b3914fa2ecc95a80008117372c020828700364a7c15784b926c62504386870504f60564045849f13260f841c881a5017f0a74199408b80820a1c94f84b926c6006c13d815902ce264c254828702ce4a7c00d801f078a3d74163820b04721c341094069847a120435d818c80830a1c02085bf24f10106020928102de0a1c225886b113249e41ec80710e6a022a020c0692502056413d804102ae13dc086868880d349e414380051d320fe412d886b11324a040b780710e6a01a41ec808b869e0332034d281033e0a1c6098005272e3a641fc825b02b209ec046808502ce02fc37d870502ae13dc07980c100d215d404583090e720e4c6a6818a81171cd4110886b113221940b7807104920e7c3ac87eb019a0d3c117808b24ae22b44588b51137a2dcc48f8927104e1e4c3dd867d0ebe0aca060c005036212944c9846f07c102fe1438f9680e7435c08b8ef8804f3b948cc90168003037434f83cf0fde0e9400080ff107a20fc8c3889d0856106448f82b702a202fa000c3a501ba1a7c1e787ef00e6009c44188a31286000415b80bf929e0652013c85703fa05c401340a180ca011cae5874b015e033a04ec2c9013d00b633891c7168604a45b8822104c200b40ac8233164a531c50988af11220ca419682d9029a09e413d82b9298a47dc9ed402d84c219c48e38b43045604a45b88221000a06bc457889102b208cc13c82b9055a2c94a63900f065a41ac7cf919903f64c42012c159001f00948e38025098a027c1108663100e00142188a7912d225b4a3a8a7d0222164c0078a76804b1314218809f01c6198c110802514f229fc4b4896d14fa160c34f95e301424f22012c09f01c613141b9882301820e7c39a82210cc610c453a8a7914fe25a44b6809d005a19341d98a6d0ec6160c3fd869f2bc60094902920f0cfe23dc47e91870352030a016c7fb01ba0f3c2c39267005a009405f911a81832034110809f0cc603742628431079e0fac92d821b0c9a29e453f896912da1fec2c382a1233a00b4012911b03ca02fe47b8197018202fc07c835e81c7046c0718d7a805b1a7c06e95e3004a4f24902867d005a23dc8c39259056a01548db887d00f9046e26285e50a5d028606e869f240a4f3401288f70bda18c48c3889d0142468a07ec4b725c1027e04f815881c7194c1b9819f012e085c15340b18ec603c437d91aa813f02c4534809f003603f458a852b162d027e04f8b17163613142a28b10816302c42a18b168163006c2a48b1a813f150458d409d845a08a4331409988a60a1498d9107031e046c97391072636063c08d801903fe222c04c8b510a2212546fc8157094e11fc2488005061a0b64188839f0c0a57a48ba81c916ae08041468387165e02c41e5895128c207c43268ac703aa228c0f3945d27e6027404f931d0ace46540714201a2ea57a433c855d0b5507fe08d931b220e063c04c8a7082374c6c00f910700320c34188818f0c5e124424a92850972233c156811b14e22cf444581ff1bf1046e1108311073e0c340c78189111637e40ff865116922cfc11280770fde046a0ffc22105b20e7c3fe8227244a114445588b123322274493816b0d7e1eec1c3869d07022cc20c4c22114de062433141f183e2055a0f4c17d0ba90626aa38a728133) (ReplayFast.packedGroup 6 0x32c1808509013214042488f7e81970c0c180810d152e0d9413c8099101e0054882825d10da20bc433881d0196124423f8105088a05dc4159004821b0c0400a91050a120c0c04c880f04ba219c40e830104f21a2c28084911e59032e0658a9702aa3b3a065c5090195008e04c8f7f08fe008a082c865224216047ff8103839e324a079d01127fa41e2073ce0b0d5e4d0472440e1802a00fc7068e9f0b023a4a065c68b1d51016e3458f2e8027004c24a805b01960bdc1b6836b01c255aca3b40e18026026402d80cb101e09e41b28159055a0be400a82f7220a0974432912106d60db4073801f01e607b407085091fdd03ce921854916cd039e74580ca81c3024c64980588197016c0098099002a0a2c06582ff0dda182c07081ef04aa49f45828159049a403413885e9235a1274243867881c3004c04c80150516032c17f910504ae219443c860b00b6063c07082ad059240347e8827104da039c9b3801f28ed039e37680130c1617a432b8015031e0264145826105b204a4073929f293e131407940e7831e0914b0587d306f24d3414a85a102d6490c80c40e1802a032c17f818f00b60564a899477002a063c04040cb8026026402d80cb0e723e5c56740cb80b60c440098099002a0a2c2308025201a09bc23f80ee804b05bc0128158818b037407080c4816f0734049405f809609a202dc0130926004c04c82f5002a0a2c17e82fb073e0b641ef825910d622643ab818f00b6041429b817714fa017c1f382c9001e519c8bf405f844209841198a6f14d613741ee405b802a063c04c8757051608841cf81b507b20f9c1d883bd077e0b24326809f02da1a7c02d83130292017c00783450c9e2ce45bc80dd0fde043a02fc099002a0a2c1eb8b0880b70d241a58179057d015e34f82ba8027039c14280b701ce006418881270c5e015c00a82c904fa032c02f816f028e05143f380bf00b6004c08182f127a61b42081c0e7003202dc02b82c90196017c1888145002a049c0a380bf174a4c7437891a9139a0cbc00f852e802700545aa8013167a2c8401c8719105614147f0405b816e0054218805a817f241c13e8019025245d40958e41021a14542d19001012a4c74405942f0949017e06580e704fa015c1648019016e0b6400a8103133a017c088864b022e0bc4368849f017d045e98e89b680bf267401c84311be24fe45c7844125ce09d483c801f0f16017a081c0cb01ce09f402b82c9003202dc09491750ca6043498e8103291623ac1e3410d85e202fc396410381ce006405b81290196015c1648ba5263a06744e692630a9a4942065c0e704fa015c05b80190622049c00a82e90206032c0a381450fae1f7c4ab85a32aee40044838571012a12942b989e10b41040e07382e505da09f402b8019002a040c55c8a8700ce064c12c886d105e11ac15189b7006253ec226817d0219040e17481e70ca60e442b0815681cf039c4078e9904f20cfc02b82c9055a02dc16c801505f20bdc1b5835306da183401e825b10ca448408181170dee13944dc931d093e0a742f490390221045e795863f192613f2088c22102d2180c5908b3d16aa29c427d92cd2581040e407843125ce007c02f80f99cde57743c585e281cf015c00a828b04da09bc80682c9016e26e407382ff01f222ec3ae8499090256ea07cc015051609b47cb81f481cf005402b900d016e0a2c13689b905b2039c0c78311002a0a2c13682c104e2098480682c901e6019c4f5899d02560f8433c84810bb503ce110860316422cf4538948b14264c4c19340e7802a015c164818f086202dc18886ed002a015c806828b04da26e4137827110e227ac984899d0e4a465417995fd07c1016e02d927880af015c1b2815880af039c05b815910f6015c423814528ed015e08180e701f20bfc05b815901ee015c0b78025804a1f0202bc87b00ae18bc04f82d901e63034088828d10f6015c31782210b4e1a7c8d191871242448cab94111a69a088432685a725e21a7c9e68b2516e229e45b48199024103ce43d80570c5e027c16c8ba50bb217440de80f3001e088432685a72ae6076c5928b71279e0482086d37f19463fc2081c0f9002a0a2c68380e705fe02dc0ac887b0eae21c422d87c1251903e607c82e5016e00540ac805710f645cc56140ffa39a2784a7140f981ce0bfc05b8159002a45cc43d8acc81e7201c89a40e7816e0c4400c80f3002a122c683818f10e2116c0738a7081e702dc1888019002a0564ad9835b06ba51da067c0cf1c0102de17d82fd016d039ea7d80e3a32600e40bc8e16816f02dc24c8f7c81b30b4c3018b4b2a6a2cf2024c499009102de17a8265016e019c05b8431002a00f40c9825b10da20bc04791930d8a3cc413e80152326064c01e825b10da20bc218807d00122194461860d08b60a2c3158f7d12821204a7494870aaa195c2348f5b0a12432205bc0d9016d036e7008e7f27fa38fa06cc015031e00140158cd2816f099405b40cf8866380a05bcf7d011e005401e819304b6219446180b704fa2504a7489530b1a0ec4a188140819b2a9c9e38c1e816f464c00a818f051629c443880b71b4e129205bc8710bc6259c2409575094e307c22290c6811f005425f405da70a02740e14049802a385c740850f1cf500ee70084c91ced008e2c08f7080431d1c7b04015802a025c01d8015030e)))) (q (q (ReplayFast.packedGroup 6 0x21944618309073e124423f8f6f03d21d1cabe8c1f0cb632ac645945f09c61fa2017c4450aea11fc0018537002a063c018825710da20bc0f48de3005e00de2238a708067000c29b8015031e00c4009825710ce2074184839f1bf21d1cabe8f870cc60e14a2f402f9d623da42c08f668047008c75b400da7fe2672001c02f075a21b445f8273000600344078285002a178a017c80f001a00540018e7f00620d9414282791d32435c7fc80cb04b5000e1428003005e005442f886d117e0c1400682730a0a5772001c02f060200540018093001a0c1474080131c9a1b7c3c5828503b239f2001c033050a000c0178305002604c4023800d06d612641ff4003806e1204017830100060034018950710ce2074434891910ca230c890830504f200f401f90d9218e196c8cd403f8bf2004c08c82dd1ff63bf479d90c91aee046c649403d80b23f943458e4e806f000c0178301001a00c4a838869123221ac453886522420c142fc880f067e004c13c8037007a0b747fd90d51dfa35dc60585a5038e436464981051a5100f6407802f06020c143db836b06da1e2cad08b56806f12943db801300b23f948208c9313ae2d5c15680fd202d000e018950710d22464435892f005e0c1418085f9001a203c00a80030902577473780f922ae466c2e4865b07ee1c02001c431005e0c04006830506d6203c00a87b701f2000a017c03f002a003401e950710da22fc01b804900b60c0c049828510d224641398499090a141c09e802f1c39016e006808e8093003400a8037007e012470b83030126005424c84851cf61c7473b403f807e141c00a800d007a541c43688bf006e00fc02d828503da02dc00a8499090a09cc7bf8c55027902de00a800d007a541c43688bf183600fa02dc285001a0c0c24c8c1b222100fe142803f006e003402d85030932434a02dc36b007e05dc3318015001a00f4a83886d105e17e4787850900a2014c02a8adb06d605b401f8037017a003413c8ffb19fa0c0c7f281b9083500fe00682851ec2005401e950710ca44841b2827902063c9a01bc015001a00fc14280370126016c283801506b2387a02dc0151c2e38040e085af0a0639dc2408e7a806f571c01f8285002a003401e836b006e05dc33182792a0e21b4417884b0026016c05b8059021a412a05bc1770bf2111478781bb15b607047f2405b9df205547654037807e0a1400a800d007a541c43688bf10ca230c89082790bf2004c0f68f391d5e3d846bb80371e763cd415692751eb2307c7ad84ad25c100fe181800d050a09e413280150912005401e950710ce207401f817708f617e42228ca31e6100fe7b08a970d163c9a01bcc9318363c9a006c49500b609e404c836b101e0cfc00a800d012600fc71c8ea11c1217e405b830500963a8c01b84ef1d2e121ca6e82931d1d00de00a8ea30f16217c434891910d6229c4368839006e17e40098e511aee3a6c0e3893f022e031c06483af0b8a4b3c28b403f802a203c02d800d00262b2c435892f023e394c0908305092200fc36f80931d3a04245e54121802a0034407811f1c16016c2f980931c4207040908e9d002a121c68c8e908243203c0068015023e382c02d82371c41047e407805b001a2b2c4348919016e0c142488015012611fc0708119a3361e2c2e481d8816f124405b4117802a097c5478e9e816f005402d800d03de381c326400d80b6203c01880b704ae21b441c800d09220264789805921fa1a8423f90ee801b124404c80b700b601640188257022e21a448c800d060a046423f8110823302648cd865b0a0211fc875400d8132016c05b80590062095c2fc886d022e20e401181770019045e78685011e2a0c142818eb6822343fc2c090f0821b05dc12740b7892202dc6ac8867103a016c13c880f002604341828111022e400c7ed90090dbe1e340ec4117888a1d442a4882a82233fb434590ba821b3564436882f109617cc0188013038a043423f8d19286a3dcc56d8f0e821b3b640ba8eb8816f124405b83051ab2219c40e8869123221b441788651186448440c85f30062016c13c880f067e1edc0868111223e111410381170232401423f8c9321da046e93a8c1e8233466c39f85c52825045e0188d5910ca2064433881d10da20bc2f98207088a21a488f891910d6229c4979121151e071c3c79435075e48cc5ab92cf0b92111c6498bcb1ff904460188099002a04b423f81110b0242d46318fea822342a46318fe6821b1edc6ac8867103a21a448c886d105e219440c85f3006204342228207022e11fc08841179e22318c76641118f1e44dc5ab84471dfd0436764868b1ddd02de248810d00b609e40f78d5910da20bc0888d450132005409680b70d8a140c7f541119ab221b4417844502ee140c3628ecc821b124402d847f03da35644329121006209e4086811119263cb42c08f2882230d940e7410d9d66315475a4105a59e0eba02dc49500b60c0c1808015020a0fcc2488e9e820b0c0402d8509002a14042488e1c81972194890810280b70c0c04c880f0602032c02d8f850a12440a02dc0cb060602644078301002a441412e8867103a21b4417827900b640240aa8a9680b7142402d40cb860602644078301002a441412e886d105e0f7c13c836b06da004c065810505ba401c78a8a9700aa05dc08c83a90a8a54044c3813a820b) (ReplayFast.packedGroup 6 0x1c010802f0006005422d8b21007a0c1ca7d80312a0e21b4417886510f221a42fc801300e602e401380f901d2447c80e403d80060054145845b167a0984a7d801306161d5c1cf833516aa41dc0bf81aa804b000c00a828b0042004c012806d0c5602a472a4025800e056404f8003002a00bc010845b007a0c1c05c802502fa29c201ec003002a0a2c017802108b6180c018950710da20bc110826100ae461c4908881113e220c42b800700ca53ec433881d00260c2c3ab80c707620ef41df8b55165e03ec3268b57108603c42ba80b6805f00840038105007a18bc13e80190006004c21893ed00b60b241e482ad08820884018950710d6226443291210bf20924047817d005e03f47fd87430a021b7ca2f9147069a3fdc3fe877f0632120421b8ff307e21a62017c17d0442004c001830b073e00c4a838869123217e416e8fd90e8601549d6945f02a6185c9e5802f2091023e018950710ca44842fc80030026005481d93f91fc2015413393ad0642171430b831f0fd1016e0098003061610c404f815904d601941f483b1011e1f548d9403d820a10c401080312a0e219443c80070006004c00a828b00b6369c15c803d060e15f42208445218e408c6e9904a807b10c40828003002a0a2caba84a70042016c15682c9057209bc13882c11b4e00c4a83886b125e21944618879000e004c18595670c1a1d5c01e81070262572c050809b0efa04549fd84670db62f2c816410792ce03bc9fe81b504964052082c0210062541c43291210006004c00a8871020a0ab413e84410876040a082c09f004200544388431000e000c009827d00320564185806507ce0fa41d88105011f004c001830b073e023c22080ca820b1f5415281570036173a081cff120de411407ec055062a099a07cc03126fe4e6ca2540e99dae1a3c76840e38d72144c20940d58cb21e0c3f440cb8062541c43588990006005414580b30c5e024a063cefd1dba3be419c8ef0816f1294861845d2a8236ba059c013204e3f5480580752021024e018950710da20e406283cf10d22464432912110f217e499d934122b216ec9a88763032e1a7c89187ef01f6248421b9187113a496497f837d0c324b22047c0312a0e21ac44c8003088201f60098efd1d963b7476b80758e8605f40df405b8862000c00980150516395443840498bf23bf47688ef70f1216ea010c0070006004c04c804b0042012202cc4c5007f00fc0a7876703b900860038495004200de00180150132125418387570516012c23f84c5096e00dc137900d01de51da01bc15904d60ef4007816f0e350086003830700060264010803709221d5c5aa81f70e0611fc2808110806f000c04c80070096004c01b804983220c2c223860b08fe131401f814f235a02ccae08d14807f004c001830b007e0b240129476807f000c00a828b02b20934138900d053e066a01bc007004200fc183839f00620264001875704421adc35c8491098a12dc01b81d116e2512c939864f16ba171406f87e909561e243c088f8807f026400183070eae12445aa8037800602640fb849508fe1c0c2c0874728d50086001801501320a2c003804b002610c47ba960503221114248802104da09bc80682c9007a125401b403d80ee035201bc4912c0a0264001804b1eea11fc001801501de29f44ce87030fc607da010c43104c2004c00a81591caa00841df8e2b01461e2433b4033a01a027a017c1e30c990086110809f02b21a7c06e83bf125221fc8c3886116f1001e0018013061a00840038033005e53ec00c90d68067005400c85e2805f00c400180150026095c436802103d2001c31785e30be6063c3318867103a21ac44c88bf06120e7c60d8f6320f2041c3a3957d0c1e54dc1a74007800600840f48031002a004c186848b04ae21ac44c886d105e0264305802f211a3e142788de321ee140c87286eb21fa18ac2f49503090e4e0c39a8ebb069e0f64003402f800600840f480150706063c018825710da20bc24a8491088a01f401b80091e0a3db4a0890e28043000c01081e9002a00bc0c780330cc608845388503098a12dc53c925514e500be0098003061a0054245827d0862000c00a818f004207a4009830d091600cc01e887102c201b43158da7116e395449b802e807b198c018825710da20bc04c8495092200f401f807d006e4dfc004941121c100fe04c8495092200f423f85f9002601d4281905925aa43aa01ec5031e1900ce00181e9002a063c009830d091618bc019803d086221c43158da71caa092c8068022807b000c00a818f004207a4018825710da0e0c33185f9105e01f41108a7100a22b6c35c86b7098a12dc10f8a79065629ca019c003004207a400a818f092a11142fc803104ae21b4417886511860e0c331807d00a2014c56d849108fe087c01b85031e02368486e81b70f320332017d00d05922674011cebb07c10086010802300060054009830d091609f4ae38f608047000c29b803100260c3412b886d105e02643058de31ed603a424880228043000c00a862f0a6e17e40c780310026095c433881d10d6226443688bf107221944438309073e306c01780e31e72008433184450b8655f47c3927328be0d3435c86b70012002c02885c50456490406482e7021e1fa2017c495005e17e40018013088a00cc29b803104ae219c40e886d1072)) (q (ReplayFast.packedGroup 6 0x3a042808e7a801b002c00480030026005400e828b001a18ac72a9575246a0b2415c8021004a0c2402a80af0972008c93c4025802a000c00e828b000e00e4183818f036a4a7c94040218006004c004830b061a183409887570142007c93c401d8012000c009827d00320c2c1868131008e573403281d702b216ac2d187d9024602d2006c003002a001c01c8e9910e20964a7d88671cfa39d440e857680171254004c009003a00540048099104209f400c819304b62194890800d004211340054021801a10c4a7d400d8006004c004800d0c420064186830b002a049401084b91ac2568c03593ff03a5008600680150012026441080190326096c434891910da22fc43288c3000e06c40ab84810042009400a80090132208400c819304b621ac44c827d0006001c01c80130a8e14142a282dd037e38ea012c03b1cfd0036004809904fa005441080190326096c4329121001621ac44c886d1072000c009830d026a0c2c1cf862f000e00e4a7d80cf2a1a003425c8025037a47648e8858d27fe4a140614025a2ea158c4058716801b055c0068025077a0edc106402584420e7c326960b0346027c0ac80c50d3e0ec45d193cf0b9619c2006c3bf07720832005c003002a001c01c80131c6e39342ee8e748013002c033800b000a000c00a828b000e00e400980091caa48d4164826d253e0032004c003002a0a2c005849308e2219443c8005003e19ec1308007030a120c25c8025055a00243fb88e91d050096110809f02b2039400d95430fde1fd45bc4021802a129c25682731cfe0904700400b80060054145802708e2219443c80210c5601b40038013004a10c4a7d800b0055009600180150516009c238886d117e219443c802100da001c0098e550572002c1398025026e03bc0c7402b8d8222da013c021088e009c02580210006005414580070072004c72a92351eea0b240da93ff24f1009e00180150042063c22380258042000c00a828b000e00e40098e55246a0b240da85632501008600a8021104211c4438886d117e09cc00a88710006001c01c8e750e7639f2010c021009611fc24880250802131401b803e804b005400180070042124423f804b007258147ba80e10e862d5428080a28043000c00a818f00260c24145800700720094010847f004e1314a3382332915009e68a92810806216ca3b402580060054145900d01a1008600a910504ae21b441c80070b5a124423f80a301ce160470c80351c85002e15682b901b5001e003800b003b00ac002400b800600541458007000a019c08080070926005443880098006005404a806701ee0a2c1308005003e19ec0098497097200241cb88eb03850026002801f00ce0b4c5ab87ef0cf60e7c02e8602800f007400380310006004c0108495001209f400c830b032604c4ae6825b0f0a0194432886d10d616ac89088bf113200940179125086209ca004c021092a00740188003002600541458e9904b62194435886710f2221c44c881d004e178ca7d9079209a435c7c3804102fa170c004800b24e60d3417385c506260de46838523055a0a5c0ef40278062008424a8e9904b6219c40e886d105e219440c80bd003a000c00a8da929f641e486b90c12a424e549bf8415289605ec34e80df0e89008600e80310006004c010802704fa00640c9825b10da21ac45f8899005e09cc00e8013000600c40c9825b10d62264220802fa0f241347fc807521b500960018013002a50cca7d8024804f007401880030026005474c85e304b653ec432886d10ce41e48268efb21ae05f47c38747110e20bc41c881d00fe0024005805100a618f4939945f0b8603ec06482e7099a183c4958bb4804b41e482690c10bba3fe2010c00700425814183860b088e005404c800700961d0436680588043000c0038013061600dc00180990eae00748d88013002a0a2c0038b550c9e359c03b806d1caa55d453e82b9095a03ba00ec02f0042001c00e862f04fa006401282ad0592004c00180312a0e219489094fb10da20bc013810306160e7c435889910f200f403e95cd2b96133c059403d844253ec018950710da20bc43288c3000611343018b3d0226489445988dd278e03345a584ad1fe6135c8384027912a378c7f040258026000c185839f29f600c4a83886b113221b441c809f02b201941d8807d018a032c0498221054a1a7c32b82b50fd2461c430401d805e53ec01080312a0e21944618879000e000c00980150516088401282ad201a0b2413682c1079200f4204801d060e009c02a8485013602ac48793fb072a1fa480b90232022407c3be80d50d6e038c233804d00c1009e001802f29f60084018950710ce2074436883910ca221c43c88690bf2004c039802701d2447c079900b0e8e3e1c0be85c30012002ca2f80c907420b9a00ec021000600541458025055a4034164826d005e53ec003803100260c2c306801d02621214050890f0efa1fa200ec00304421d5c0b4802f29f60084018950710ce2074435889910da20e4432888710f217e400980730d6e01249fe80f3204e083c8058f8702fa144c2e187950d5a0d34004800b00a2032400e82e6809353eca83886510f23bcc240804880ab04bcae4403d80060054145826d201a3f44156802f0042001c009845b164200f41838055017a119424c828f01b2007c1cb88ea80ab) (q (ReplayFast.packedGroup 6 0xa1c13e806b031e241c069814700b2005400b86d100260bec1e280832291005e9ff89070132009c0269498802b0674396400d800a000c04c800706d6073c00c828704fa063c0a3813f002a192c3228017001a0c2c4f092a500e6521c02d931c801b001c1b58003050e0a440c78135001a00140b7827d013200640c98015003a0e7c00b83b905f647cc110864d02d2531c3ca858522ee00ac0cb8b2c802f001c1b58003050e063c04c8019002a1914325800d027e0a4448381cf00f6004c17d83c5073a01041c780450c72005a009c00706d60a44483800300260cbc32a8041191a1b4200ad279001b001c1b58003050e063c09f827d0032073c04c865322ea017400a800d100253e400bc6bd00e500560cf836b050e063c09f81470522006404c809f06150036148864d0086055c1e280a328fe14b2001c017000e00548d3823d003e073c1b58021012e019c006918301a60a2c01b8e5b00062d9c06b860b0125008600b800706d6005411e801100424ffc98480752931008600b800706d6005411e815b0022469c00f81cf00d609ec04685570042008c250877500de49b41979499000636da011c23d02b601ac1aa802306220c240d286ed00ae1f6403e4023a34e08f400f83c5010601f43e891dd093201a2010c995011e0c9404180470349005e0038015234e08f400f836b02de1cd42b1880b010e13140f980bb00a60884301864d167a48f42718aa8802b0054003836b0062025c19186d5000a00340e7828b0066005c968802d0042000c2a091e28043001c018809706d60a2c002800d002e00b43be83230c9a08cc0e78033002a047409f8147026a029c36a845b1d32008401e803f00720b4460d40218b0a008a00bc0070062025c1b5828b049a00541918005001a01ec01080170006024c5b34021800e0dac0188323012e0a2cb05864d0466073c0198015023a04fc0a38135014e1b54002800d0862116c0118021006a4ce417f831a804710241108169298e1e542dc81cb11ee02f446c841d278e0d0a00ac00706d600c408e83230daa00140068097039e163c15388370256122c17f862b2c160e64019832f0046120400a4031a4f2001c1b5803b052219340c78c13016600c4021403ba4f2001c042827b06d6073c0358f971f8616fc3828049064a00ec3c382310cce015201dc00706d616fc609864d008600ec0294043967a2d449258b568077001c1b58c13000a16fc0358fc300923e5c17781390b421c1441281570a5a18b426f807f00f100ae447835f16850026940929f0b69001e003804b098a51dc02580670086194c0048143039e00cc0d0804f00564ed401183d5090200ea027c4c5009500ae02586530086073c03b80a9006601943c884fb00ce00240a18b2b04420684a53858324ca23dc46c93b50046117490d802b090e026a015d495090229cc0be802a8097525c94085630b69010e02184c50096010c123899d0096073c0368ac28097010c26281cf04f60a1c021809100ce00349da804f0e0a20940548089009634543929189207201fc465404b8e0a04ac033800d039e0c24025813308aa0152027cc13015227fcaf985e1015634ac05682ff23f60cbc0574043a92e010c53892810ac614c2021c28700e2010c027899d0086073c0368b08808736f46e58287039e02a40308043034e213c028805f02961c54981405f9b7a213c0318dcb050e017c0294061850e372c9408563055e3e5c9978054807700d401d878f005d013e01e843f009d00c60858060804f08f49ff86a2804310c401f93870041007621880ed007e23d40134013803a14140094021806a00bc012830b06221e2c285894b0076196c01084f90b3e00c2059c30102b902be0f685070025027e05f809e8157282c04f40a982ce027a007c2ad001d020e07a809e8007000c04140a383d6027a050c2ad0501026e00186fc812b0ab429a409380062b62047d131013d01fe785809e80fb197c04f40779fa2027a03ac003171501ce0018fc480db552404f406ba9ee027a032d2d7013d018600185c080bb390404f405ba7a6027a02cd211013d015e4ae809e80ab000c3f8405380063eea028c3db013d0136001941a8097253404f4049858e027a023c29b013d011615e809e80830a7404f403f80063e8201ec0031f5100ee0018fa6806f09c404f403580063e7a018c0031f4900be0018faa8057000c717402780063e2a012c0031f5900860018fa2803b000c7dc401580063eca009c0030ef100360038009001a056404b827b098a3e5c7e18091089e0112006c009012e056400384c5048e566c4ce4009800e0a2c0ac826d0012000c609801f073e0f0c326800d133a531c0c783070b0a2b6492b8b46801b0f0c32683b9003e304ca3b8003044205a40c7830715b23eb45a38289167100260018009000e0a2c1cf93b5060e063c445866302b2088453784fb201a09c425b9225004629cc16188b2801300241838007023a5682005c0031f5a3e8428593388013000c003828b15b2002414881b514fa2de47d58fad11161e240f18fa68013000c0038ad9168e19345bc924b098a2dc2003ce8b098a0dac1b694968007000c24d80088007002c006801d089a10c4a7d8009000e000c0098015051639f45658485096e219473b845710f20ab415c94f0803b10c4a7d8007002a002422d80190932) (ReplayFast.packedGroup 4 0x60d940018005250a21eca75809d077a20cc00d864d00021314a3384810012001c038809501d615a2000c005098a000c04e800510f64a14121800102b6000c942881328ce163425c80a100e60c1c02a40018006088434f887b077a19342ba839f106605b40068001237a24ac490892310ae227448f80b10c8e002c536400182da08845388603135e2cbc3b181970001003600185750036193c2c680c08017037450d40098006088434f801b003e19dc5bc808b16ad001e00182210036007c33b8b7914fe54145ab40058006001c04e80050ce20024007853f0c050026338816f0a9e0034327400580060014003801904fa002404e82210d3e0a1c04c862f002202949e685750016003c00992e7047645fa009c003000a001c00c827d001255a4b05400b8a9a05f4005401180060a1c04c809d16e6004c0078a7916a208ec008918526520132009c00304421fbc04e869f003218bc002816f001a2dc456182e50d7e507c5928927005e00943bf8472801b000c00c8653101a06b2004c003077e201c07f8c0d0051001e001809d000e003c0b7947700060274003800f02de0202003d27900063e5c0958fc3101a1c141c68725001208ec0438d7b222a02cc02a4003800e00348d3823d003e000c1b581cf0032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33544 : (runProg 6 (evenMask 217) (s33544,get4 s33544 0) p33544).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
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
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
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
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6253 := (m.poolC false [18, 33] [30] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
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
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 45] [30] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h42 h44 h82 h84 h86 h88 h90 h102 h104 h106
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33544 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3291 127),Z7387,(R u1 Z3 1)⟩,⟨(R u79 Z743 79),Z4646,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1750 102),Z5859,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2568 113),Z6721,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3538,Z7664,(R Z167 u20 20)⟩,⟨(R u84 Z1006 84),Z4980,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6098,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R Z2775 u22 22),Z6847,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3764,Z7851,(R (R Z379 u24 24) u40 40)⟩,⟨(R u90 Z1326 90),Z5179,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u44 (R u42 Z2148 42) 44),Z6255,(R u44 (R u42 Z2148 42) 44),(R u44 (R u42 Z2148 42) 44)⟩,⟨(R Z2987 u26 26),Z7005,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z593,Z4108,Z593,Z593⟩,⟨Z1469,Z5600,Z1469,Z1469⟩,⟨Z2358,Z6548,Z2358,Z2358⟩,⟨Z3185,Z7168,Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3324,Z7449,(R u65 Z28 65)⟩,⟨(R u15 Z761 15),(R (R Z4735 u22 22) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1800,Z5970,Z1800,Z1800⟩,⟨(R u113 Z2623 113),Z6746,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3594,Z7702,(R u1 Z200 1)⟩,⟨Z1069,Z5011,Z1069,Z1069⟩,⟨(R u102 Z1969 102),Z6135,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u63 Z2821 63),Z6881,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u1 Z426 1),Z3826,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1356,(R (R Z5342 u22 22) u86 86),Z1356,Z1356⟩,⟨(R Z2236 u108 108),Z6311,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3045 127),(R Z7050 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4263 u22 22) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1503,Z5658,Z1503,Z1503⟩,⟨(R Z2397 u106 106),Z6585,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3215,(R Z7228 u82 82),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3394,Z7585,(R u65 Z62 65)⟩,⟨(R u79 Z793 79),(R (R Z4793 u22 22) u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u44 Z1833 44),Z6018,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2681,Z6784,Z2681,Z2681⟩⟩,⟨⟨Z258,Z3641,Z7739,Z258⟩,⟨(R u88 Z1162 88),Z5051,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u104 Z2062 104),Z6164,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6907 u82 82),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u90 Z491 90),Z3875,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1400,(R (R Z5367 u22 22) u86 86),Z1400,Z1400⟩,⟨(R u44 (R u42 Z2254 42) 44),Z6442,(R u44 (R u42 Z2254 42) 44),(R u44 (R u42 Z2254 42) 44)⟩,⟨Z3086,Z7108,Z3086,Z3086⟩⟩,⟨⟨Z688,(R (R Z4302 u22 22) u86 86),Z688,Z688⟩,⟨Z1542,Z5726,Z1542,Z1542⟩,⟨(R u49 Z2510 49),Z6619,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3237 63),(R Z7254 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3465,Z7632,(R u65 Z117 65)⟩,⟨Z917,Z4910,Z917,Z917⟩,⟨Z1886,Z6063,Z1886,Z1886⟩,⟨(R u49 Z2717 49),Z6826,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3701,Z7791,(R u15 Z314 15)⟩,⟨(R Z1256 u26 26),Z5119,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2130 u106 106),(R Z6210 u82 82),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u49 Z2927 49),Z6979,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z545 79),Z4018,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u84 Z1429 84),(R (R Z5404 u22 22) u86 86),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2321,Z6496,Z2321,Z2321⟩,⟨(R u63 Z3127 63),Z7134,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z715,Z4540,Z715,Z715⟩,⟨(R Z1630 u24 24),Z5775,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2535 113),Z6695,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3258 127),Z7333,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3295 127),Z7397,(R u1 Z8 1)⟩,⟨(R u79 Z747 79),Z4688,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1765,Z5875,Z1765,Z1765⟩,⟨(R u113 Z2573 113),Z6728,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3557,Z7683,(R u84 Z177 84)⟩,⟨(R u84 Z1016 84),Z4988,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u102 Z1957 102),(R Z6104 u82 82),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6854,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u88 Z391 88),Z3773,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u90 (R Z1335 u82 82) 90),Z5192,(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨(R u44 (R u42 Z2152 42) 44),Z6263,(R u44 (R u42 Z2152 42) 44),(R u44 (R u42 Z2152 42) 44)⟩,⟨Z3002,Z7013,Z3002,Z3002⟩⟩,⟨⟨Z612,Z4116,Z612,Z612⟩,⟨Z1479,Z5606,Z1479,Z1479⟩,⟨(R u42 Z2367 42),Z6558,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3194,Z7172,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3351,Z7453,(R u65 Z34 65)⟩,⟨(R u15 Z765 15),Z4746,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1813,Z5987,Z1813,Z1813⟩,⟨(R u113 Z2635 113),(R Z6754 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3613,Z7711,(R u65 Z221 65)⟩,⟨(R Z1074 u86 86),Z5019,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2001 u40 40),Z6140,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2846 127),Z6885,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z441 65),Z3830,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1363,(R (R Z5350 u22 22) u86 86),Z1363,Z1363⟩,⟨Z2241,Z6328,Z2241,Z2241⟩,⟨(R u127 Z3056 127),Z7060,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4271 u22 22) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1521 u22 22) u26 26),Z5681,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6590,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3221,(R Z7235 u82 82),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3417,Z7593,(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4797 u22 22) u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1847,Z6026,Z1847,Z1847⟩,⟨(R u84 Z2688 84),Z6791,(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3649,Z7747,(R (R Z272 u22 22) u38 38)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z5055,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u104 (R u102 Z2069 102) 104),(R Z6174 u82 82),(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6921,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u90 Z502 90),Z3881,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R (R Z1415 u20 20) u26 26),(R (R Z5372 u22 22) u86 86),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u44 (R u42 Z2258 42) 44),Z6447,(R u44 (R u42 Z2258 42) 44),(R u44 (R u42 Z2258 42) 44)⟩,⟨Z3093,Z7115,Z3093,Z3093⟩⟩,⟨⟨Z692,(R (R Z4310 u22 22) u86 86),Z692,Z692⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5743,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2518 49),Z6627,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3244 63),(R Z7268 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3491,Z7640,(R u65 Z128 65)⟩,⟨(R Z940 u20 20),(R (R Z4937 u22 22) u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1896 u38 38),Z6070,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2731 113),Z6830,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3739,Z7796,(R u79 Z331 79)⟩,⟨(R u90 Z1262 90),Z5136,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2135,(R Z6220 u82 82),Z2135,Z2135⟩,⟨(R u113 Z2943 113),Z6988,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4057 u22 22) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 Z1433 90),(R (R Z5408 u22 22) u86 86),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2340,Z6519,Z2340,Z2340⟩,⟨(R u63 Z3140 63),Z7141,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z719,Z4560,Z719,Z719⟩,⟨(R u88 Z1647 88),Z5782,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2540 113),Z6700,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3263 127),Z7347,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3299 127),Z7424,(R u65 Z19 65)⟩,⟨(R u79 Z751 79),Z4704,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1786,Z5891,Z1786,Z1786⟩,⟨(R u49 Z2596 49),Z6733,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3575,Z7688,(R u84 Z183 84)⟩,⟨Z1038,Z5001,Z1038,Z1038⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6112,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u102 Z2793 102),Z6861,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3795,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u90 (R Z1340 u82 82) 90),(R (R Z5317 u22 22) u86 86),(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨(R u42 Z2156 42),Z6282,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R Z3012 u106 106),Z7033,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R Z616 u108 108),Z4152,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1490,Z5628,Z1490,Z1490⟩,⟨Z2378,Z6563,Z2378,Z2378⟩,⟨Z3199,(R Z7182 u82 82),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3359,Z7467,(R u1 Z38 1)⟩,⟨(R u79 Z785 79),Z4757,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1818,Z5995,Z1818,Z1818⟩,⟨Z2652,(R Z6761 u82 82),Z2652,Z2652⟩⟩,⟨⟨(R u65 Z232 65),Z3617,Z7727,(R u65 Z232 65)⟩,⟨Z1142,Z5032,Z1142,Z1142⟩,⟨(R u104 Z2009 104),Z6154,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2852 127),Z6892,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z450 65),Z3849,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1382,(R (R Z5355 u22 22) u86 86),Z1382,Z1382⟩,⟨(R u44 (R u42 Z2246 42) 44),Z6410,(R u44 (R u42 Z2246 42) 44),(R u44 (R u42 Z2246 42) 44)⟩,⟨(R u127 Z3063 127),Z7067,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4276 u22 22) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u90 Z1527 90),Z5699,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6599,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3225,(R Z7239 u82 82),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3451,Z7604,(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4849,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1854,(R Z6034 u82 82),Z1854,Z1854⟩,⟨(R u84 Z2692 84),Z6815,(R u84 Z2692 84),(R u84 Z2692 84)⟩⟩,⟨⟨(R u102 Z282 102),Z3665,Z7758,(R u102 Z282 102)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R Z5080 u22 22) u86 86),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u104 Z2081 104),(R Z6191 u82 82),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u88 Z2900 88),Z6936,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u15 Z517 15),Z3886,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u90 Z1421 90),(R (R Z5378 u22 22) u86 86),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u44 Z2262 44),Z6456,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨(R Z3118 u108 108),Z7122,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z702,Z4432,Z702,Z702⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5749,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2527 113),Z6662,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3250 127),(R Z7291 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨Z141,Z3498,Z7644,Z141⟩,⟨(R u84 Z950 84),(R (R Z4942 u22 22) u86 86),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u102 Z1901 102),Z6080,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2739 113),Z6837,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3747,Z7816,(R u79 Z344 79)⟩,⟨(R u90 Z1268 90),Z5146,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u44 (R u42 Z2140 42) 44),(R Z6230 u82 82),(R u44 (R u42 Z2140 42) 44),(R u44 (R u42 Z2140 42) 44)⟩,⟨(R u113 Z2953 113),Z6992,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z567,Z4072,Z567,Z567⟩,⟨(R u84 Z1437 84),(R (R Z5413 u22 22) u86 86),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2345,Z6534,Z2345,Z2345⟩,⟨(R u127 Z3154 127),Z7149,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z723,Z4576,Z723,Z723⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5823,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2544 49),Z6708,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3267 63),Z7353,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3318,Z7440,(R u65 Z23 65)⟩,⟨(R u79 Z757 79),Z4722,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1791,Z5959,Z1791,Z1791⟩,⟨(R u49 Z2609 49),Z6740,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨Z189,Z3585,Z7695,Z189⟩,⟨(R Z1048 u22 22),Z5007,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6127,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u63 Z2808 63),Z6873,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z414 1),Z3813,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1345,(R (R Z5324 u22 22) u86 86),Z1345,Z1345⟩,⟨(R u44 Z2198 44),Z6290,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u63 Z3025 63),(R Z7041 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4184,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1496,Z5647,Z1496,Z1496⟩,⟨(R u102 Z2388 102),Z6568,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3209,(R Z7200 u82 82),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3378,Z7567,(R u1 Z42 1)⟩,⟨(R u79 Z789 79),(R (R Z4787 u22 22) u86 86),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u44 Z1826 44),Z6008,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R Z2670 u20 20),Z6776,(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R u65 Z239 65),Z3632,Z7731,(R u65 Z239 65)⟩,⟨(R u88 Z1156 88),Z5045,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z6159,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨Z2870,Z6899,Z2870,Z2870⟩⟩,⟨⟨(R u42 Z472 42),Z3864,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1390,(R (R Z5361 u22 22) u86 86),Z1390,Z1390⟩,⟨(R u44 Z2250 44),Z6418,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3080,Z7097,Z3080,Z3080⟩⟩,⟨⟨Z677,(R (R Z4294 u22 22) u86 86),Z677,Z677⟩,⟨(R u90 Z1533 90),Z5709,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R Z2478 u40 40),Z6614,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3229,(R Z7247 u82 82),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3458,Z7627,(R u1 Z102 1)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),Z4879,(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R u104 Z1863 104),Z6050,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u49 Z2705 49),Z6819,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3680,Z7767,(R Z294 u86 86)⟩,⟨Z1235,(R (R Z5085 u22 22) u86 86),Z1235,Z1235⟩,⟨Z2102,(R Z6198 u82 82),Z2102,Z2102⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6969,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u15 Z531 15),Z3998,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u84 Z1425 84),(R (R Z5392 u22 22) u86 86),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2303,Z6488,Z2303,Z2303⟩,⟨(R Z3122 u108 108),Z7128,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z708,Z4516,Z708,Z708⟩,⟨Z1606,Z5763,Z1606,Z1606⟩,⟨(R u113 Z2531 113),Z6670,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3254 127),Z7322,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3517,Z7650,(R Z162 u20 20)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z4948 u22 22) u86 86),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1911,Z6090,Z1911,Z1911⟩,⟨Z2750,Z6842,Z2750,Z2750⟩⟩,⟨⟨Z354,Z3759,Z7841,Z354⟩,⟨(R u90 Z1318 90),Z5156,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u42 Z2144 42),Z6246,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z2961,Z6998,Z2961,Z2961⟩⟩,⟨⟨(R u44 Z581 44),Z4092,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1447,(R (R Z5417 u22 22) u86 86),Z1447,Z1447⟩,⟨Z2351,Z6539,Z2351,Z2351⟩,⟨(R u127 Z3165 127),Z7160,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4634,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5833,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2548 49),Z6713,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3271 63),Z7360,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3292 127),Z7393,(R u1 Z4 1)⟩,⟨(R u79 Z744 79),Z4676,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1751 102),Z5864,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2569 113),Z6722,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u84 Z173 84),Z3542,Z7666,(R u84 Z173 84)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z4981,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6099,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6848,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u88 Z382 88),Z3765,Z7852,(R u88 Z382 88)⟩,⟨(R u90 Z1327 90),Z5183,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u44 (R u42 Z2149 42) 44),Z6256,(R u44 (R u42 Z2149 42) 44),(R u44 (R u42 Z2149 42) 44)⟩,⟨Z2992,Z7006,Z2992,Z2992⟩⟩,⟨⟨Z602,Z4110,Z602,Z602⟩,⟨Z1470,Z5603,Z1470,Z1470⟩,⟨(R u42 Z2360 42),Z6554,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3186,Z7169,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3325,Z7450,(R u65 Z29 65)⟩,⟨(R u15 Z762 15),Z4738,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1808,Z5978,Z1808,Z1808⟩,⟨(R u113 Z2632 113),Z6747,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3595,Z7703,(R u1 Z201 1)⟩,⟨(R Z1070 u86 86),Z5015,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u102 Z1970 102),Z6136,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u63 Z2824 63),Z6882,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z434 65),Z3827,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1357,(R (R Z5344 u22 22) u86 86),Z1357,Z1357⟩,⟨(R Z2237 u108 108),Z6312,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3049 127),(R Z7052 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4266 u22 22) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1504,Z5659,Z1504,Z1504⟩,⟨Z2401,Z6586,Z2401,Z2401⟩,⟨Z3216,(R Z7230 u82 82),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3395,Z7586,(R u65 Z63 65)⟩,⟨(R u79 Z794 79),(R (R Z4794 u22 22) u86 86),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1834,Z6019,Z1834,Z1834⟩,⟨(R u84 Z2682 84),Z6785,(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R Z268 u22 22),Z3642,Z7740,(R Z268 u22 22)⟩,⟨(R u88 Z1165 88),Z5052,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u104 Z2064 104),Z6166,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2886,(R Z6913 u82 82),Z2886,Z2886⟩⟩,⟨⟨Z496,Z3878,Z496,Z496⟩,⟨Z1401,(R (R Z5369 u22 22) u86 86),Z1401,Z1401⟩,⟨(R u44 (R u42 Z2255 42) 44),Z6444,(R u44 (R u42 Z2255 42) 44),(R u44 (R u42 Z2255 42) 44)⟩,⟨(R u44 Z3087 44),Z7110,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z689,(R (R Z4305 u22 22) u86 86),Z689,Z689⟩,⟨(R u90 Z1545 90),Z5728,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2511 49),Z6622,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3238 63),(R Z7255 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3467,Z7633,(R u65 Z118 65)⟩,⟨Z934,Z4913,Z934,Z934⟩,⟨(R Z1892 u38 38),Z6064,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2718 49),Z6827,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u15 Z317 15),Z3730,Z7792,(R u15 Z317 15)⟩,⟨(R Z1257 u26 26),Z5125,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R Z2131 u106 106),(R Z6212 u82 82),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u49 Z2930 49),Z6981,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z550 79),Z4038,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1430,(R (R Z5405 u22 22) u86 86),Z1430,Z1430⟩,⟨Z2326,Z6499,Z2326,Z2326⟩,⟨(R u63 Z3128 63),Z7135,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z716,Z4542,Z716,Z716⟩,⟨(R Z1631 u24 24),Z5777,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2536 113),Z6696,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3259 127),Z7339,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3296 127),Z7413,(R u1 Z9 1)⟩,⟨(R u79 Z748 79),Z4692,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1770,Z5882,Z1770,Z1770⟩,⟨(R u113 Z2575 113),Z6729,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u84 Z179 84),Z3559,Z7684,(R u84 Z179 84)⟩,⟨(R u84 (R Z1020 u82 82) 84),Z4991,(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R u102 Z1958 102),Z6106,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2781,Z6855,Z2781,Z2781⟩⟩,⟨⟨(R u104 Z392 104),Z3774,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u90 (R Z1336 u82 82) 90),(R (R Z5314 u22 22) u86 86),(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨(R u42 Z2153 42),Z6270,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u90 Z3004 90),Z7026,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R Z613 u108 108),Z4120,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1480,Z5611,Z1480,Z1480⟩,⟨(R Z2372 u38 38),Z6559,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3195,(R Z7176 u82 82),Z3195,Z3195⟩⟩⟩,⟨⟨⟨Z35,Z3352,Z7458,Z35⟩,⟨(R u15 Z766 15),Z4747,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1814,Z5990,Z1814,Z1814⟩,⟨(R u113 Z2636 113),(R Z6755 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3614,Z7719,(R u65 Z225 65)⟩,⟨Z1075,Z5020,Z1075,Z1075⟩,⟨(R Z2002 u40 40),Z6146,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2847 127),Z6889,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3831,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1364,(R (R Z5351 u22 22) u86 86),Z1364,Z1364⟩,⟨(R u44 (R u42 Z2243 42) 44),Z6336,(R u44 (R u42 Z2243 42) 44),(R u44 (R u42 Z2243 42) 44)⟩,⟨(R u127 Z3057 127),Z7062,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4272 u22 22) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1522 u22 22) u26 26),Z5683,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6591,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3222,(R Z7236 u82 82),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3418,Z7594,(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4798 u22 22) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1848,Z6027,Z1848,Z1848⟩,⟨(R u84 Z2689 84),Z6807,(R u84 Z2689 84),(R u84 Z2689 84)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3651,Z7755,(R (R Z273 u22 22) u38 38)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z5075 u22 22) u86 86),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u104 (R u102 Z2070 102) 104),(R Z6182 u82 82),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u104 Z2897 104),Z6922,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R Z507 u106 106),Z3882,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R (R Z1416 u20 20) u26 26),(R (R Z5374 u22 22) u86 86),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u44 Z2259 44),Z6453,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3099,Z7116,Z3099,Z3099⟩⟩,⟨⟨Z693,Z4356,Z693,Z693⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5746,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2524 49),Z6658,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3247 63),(R Z7282 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3493,Z7641,(R u65 Z129 65)⟩,⟨(R Z941 u20 20),(R (R Z4939 u22 22) u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1897,Z6071,Z1897,Z1897⟩,⟨(R u113 Z2732 113),Z6831,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3741,Z7812,(R u79 Z340 79)⟩,⟨(R u90 Z1264 90),Z5138,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u44 (R u42 Z2137 42) 44),(R Z6222 u82 82),(R u44 (R u42 Z2137 42) 44),(R u44 (R u42 Z2137 42) 44)⟩,⟨(R u113 Z2946 113),Z6989,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4058 u22 22) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 (R u84 Z1434 84) 90),(R (R Z5409 u22 22) u86 86),(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨Z2342,Z6522,Z2342,Z2342⟩,⟨(R u127 Z3151 127),Z7142,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z720,Z4568,Z720,Z720⟩,⟨Z1655,Z5783,Z1655,Z1655⟩,⟨Z2541,Z6702,Z2541,Z2541⟩,⟨Z3264,Z7349,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3300 127),Z7426,(R u65 Z20 65)⟩,⟨(R u79 Z752 79),Z4712,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1787,Z5915,Z1787,Z1787⟩,⟨(R u49 Z2597 49),Z6736,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u84 Z184 84),Z3578,Z7691,(R u84 Z184 84)⟩,⟨(R Z1044 u22 22),Z5002,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6118,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u102 Z2796 102),Z6862,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3799,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1341,(R (R Z5319 u22 22) u86 86),Z1341,Z1341⟩,⟨Z2189,Z6283,Z2189,Z2189⟩,⟨Z3018,Z7034,Z3018,Z3018⟩⟩,⟨⟨(R Z617 u108 108),Z4168,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1491,Z5630,Z1491,Z1491⟩,⟨(R u102 Z2382 102),Z6564,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3200,(R Z7184 u82 82),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3372,Z7483,(R u1 Z39 1)⟩,⟨(R u79 Z786 79),Z4764,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u44 Z1820 44),Z5998,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2653,(R Z6762 u82 82),Z2653,Z2653⟩⟩,⟨⟨(R u65 Z233 65),Z3618,Z7728,(R u65 Z233 65)⟩,⟨(R Z1150 u24 24),Z5034,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u104 Z2010 104),Z6155,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2855,Z6893,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z452 65),Z3854,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1387,(R (R Z5358 u22 22) u86 86),Z1387,Z1387⟩,⟨(R u44 Z2247 44),Z6411,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3068,Z7070,Z3068,Z3068⟩⟩,⟨⟨Z669,(R (R Z4282 u22 22) u86 86),Z669,Z669⟩,⟨Z1529,Z5700,Z1529,Z1529⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6606,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3226,(R Z7244 u82 82),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3452,Z7609,(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4855,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z1856 104),(R Z6035 u82 82),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u84 Z2693 84),Z6816,(R u84 Z2693 84),(R u84 Z2693 84)⟩⟩,⟨⟨Z284,Z3666,Z7763,Z284⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5082 u22 22) u86 86),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u42 Z2084 42),(R Z6194 u82 82),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6938,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z3911 u22 22) u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 (R u84 Z1422 84) 90),(R (R Z5379 u22 22) u86 86),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨(R u44 Z2267 44),Z6472,(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨Z3119,Z7124,Z3119,Z3119⟩⟩,⟨⟨Z703,Z4446,Z703,Z703⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5750,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2528 113),Z6664,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3251 127),(R Z7292 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨Z146,Z3501,Z7646,Z146⟩,⟨(R u84 Z951 84),(R (R Z4944 u22 22) u86 86),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u102 Z1905 102),Z6086,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2743 113),Z6838,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3749,Z7817,(R u79 Z346 79)⟩,⟨Z1287,Z5149,Z1287,Z1287⟩,⟨(R u42 Z2141 42),(R Z6231 u82 82),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u113 Z2955 113),Z6993,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z577,Z4078,Z577,Z577⟩,⟨(R u84 Z1438 84),(R (R Z5414 u22 22) u86 86),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2347,Z6535,Z2347,Z2347⟩,⟨(R u127 Z3162 127),Z7150,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4584,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5824,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2545 49),Z6710,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3268 63),Z7354,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3319,Z7441,(R u65 Z24 65)⟩,⟨Z758,Z4724,Z758,Z758⟩,⟨Z1796,Z5960,Z1796,Z1796⟩,⟨(R u49 Z2610 49),Z6742,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z194,Z3587,Z7696,Z194⟩,⟨Z1063,Z5008,Z1063,Z1063⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6130,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u63 Z2811 63),Z6878,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z415 1),Z3816,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1349,(R (R Z5325 u22 22) u86 86),Z1349,Z1349⟩,⟨Z2229,Z6298,Z2229,Z2229⟩,⟨(R u63 Z3030 63),(R Z7042 u82 82),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4254 u22 22) u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1497,Z5648,Z1497,Z1497⟩,⟨(R u102 Z2389 102),Z6570,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3210,(R Z7216 u82 82),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3380,Z7568,(R u1 Z43 1)⟩,⟨(R u79 Z790 79),(R (R Z4788 u22 22) u86 86),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u44 Z1827 44),Z6014,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R Z2671 u20 20),Z6778,(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨Z244,Z3633,Z7732,Z244⟩,⟨(R u88 Z1158 88),Z5046,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z6160,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6900,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R Z480 u26 26),Z3866,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1392,(R (R Z5362 u22 22) u86 86),Z1392,Z1392⟩,⟨(R u44 Z2251 44),Z6434,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3082,Z7101,Z3082,Z3082⟩⟩,⟨⟨Z679,(R (R Z4298 u22 22) u86 86),Z679,Z679⟩,⟨Z1536,Z5713,Z1536,Z1536⟩,⟨(R u104 Z2495 104),Z6615,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3232 63),(R Z7248 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3460,Z7629,(R u1 Z104 1)⟩,⟨(R (R Z887 u20 20) u22 22),Z4881,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R Z1868 u108 108),Z6054,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2706 49),Z6820,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z300,Z3684,Z7768,Z300⟩,⟨Z1247,(R (R Z5086 u22 22) u86 86),Z1247,Z1247⟩,⟨Z2109,(R Z6199 u82 82),Z2109,Z2109⟩,⟨Z2912,Z6970,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z539 79),Z4006,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1426,(R (R Z5393 u22 22) u86 86),Z1426,Z1426⟩,⟨Z2304,Z6490,Z2304,Z2304⟩,⟨(R Z3123 u108 108),Z7129,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z709,Z4530,Z709,Z709⟩,⟨(R Z1627 u24 24),Z5764,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2532 113),Z6672,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3255 127),Z7330,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3521,Z7651,(R Z164 u20 20)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z4949 u22 22) u86 86),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1913,Z6091,Z1913,Z1913⟩,⟨Z2753,Z6844,Z2753,Z2753⟩⟩,⟨⟨Z364,Z3761,Z7842,Z364⟩,⟨(R u90 Z1320 90),Z5166,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u42 Z2145 42),Z6250,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z2965,Z6999,Z2965,Z2965⟩⟩,⟨⟨Z582,Z4098,Z582,Z582⟩,⟨Z1452,Z5596,Z1452,Z1452⟩,⟨Z2352,Z6540,Z2352,Z2352⟩,⟨(R u127 Z3166 127),Z7161,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4636,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5834,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2549 49),(R Z6714 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3272 63),Z7361,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3293 127),Z7394,(R u1 Z5 1)⟩,⟨(R u79 Z745 79),Z4680,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1757 102),Z5865,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2570 113),Z6725,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3543,Z7677,(R u84 Z175 84)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z4983,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z6102 u82 82),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6852,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u104 Z386 104),Z3767,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u90 Z1330 90),Z5186,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u44 (R u42 Z2150 42) 44),Z6258,(R u44 (R u42 Z2150 42) 44),(R u44 (R u42 Z2150 42) 44)⟩,⟨(R u90 Z2995 90),Z7007,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z603,Z4112,Z603,Z603⟩,⟨Z1471,Z5604,Z1471,Z1471⟩,⟨(R u42 Z2361 42),Z6555,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3188,Z7170,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3326,Z7451,(R u65 Z31 65)⟩,⟨(R u15 Z763 15),Z4740,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1809,Z5982,Z1809,Z1809⟩,⟨(R u113 Z2633 113),(R Z6752 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3596,Z7708,(R u1 Z211 1)⟩,⟨(R Z1071 u86 86),Z5016,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u102 Z1975 102),Z6138,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u63 Z2826 63),Z6883,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z437 65),Z3828,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1361,(R (R Z5348 u22 22) u86 86),Z1361,Z1361⟩,⟨(R Z2238 u108 108),Z6315,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3050 127),Z7057,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4267 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1510,Z5661,Z1510,Z1510⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6587,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3218,(R Z7232 u82 82),Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3397,Z7588,(R u65 Z65 65)⟩,⟨Z810,(R (R Z4795 u22 22) u86 86),Z810,Z810⟩,⟨(R u44 Z1838 44),Z6022,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u84 Z2683 84),Z6789,(R u84 Z2683 84),(R u84 Z2683 84)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3644,Z7744,(R (R Z270 u22 22) u38 38)⟩,⟨Z1167,Z5053,Z1167,Z1167⟩,⟨(R u104 (R u102 Z2067 102) 104),Z6168,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u88 Z2889 88),(R Z6914 u82 82),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u90 Z497 90),Z3879,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1404,(R (R Z5370 u22 22) u86 86),Z1404,Z1404⟩,⟨(R u44 (R u42 Z2256 42) 44),Z6445,(R u44 (R u42 Z2256 42) 44),(R u44 (R u42 Z2256 42) 44)⟩,⟨Z3089,Z7112,Z3089,Z3089⟩⟩,⟨⟨Z690,(R (R Z4306 u22 22) u86 86),Z690,Z690⟩,⟨(R Z1550 u86 86),Z5730,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2514 49),Z6624,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3239 63),(R Z7256 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3488,Z7634,(R u65 Z126 65)⟩,⟨Z935,Z4917,Z935,Z935⟩,⟨(R Z1893 u38 38),Z6066,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2719 49),Z6828,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3733,Z7794,(R u15 Z320 15)⟩,⟨(R Z1259 u26 26),Z5130,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2133 u106 106),(R Z6218 u82 82),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u49 Z2932 49),Z6982,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z551 79),Z4042,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 (R u84 Z1431 84) 90),(R (R Z5406 u22 22) u86 86),(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨Z2327,Z6503,Z2327,Z2327⟩,⟨(R u63 Z3136 63),Z7136,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z717,Z4546,Z717,Z717⟩,⟨(R u88 Z1643 88),Z5779,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2537 113),Z6698,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3260 127),Z7343,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3297 127),Z7422,(R u1 Z12 1)⟩,⟨(R u79 Z749 79),Z4696,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1771,Z5883,Z1771,Z1771⟩,⟨(R Z2593 u82 82),Z6730,(R Z2593 u82 82),(R Z2593 u82 82)⟩⟩,⟨⟨(R u84 Z181 84),Z3560,Z7685,(R u84 Z181 84)⟩,⟨Z1023,Z4992,Z1023,Z1023⟩,⟨(R u102 Z1959 102),Z6108,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u102 Z2787 102),Z6859,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u88 Z393 88),Z3793,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R (R Z5315 u22 22) u86 86),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u42 Z2154 42),Z6278,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u90 Z3006 90),Z7031,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4126 u22 22) u86 86),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1481,Z5612,Z1481,Z1481⟩,⟨(R u102 Z2376 102),Z6560,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3196,(R Z7177 u82 82),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3353,Z7465,(R u1 Z36 1)⟩,⟨(R u15 Z767 15),Z4749,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1815,Z5991,Z1815,Z1815⟩,⟨Z2645,(R Z6756 u82 82),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z226 65),Z3615,Z7720,(R u65 Z226 65)⟩,⟨Z1129,Z5030,Z1129,Z1129⟩,⟨(R u104 Z2004 104),Z6147,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2849 127),Z6890,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3832,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1366,(R (R Z5352 u22 22) u86 86),Z1366,Z1366⟩,⟨(R u44 (R u42 Z2244 42) 44),Z6338,(R u44 (R u42 Z2244 42) 44),(R u44 (R u42 Z2244 42) 44)⟩,⟨(R u127 Z3061 127),Z7064,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4274 u22 22) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5686,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6594,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3223,(R Z7237 u82 82),Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3434,Z7595,(R Z87 u82 82)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4827,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z1850 104),Z6030,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2690,Z6808,Z2690,Z2690⟩⟩,⟨⟨Z275,Z3661,Z7756,Z275⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5077 u22 22) u86 86),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z6186 u82 82),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u88 Z2898 88),Z6928,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z512,Z3884,Z512,Z512⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R Z5376 u22 22) u86 86),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u44 Z2260 44),Z6454,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3108,Z7118,Z3108,Z3108⟩⟩,⟨⟨Z694,Z4364,Z694,Z694⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5747,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2525 113),Z6659,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3248 127),(R Z7287 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3495,Z7642,(R u65 Z130 65)⟩,⟨(R u84 Z948 84),(R (R Z4940 u22 22) u86 86),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u102 Z1899 102),Z6078,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2733 113),Z6835,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3742,Z7814,(R u79 Z341 79)⟩,⟨(R u90 Z1265 90),Z5140,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u44 (R u42 Z2138 42) 44),(R Z6226 u82 82),(R u44 (R u42 Z2138 42) 44),(R u44 (R u42 Z2138 42) 44)⟩,⟨(R u113 Z2947 113),Z6990,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z562,(R (R Z4059 u22 22) u86 86),Z562,Z562⟩,⟨(R u90 (R u84 Z1435 84) 90),(R (R Z5411 u22 22) u86 86),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨Z2343,Z6527,Z2343,Z2343⟩,⟨(R u127 Z3152 127),Z7143,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z721,Z4572,Z721,Z721⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5784,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2542 49),Z6706,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3265 63),Z7351,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3316,Z7431,(R u65 Z21 65)⟩,⟨(R u79 Z753 79),Z4716,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1788,Z5954,Z1788,Z1788⟩,⟨(R u49 Z2598 49),Z6737,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u84 Z186 84),Z3579,Z7693,(R u84 Z186 84)⟩,⟨(R Z1045 u22 22),Z5004,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6124,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R Z2801 u86 86),Z6870,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z406,Z3810,Z406,Z406⟩,⟨Z1343,(R (R Z5321 u22 22) u86 86),Z1343,Z1343⟩,⟨(R u44 Z2191 44),Z6286,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3019 63),Z7035,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z618,Z4176,Z618,Z618⟩,⟨Z1494,Z5631,Z1494,Z1494⟩,⟨(R u102 Z2383 102),Z6566,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3201,(R Z7190 u82 82),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3373,Z7486,(R u1 Z40 1)⟩,⟨(R u79 Z787 79),(R (R Z4784 u22 22) u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1821,Z5999,Z1821,Z1821⟩,⟨Z2664,(R Z6763 u82 82),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z237 65),Z3619,Z7729,(R u65 Z237 65)⟩,⟨(R Z1153 u24 24),Z5035,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2029,Z6156,Z2029,Z2029⟩,⟨Z2859,Z6897,Z2859,Z2859⟩⟩,⟨⟨Z459,Z3860,Z459,Z459⟩,⟨Z1388,(R (R Z5359 u22 22) u86 86),Z1388,Z1388⟩,⟨(R u44 Z2248 44),Z6412,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3071,Z7072,Z3071,Z3071⟩⟩,⟨⟨Z671,(R (R Z4290 u22 22) u86 86),Z671,Z671⟩,⟨Z1530,Z5704,Z1530,Z1530⟩,⟨Z2454,Z6607,Z2454,Z2454⟩,⟨Z3227,(R Z7245 u82 82),Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3455,Z7611,(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4857,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z1857 104),Z6038,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2694,Z6817,Z2694,Z2694⟩⟩,⟨⟨(R u102 Z288 102),Z3668,Z7765,(R u102 Z288 102)⟩,⟨(R u88 Z1228 88),(R (R Z5083 u22 22) u86 86),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u42 Z2089 42),(R Z6195 u82 82),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u88 Z2903 88),Z6960,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u15 Z519 15),Z3974,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u90 Z1423 90),(R (R Z5380 u22 22) u86 86),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2295,Z6477,Z2295,Z2295⟩,⟨(R Z3120 u108 108),Z7125,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z704,Z4464,Z704,Z704⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5752,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2529 113),Z6666,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3252 127),Z7297,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨Z148,Z3505,Z7648,Z148⟩,⟨(R u84 Z952 84),(R (R Z4946 u22 22) u86 86),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u102 Z1906 102),Z6087,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2744 113),Z6839,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z349,Z3756,Z7839,Z349⟩,⟨(R u90 Z1315 90),Z5152,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u42 Z2142 42),Z6234,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u113 Z2956 113),Z6995,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z579,Z4080,Z579,Z579⟩,⟨Z1439,(R (R Z5415 u22 22) u86 86),Z1439,Z1439⟩,⟨Z2348,Z6536,Z2348,Z2348⟩,⟨(R u127 Z3163 127),Z7151,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4588,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5827,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2546 49),Z6711,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3269 63),Z7356,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3320,Z7444,(R u65 Z25 65)⟩,⟨(R u15 Z759 15),Z4732,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1798,(R Z5962 u82 82),Z1798,Z1798⟩,⟨(R u113 Z2621 113),Z6744,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3589,Z7697,(R u1 Z195 1)⟩,⟨Z1064,Z5009,Z1064,Z1064⟩,⟨(R u102 Z1967 102),Z6131,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u63 Z2814 63),Z6879,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z420 1),Z3817,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1351,(R (R Z5340 u22 22) u86 86),Z1351,Z1351⟩,⟨Z2230,Z6302,Z2230,Z2230⟩,⟨(R u63 Z3031 63),(R Z7043 u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4255 u22 22) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1499,Z5650,Z1499,Z1499⟩,⟨Z2390,Z6571,Z2390,Z2390⟩,⟨Z3212,(R Z7226 u82 82),Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3392,Z7577,(R u1 Z44 1)⟩,⟨(R u79 Z791 79),(R (R Z4789 u22 22) u86 86),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1828,Z6015,Z1828,Z1828⟩,⟨(R Z2672 u20 20),Z6781,(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨Z247,Z3635,Z7737,Z247⟩,⟨(R u88 Z1159 88),Z5047,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z6162,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6905 u82 82),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z486,Z3868,Z486,Z486⟩,⟨Z1393,(R (R Z5363 u22 22) u86 86),Z1393,Z1393⟩,⟨(R u44 Z2252 44),Z6436,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3084,Z7106,Z3084,Z3084⟩⟩,⟨⟨Z682,(R (R Z4299 u22 22) u86 86),Z682,Z682⟩,⟨(R u90 Z1538 90),Z5715,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R Z2503 u108 108),Z6616,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3234 63),(R Z7251 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3463,Z7630,(R u65 Z115 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R Z4905 u22 22) u86 86),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1871,Z6058,Z1871,Z1871⟩,⟨(R u49 Z2707 49),Z6821,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3686,Z7772,(R u15 Z308 15)⟩,⟨Z1248,(R (R Z5087 u22 22) u86 86),Z1248,Z1248⟩,⟨Z2121,(R Z6202 u82 82),Z2121,Z2121⟩,⟨(R u49 Z2914 49),Z6972,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z543 79),Z4010,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1427,(R (R Z5395 u22 22) u86 86),Z1427,Z1427⟩,⟨Z2318,Z6494,Z2318,Z2318⟩,⟨Z3124,Z7131,Z3124,Z3124⟩⟩,⟨⟨Z710,Z4534,Z710,Z710⟩,⟨(R Z1628 u24 24),Z5767,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2533 113),Z6690,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3256 127),Z7331,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3524,Z7657,(R Z165 u20 20)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z4950 u22 22) u86 86),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1923,Z6094,Z1923,Z1923⟩,⟨Z2755,Z6845,Z2755,Z2755⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3762,Z7849,(R (R Z377 u24 24) u40 40)⟩,⟨(R u90 Z1321 90),Z5168,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u42 Z2146 42),Z6253,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u42 Z2971 42),Z7000,(R u42 Z2971 42),(R u42 Z2971 42)⟩⟩,⟨⟨(R u44 Z585 44),Z4100,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1464,Z5597,Z1464,Z1464⟩,⟨(R u42 Z2354 42),Z6546,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3177,Z7162,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z741 15),Z4638,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1712,Z5853,Z1712,Z1712⟩,⟨(R u49 Z2550 49),Z6719,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3273 63),Z7369,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u127 Z3294 127),Z7396,(R u1 Z7 1)⟩,⟨(R u79 Z746 79),Z4682,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1762 u106 106),Z5869,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2572 113),Z6727,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨Z176,Z3553,Z7682,Z176⟩,⟨(R u88 (R u84 Z1015 84) 88),Z4987,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u102 Z1955 102),(R Z6103 u82 82),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6853,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨Z390,Z3769,Z390,Z390⟩,⟨(R u90 Z1333 90),Z5189,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u44 (R u42 Z2151 42) 44),Z6262,(R u44 (R u42 Z2151 42) 44),(R u44 (R u42 Z2151 42) 44)⟩,⟨(R u90 Z2998 90),Z7008,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z605,Z4115,Z605,Z605⟩,⟨Z1478,Z5605,Z1478,Z1478⟩,⟨Z2364,Z6556,Z2364,Z2364⟩,⟨Z3192,Z7171,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3328,Z7452,(R u65 Z32 65)⟩,⟨(R u15 Z764 15),Z4741,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1812,Z5986,Z1812,Z1812⟩,⟨(R u113 Z2634 113),(R Z6753 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3602,Z7709,(R u1 Z213 1)⟩,⟨(R Z1072 u86 86),Z5017,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1977,Z6139,Z1977,Z1977⟩,⟨(R u127 Z2834 127),(R Z6884 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3829,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1362,(R (R Z5349 u22 22) u86 86),Z1362,Z1362⟩,⟨(R Z2240 u108 108),Z6318,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3051 127),Z7058,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4270 u22 22) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1516,Z5667,Z1516,Z1516⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6588,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3220,(R Z7234 u82 82),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3399,Z7591,(R u65 Z66 65)⟩,⟨Z811,(R (R Z4796 u22 22) u86 86),Z811,Z811⟩,⟨(R u104 Z1845 104),Z6024,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2687,Z6790,Z2687,Z2687⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3645,Z7745,(R (R Z271 u22 22) u38 38)⟩,⟨Z1181,Z5054,Z1181,Z1181⟩,⟨(R u104 (R u102 Z2068 102) 104),(R Z6170 u82 82),(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u88 Z2892 88),(R Z6916 u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u90 Z499 90),Z3880,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1413,(R (R Z5371 u22 22) u86 86),Z1413,Z1413⟩,⟨(R u44 (R u42 Z2257 42) 44),Z6446,(R u44 (R u42 Z2257 42) 44),(R u44 (R u42 Z2257 42) 44)⟩,⟨(R u44 Z3091 44),Z7114,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z691,(R (R Z4307 u22 22) u86 86),Z691,Z691⟩,⟨Z1553,Z5731,Z1553,Z1553⟩,⟨(R u49 Z2515 49),Z6626,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3241 63),(R Z7262 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3489,Z7637,(R u65 Z127 65)⟩,⟨(R Z938 u20 20),Z4920,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1894 u38 38),Z6067,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2727 113),Z6829,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3735,Z7795,(R u79 Z328 79)⟩,⟨(R Z1260 u26 26),Z5134,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2134 u106 106),(R Z6219 u82 82),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2940 113),Z6983,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z555 79),Z4052,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 Z1432 90),(R (R Z5407 u22 22) u86 86),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2328,Z6512,Z2328,Z2328⟩,⟨(R u63 Z3137 63),Z7137,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z718,Z4548,Z718,Z718⟩,⟨(R u88 Z1646 88),Z5781,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2538 113),Z6699,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3261 127),Z7345,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3298 127),Z7423,(R u1 Z18 1)⟩,⟨(R u79 Z750 79),Z4698,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1772,(R Z5887 u82 82),Z1772,Z1772⟩,⟨(R u49 Z2595 49),(R Z6731 u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z182,Z3572,Z7687,Z182⟩,⟨Z1037,Z4996,Z1037,Z1037⟩,⟨(R u102 Z1960 102),Z6110,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2790,Z6860,Z2790,Z2790⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3794,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R (R Z5316 u22 22) u86 86),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u42 Z2155 42),Z6280,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u90 Z3009 90),Z7032,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R Z615 u108 108),Z4146,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1482,Z5615,Z1482,Z1482⟩,⟨Z2377,Z6562,Z2377,Z2377⟩,⟨Z3197,(R Z7178 u82 82),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3357,Z7466,(R u1 Z37 1)⟩,⟨(R u15 Z768 15),(R (R Z4752 u22 22) u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1817,Z5994,Z1817,Z1817⟩,⟨Z2647,(R Z6760 u82 82),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z227 65),Z3616,Z7722,(R u65 Z227 65)⟩,⟨Z1141,Z5031,Z1141,Z1141⟩,⟨(R u104 Z2007 104),Z6148,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z2850 127),Z6891,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z449 65),Z3847,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1367,(R (R Z5353 u22 22) u86 86),Z1367,Z1367⟩,⟨(R u44 (R u42 Z2245 42) 44),Z6346,(R u44 (R u42 Z2245 42) 44),(R u44 (R u42 Z2245 42) 44)⟩,⟨(R u127 Z3062 127),Z7066,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4275 u22 22) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1526 u22 22) u26 26),Z5694,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6596,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3224,(R Z7238 u82 82),Z3224,Z3224⟩⟩⟩,⟨⟨⟨Z88,Z3446,Z7596,Z88⟩,⟨(R u49 (R u1 Z831 1) 49),Z4836,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z1851 104),Z6031,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u84 Z2691 84),Z6814,(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨(R u102 Z277 102),Z3663,Z7757,(R u102 Z277 102)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z5078 u22 22) u86 86),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u104 Z2073 104),(R Z6190 u82 82),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u104 Z2899 104),Z6931,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u15 Z513 15),Z3885,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R Z1420 u20 20) u26 26),(R (R Z5377 u22 22) u86 86),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u44 Z2261 44),Z6455,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3112,Z7120,Z3112,Z3112⟩⟩,⟨⟨Z696,Z4428,Z696,Z696⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5748,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2526 113),Z6660,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3249 127),(R Z7290 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨Z139,Z3496,Z7643,Z139⟩,⟨(R u84 Z949 84),(R (R Z4941 u22 22) u86 86),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u102 Z1900 102),Z6079,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2738 113),Z6836,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3746,Z7815,(R u79 Z343 79)⟩,⟨(R u90 Z1267 90),Z5144,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u44 (R u42 Z2139 42) 44),(R Z6228 u82 82),(R u44 (R u42 Z2139 42) 44),(R u44 (R u42 Z2139 42) 44)⟩,⟨(R u113 Z2952 113),Z6991,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z565,(R (R Z4060 u22 22) u86 86),Z565,Z565⟩,⟨(R u90 Z1436 90),(R (R Z5412 u22 22) u86 86),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2344,Z6530,Z2344,Z2344⟩,⟨(R u127 Z3153 127),Z7148,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z722,Z4574,Z722,Z722⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5785,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2543 49),Z6707,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3266 63),Z7352,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3317,Z7434,(R u65 Z22 65)⟩,⟨(R u79 Z754 79),Z4720,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1789,Z5958,Z1789,Z1789⟩,⟨(R u49 Z2607 49),Z6738,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u84 Z187 84),Z3582,Z7694,(R u84 Z187 84)⟩,⟨(R Z1046 u22 22),Z5006,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6126,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨Z2806,Z6871,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z408 1),Z3811,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1344,(R (R Z5323 u22 22) u86 86),Z1344,Z1344⟩,⟨(R u44 Z2197 44),Z6288,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u63 Z3024 63),Z7036,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4178,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1495,Z5639,Z1495,Z1495⟩,⟨Z2384,Z6567,Z2384,Z2384⟩,⟨Z3208,(R Z7194 u82 82),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3375,Z7488,(R u1 Z41 1)⟩,⟨(R u79 Z788 79),(R (R Z4786 u22 22) u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1822,Z6006,Z1822,Z1822⟩,⟨(R Z2669 u20 20),Z6769,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u65 Z238 65),Z3620,Z7730,(R u65 Z238 65)⟩,⟨(R Z1154 u24 24),Z5043,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 (R u102 Z2057 102) 104),Z6158,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨Z2860,Z6898,Z2860,Z2860⟩⟩,⟨⟨(R u42 Z466 42),Z3861,(R u42 Z466 42),(R u42 Z466 42)⟩,⟨Z1389,(R (R Z5360 u22 22) u86 86),Z1389,Z1389⟩,⟨(R u44 Z2249 44),Z6415,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u44 Z3079 44),Z7079,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨Z676,(R (R Z4292 u22 22) u86 86),Z676,Z676⟩,⟨(R u90 Z1532 90),Z5707,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u44 Z2466 44),Z6608,(R u44 Z2466 44),(R u44 Z2466 44)⟩,⟨Z3228,(R Z7246 u82 82),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3456,Z7622,(R u1 Z92 1)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z4866,(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z1860,Z6042,Z1860,Z1860⟩,⟨Z2700,Z6818,Z2700,Z2700⟩⟩,⟨⟨(R u102 Z291 102),Z3670,Z7766,(R u102 Z291 102)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5084 u22 22) u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2099,(R Z6196 u82 82),Z2099,Z2099⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6961,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z3986 u22 22) u86 86),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u90 Z1424 90),(R (R Z5381 u22 22) u86 86),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2300,Z6482,Z2300,Z2300⟩,⟨(R Z3121 u108 108),Z7126,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z705,Z4470,Z705,Z705⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5762,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2530 113),Z6668,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3253 127),Z7299,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z159,Z3506,Z7649,Z159⟩,⟨Z969,(R (R Z4947 u22 22) u86 86),Z969,Z969⟩,⟨(R u102 Z1907 102),Z6088,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u113 Z2745 113),Z6840,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z353,Z3758,Z7840,Z353⟩,⟨(R u90 Z1317 90),Z5153,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u42 Z2143 42),Z6242,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u113 Z2958 113),Z6997,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u44 Z580 44),Z4084,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u84 Z1440 84),(R (R Z5416 u22 22) u86 86),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u42 Z2349 42),Z6538,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u127 Z3164 127),Z7159,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4628,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5828,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2547 49),Z6712,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3270 63),Z7358,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3321,Z7445,(R u65 Z26 65)⟩,⟨(R u15 Z760 15),Z4733,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1799,Z5966,Z1799,Z1799⟩,⟨(R u113 Z2622 113),Z6745,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3591,Z7701,(R u1 Z199 1)⟩,⟨Z1065,Z5010,Z1065,Z1065⟩,⟨(R u102 Z1968 102),Z6132,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 Z2815 63),Z6880,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z423 1),Z3823,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1355,(R (R Z5341 u22 22) u86 86),Z1355,Z1355⟩,⟨Z2235,Z6310,Z2235,Z2235⟩,⟨(R u63 Z3037 63),(R Z7047 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z643,(R (R Z4262 u22 22) u86 86),Z643,Z643⟩,⟨Z1500,Z5655,Z1500,Z1500⟩,⟨(R u102 Z2394 102),Z6580,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3214,(R Z7227 u82 82),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3393,Z7582,(R u1 Z45 1)⟩,⟨(R u79 Z792 79),(R (R Z4791 u22 22) u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u44 Z1832 44),Z6016,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2673 u20 20),Z6783,(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨Z249,Z3639,Z7738,Z249⟩,⟨(R u88 Z1161 88),Z5048,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u104 Z2061 104),Z6163,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6906 u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u90 Z488 90),Z3874,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1394,(R (R Z5365 u22 22) u86 86),Z1394,Z1394⟩,⟨(R u44 (R u42 Z2253 42) 44),Z6438,(R u44 (R u42 Z2253 42) 44),(R u44 (R u42 Z2253 42) 44)⟩,⟨(R u44 Z3085 44),Z7107,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z683,(R (R Z4300 u22 22) u86 86),Z683,Z683⟩,⟨(R u90 Z1539 90),Z5716,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2509 49),Z6618,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3235 63),(R Z7253 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3464,Z7631,(R u65 Z116 65)⟩,⟨(R (R Z889 u22 22) u26 26),Z4909,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1885,Z6062,Z1885,Z1885⟩,⟨(R u49 Z2713 49),Z6825,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3688,Z7783,(R u15 Z309 15)⟩,⟨Z1254,Z5116,Z1254,Z1254⟩,⟨Z2122,(R Z6203 u82 82),Z2122,Z2122⟩,⟨(R u49 Z2921 49),Z6978,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z544 79),Z4012,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u84 Z1428 84),(R (R Z5396 u22 22) u86 86),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2319,Z6495,Z2319,Z2319⟩,⟨(R u63 Z3125 63),Z7133,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z714,Z4538,Z714,Z714⟩,⟨Z1629,Z5774,Z1629,Z1629⟩,⟨(R u113 Z2534 113),Z6692,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3257 127),Z7332,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3536,Z7663,(R Z166 u20 20)⟩,⟨(R u84 Z1004 84),(R (R Z4951 u22 22) u86 86),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6095,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2764,Z6846,Z2764,Z2764⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3763,Z7850,(R (R Z378 u24 24) u40 40)⟩,⟨(R u90 Z1324 90),Z5171,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u44 (R u42 Z2147 42) 44),Z6254,(R u44 (R u42 Z2147 42) 44),(R u44 (R u42 Z2147 42) 44)⟩,⟨(R u42 Z2977 42),Z7001,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨Z586,Z4104,Z586,Z586⟩,⟨Z1465,Z5598,Z1465,Z1465⟩,⟨(R u42 Z2355 42),Z6547,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3182,Z7167,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z742 79),Z4644,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1735 u38 38),Z5858,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2551 49),Z6720,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3274 63),Z7376,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33544 ok33544)
