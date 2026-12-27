import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s30760 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3547567) (lf 990883183660941348) (lf 90117)) (node (lf 1564833) (lf 1008923970718318608) (lf 1564833) (lf 1564833)) (node (lf 860231) (lf 9298167932724164952142) (lf 860231) (lf 860231)) (node (lf 1941709) (lf 1044942878508122180) (lf 1941709) (lf 1941709))) (node (node (lf 83572078723204) (lf 3219847) (lf 9002839861568947552294) (lf 83572078723204)) (node (lf 58827831894059) (lf 112160655343644) (lf 58827831894059) (lf 58827831894059)) (node (lf 1810643) (lf 122604942032908) (lf 1810643) (lf 1810643)) (node (lf 7986798679) (lf 5460866824533992112136) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403094675) (lf 138549404860456) (lf 9003056044246666379320) (lf 10403094675)) (node (lf 134152768102578) (lf 1135007169977434152) (lf 134152768102578) (lf 134152768102578)) (node (lf 123709890977997) (lf 1098959680724262932) (lf 123709890977997) (lf 123709890977997)) (node (lf 114852675792886373586534460) (lf 9002839845076273135624) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 101715094446217) (lf 810731499300257808) (lf 101715094446217) (lf 101715094446217)) (node (lf 94905178124558541550600218) (lf 837769590544482358) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852564517) (lf 1004423674591936554) (lf 7852564517) (lf 7852564517)) (node (lf 3408145) (lf 8707908114877520871436) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1335435) (lf 3342675) (lf 990893079265738788) (lf 1335435)) (node (lf 4362346521) (lf 810731499300388888) (lf 4362346521) (lf 4362346521)) (node (lf 129207314784459) (lf 860264503768612872) (lf 129207314784459) (lf 129207314784459)) (node (lf 2105581) (lf 1044943972181205062) (lf 2105581) (lf 2105581))) (node (node (lf 10403029131) (lf 13691543619) (lf 8560280133385698639910) (lf 10403029131)) (node (lf 11142328850567594819598) (lf 6863008536317934354460) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14832672917) (lf 945860934504169484) (lf 14832672917) (lf 14832672917)) (node (lf 66528306077753) (lf 666607515668217864) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10182836931263069331460) (lf 837769597188259894) (lf 1098999263142838332) (lf 10182836931263069331460)) (node (lf 101717107957927) (lf 963883575726948392) (lf 101717107957927) (lf 101717107957927)) (node (lf 16980353181) (lf 108858027065380) (lf 16980353181) (lf 16980353181)) (node (lf 974943) (lf 8560181037701221892104) (lf 974943) (lf 974943))) (node (node (lf 12550627475) (lf 1134992876326060048) (lf 12550627475) (lf 12550627475)) (node (lf 68723839311925) (lf 927843783054721082) (lf 68723839311925) (lf 68723839311925)) (node (lf 15638257863) (lf 1004423675128807474) (lf 15638257863) (lf 15638257863)) (node (lf 3440925) (lf 9002758786880050085908) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9463472261) (lf 3318163) (lf 990900775847247908) (lf 9463472261)) (node (lf 1466531) (lf 918834389742698520) (lf 1466531) (lf 1466531)) (node (lf 130305886822541) (lf 1004400582565707784) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846315699) (lf 1062972121162809418) (lf 16846315699) (lf 16846315699))) (node (node (lf 13758472331) (lf 89620398587928) (lf 9002839868166017318962) (lf 13758472331)) (node (lf 133603213631667) (lf 981896879422521372) (lf 133603213631667) (lf 133603213631667)) (node (lf 16711868569) (lf 122605478903828) (lf 16711868569) (lf 16711868569)) (node (lf 141303956185273) (lf 909801896485879816) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6641530511650192507012) (lf 113260637044800) (lf 9003056051943247773766) (lf 6641530511650192507012)) (node (lf 35737953558553) (lf 6863008549512073887796) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101304993) (lf 134148203995172) (lf 15101304993) (lf 15101304993)) (node (lf 1827007) (lf 9003074032256896827400) (lf 1827007) (lf 1827007))) (node (node (lf 51131384569877) (lf 112162266054672) (lf 51131384569877) (lf 51131384569877)) (node (lf 96718788228421268288241696) (lf 138552156323904) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7449976939) (lf 1004418177973239864) (lf 7449976939) (lf 7449976939)) (node (lf 3424553) (lf 8117396136133673811988) (lf 3424553) (lf 3424553)))) (node (node (node (lf 10134560903) (lf 3309933) (lf 8117333095634495160358) (lf 10134560903)) (node (lf 126455045701766) (lf 1135019266484961304) (lf 126455045701766) (lf 126455045701766)) (node (lf 794703) (lf 990896930509520904) (lf 794703) (lf 794703)) (node (lf 139104933028069) (lf 1044956066809110620) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13892706439) (lf 112161126055964) (lf 1062950674377441336) (lf 13892706439)) (node (lf 64324987412501) (lf 4295344168) (lf 64324987412501) (lf 64324987412501)) (node (lf 138003407790235) (lf 909808494965243924) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846250171) (lf 7305676339897124077576) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429905047) (lf 136353133387896) (lf 9003074085033454960744) (lf 14429905047)) (node (lf 101717107974297) (lf 1135006070465888308) (lf 101717107974297) (lf 101717107974297)) (node (lf 1892547) (lf 1004418176765280294) (lf 1892547) (lf 1892547)) (node (lf 3187075) (lf 8117315066942334484492) (lf 3187075) (lf 3187075))) (node (node (lf 990879889489084564) (lf 117653516058640) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1026932878448541828) (lf 981902380201885782) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15772246187) (lf 127556167467068) (lf 15772246187) (lf 15772246187)) (node (lf 3424567) (lf 8117477200926966628372) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 155659) (lf 3293509) (lf 828755793682972708) (lf 155659)) (node (lf 1564827) (lf 1135026961187029008) (lf 1564827) (lf 1564827)) (node (lf 565257) (lf 9298140915524447191126) (lf 565257) (lf 565257)) (node (lf 7449927727) (lf 1062957271447494724) (lf 7449927727) (lf 7449927727))) (node (node (lf 10201669766) (lf 3441021) (lf 1044926379994873894) (lf 10201669766)) (node (lf 10994736881380117200906) (lf 1008892084880736284) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14832787653) (lf 860285394758287372) (lf 14832787653) (lf 14832787653)) (node (lf 16712130791) (lf 630578718649188360) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161207443) (lf 10939269166) (lf 990899676335603772) (lf 14161207443)) (node (lf 134152768102548) (lf 1135009369000722472) (lf 134152768102548) (lf 134152768102548)) (node (lf 16980353243) (lf 105014769303588) (lf 16980353243) (lf 16980353243)) (node (lf 141304224719069) (lf 990866690986704904) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12416458905) (lf 1008889885857349648) (lf 12416458905) (lf 12416458905)) (node (lf 855786745484361882) (lf 112162400370742) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15638241477) (lf 1062942977796333610) (lf 15638241477) (lf 15638241477)) (node (lf 3178773) (lf 828743699055018004) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7158066364012550996100) (lf 3490135) (lf 107756703416356) (lf 7158066364012550996100)) (node (lf 6510092321) (lf 112160386908184) (lf 6510092321) (lf 6510092321)) (node (lf 8043708269824413548682) (lf 860268901815189512) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8255348851) (lf 1098987168514957382) (lf 8255348851) (lf 8255348851))) (node (node (lf 13624270987) (lf 10939072528) (lf 801734196187250730) (lf 13624270987)) (node (lf 32439284424723) (lf 918836589034422300) (lf 32439284424723) (lf 32439284424723)) (node (lf 1761367) (lf 990896930777956364) (lf 1761367) (lf 1761367)) (node (lf 13872528070710259417144) (lf 7748299118475156291592) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10537312403) (lf 1008906383028650038) (lf 8560181070686570725444) (lf 10537312403)) (node (lf 100617327796375) (lf 1135024762163740712) (lf 100617327796375) (lf 100617327796375)) (node (lf 794719) (lf 115461539381284) (lf 794719) (lf 794719)) (node (lf 2105583) (lf 8117477194329896861704) (lf 2105583) (lf 2105583))) (node (node (lf 14698373275) (lf 4295294992) (lf 14698373275) (lf 14698373275)) (node (lf 11658900736126696767540) (lf 1008918479200059450) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 16577781959) (lf 1062972119552196658) (lf 16577781959) (lf 16577781959)) (node (lf 3359007) (lf 9002776801278559600660) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221601413) (lf 3490145) (lf 1044950569250865188) (lf 13221601413)) (node (lf 88255274414891845003001860) (lf 918836588765986840) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1062962225558880396) (lf 122604673794056) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 68727597867061) (lf 990907373118521426) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13758603405) (lf 112161126023192) (lf 1098976173398392882) (lf 13758603405)) (node (lf 8929061900174174208146) (lf 8043708243428550230044) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16711950489) (lf 860285395295158292) (lf 16711950489) (lf 16711950489)) (node (lf 2056315) (lf 1062924286098178056) (lf 2056315) (lf 2056315))) (node (node (lf 3691175955) (lf 119857706909760) (lf 9002956974950468698186) (lf 3691175955)) (node (lf 66524279136281) (lf 9150404814656219037748) (lf 66524279136281) (lf 66524279136281)) (node (lf 942181) (lf 1004400584578973734) (lf 942181) (lf 942181)) (node (lf 8658067553) (lf 7231790286609372577804) (lf 8658067553) (lf 8658067553))) (node (node (lf 85837127663781805736280084) (lf 1135006070465789968) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 581699) (lf 1135020364117164096) (lf 581699) (lf 581699)) (node (lf 7449960491) (lf 1044957721445335096) (lf 7449960491) (lf 7449960491)) (node (lf 3309867) (lf 882786895388966932) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13355835527) (lf 3178869) (lf 801731997163995174) (lf 13355835527)) (node (lf 22542605918217) (lf 9298086838244058185752) (lf 22542605918217) (lf 22542605918217)) (node (lf 184724396556304) (lf 1044909887320743944) (lf 184724396556304) (lf 184724396556304)) (node (lf 136905641205941) (lf 1062972122370768988) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10035172900632860393480) (lf 981874339434151964) (lf 8560172056890246201400) (lf 10035172900632860393480)) (node (lf 31339638464533) (lf 112162266054696) (lf 31339638464533) (lf 31339638464533)) (node (lf 9224371956933029609626) (lf 1004418175557320724) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727732084845) (lf 9002776794681489833992) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 84626873552489231146975240) (lf 1135020366734786638) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 101717040857240) (lf 1117004869854494772) (lf 101717040857240) (lf 101717040857240)) (node (lf 1990819) (lf 1044957720237375526) (lf 1990819) (lf 1990819)) (node (lf 3285391) (lf 7305739392490930634764) (lf 3285391) (lf 3285391))) (node (node (lf 270363) (lf 113263388508176) (lf 270363) (lf 270363)) (node (lf 56630687883271) (lf 1008926176989413466) (lf 56630687883271) (lf 56630687883271)) (node (lf 1639378441399517284) (lf 891820491177246788) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3391803) (lf 8560280123490093989908) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204357) (lf 3260747) (lf 97860561813540) (lf 1204357)) (node (lf 1826967) (lf 6862891440528599253016) (lf 1826967) (lf 1826967)) (node (lf 12175328519692063694914) (lf 9298276025712291807322) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1958095) (lf 1099000917779185732) (lf 1958095) (lf 1958095))) (node (node (lf 1812045835) (lf 3408255) (lf 8707745999584586399782) (lf 1812045835)) (node (lf 15906201741) (lf 6715425576528734748700) (lf 15906201741) (lf 15906201741)) (node (lf 16443400341) (lf 105012756185100) (lf 16443400341) (lf 16443400341)) (node (lf 16577880247) (lf 8559919828922833928200) (lf 16577880247) (lf 16577880247))) (node (node (lf 7748434236364146507923) (lf 119857706909742) (lf 990900775847247932) (lf 7748434236364146507923)) (node (lf 31339772698647) (lf 123151745286184) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101305037) (lf 105015708942372) (lf 15101305037) (lf 15101305037)) (node (lf 1153060609606975708) (lf 7305793433487435923464) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 3959660571) (lf 810733698323546128) (lf 3959660571) (lf 3959660571)) (node (lf 9224227823600260169882) (lf 1008918478931623990) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1099008067021611204) (lf 1004403883919212594) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3326229) (lf 990873288056274964) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2483101701) (lf 3440987) (lf 127550328635428) (lf 2483101701)) (node (lf 123156108116120) (lf 1134990677302902808) (lf 123156108116120) (lf 123156108116120)) (node (lf 121509793849541) (lf 105012487553032) (lf 121509793849541) (lf 121509793849541)) (node (lf 7718199347) (lf 1004418179181199434) (lf 7718199347) (lf 7718199347))) (node (node (lf 1155085) (lf 10939269136) (lf 882798990016872490) (lf 1155085)) (node (lf 92487031301390908245950482) (lf 112160655540252) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16577650887) (lf 1044957718492545036) (lf 16577650887) (lf 16577650887)) (node (lf 136905775456441) (lf 9002677715489687502856) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10537345173) (lf 112162669617210) (lf 8707908145663846449220) (lf 10537345173)) (node (lf 9076653869361651826838) (lf 1117015860944044072) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843423) (lf 120952655151140) (lf 1843423) (lf 1843423)) (node (lf 2056431) (lf 8560235080896750436360) (lf 2056431) (lf 2056431))) (node (node (lf 33537051025429) (lf 123151745089552) (lf 33537051025429) (lf 33537051025429)) (node (lf 516155) (lf 8265123232001670463546) (lf 516155) (lf 516155)) (node (lf 1908841) (lf 122607895019576) (lf 1908841) (lf 1908841)) (node (lf 3522847) (lf 8117369114535909539860) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1006706695) (lf 3228003) (lf 1098999263142838308) (lf 1006706695)) (node (lf 30239724199943) (lf 1008889885857677336) (lf 30239724199943) (lf 30239724199943)) (node (lf 131405532717255) (lf 891817738707189768) (lf 131405532717255) (lf 131405532717255)) (node (lf 13724936101522781798452) (lf 1044957723190165586) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 3154255887) (lf 1008913529116033048) (lf 9002956961756329164850) (lf 3154255887)) (node (lf 31339638579237) (lf 8265105201110486532124) (lf 31339638579237) (lf 31339638579237)) (node (lf 50033349713947) (lf 105013293056020) (lf 50033349713947) (lf 50033349713947)) (node (lf 8255135803) (lf 747672308961034248) (lf 8255135803) (lf 8255135803))) (node (node (lf 10268893331) (lf 136350381572160) (lf 8707854110164899299410) (lf 10268893331)) (node (lf 31339638497305) (lf 8264979113515059462196) (lf 31339638497305) (lf 31339638497305)) (node (lf 106994141370981130044981282) (lf 122606687060006) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8657838145) (lf 9002677717688710758412) (lf 8657838145) (lf 8657838145))) (node (node (lf 86322065875085) (lf 1116992771199516688) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630403) (lf 1117015860944044096) (lf 1630403) (lf 1630403)) (node (lf 16040960235) (lf 1099000916973879352) (lf 16040960235) (lf 16040960235)) (node (lf 3506479) (lf 990873288056471572) (lf 3506479) (lf 3506479)))) (node (node (node (lf 7305658333200028598407) (lf 3342709) (lf 8707664934791293583398) (lf 7305658333200028598407)) (node (lf 57727112241161) (lf 9150566928849641881624) (lf 57727112241161) (lf 57727112241161)) (node (lf 12470404365078690807826) (lf 1062972116733624328) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16980549813) (lf 1062977062656868447) (lf 16980549813) (lf 16980549813))) (node (node (lf 3422724115) (lf 10939121704) (lf 8560181064089500958776) (lf 3422724115)) (node (lf 64325524299813) (lf 1008905279020367912) (lf 64325524299813) (lf 64325524299813)) (node (lf 53332555816989) (lf 1004423673115541524) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727329366109) (lf 828737102253850632) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10330428900450345598984) (lf 1008926174237950042) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 136351858475160) (lf 9150512901047276126260) (lf 136351858475160) (lf 136351858475160)) (node (lf 7315726437) (lf 1099000915765919782) (lf 7315726437) (lf 7315726437)) (node (lf 3408135) (lf 1098955282677465100) (lf 3408135) (lf 3408135))) (node (node (lf 221207) (lf 136353133035536) (lf 221207) (lf 221207)) (node (lf 1035945575865442498) (lf 1135043459230433400) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 200119438647396) (lf 909834883244310596) (lf 200119438647396) (lf 200119438647396)) (node (lf 3277117) (lf 9003074038853966594068) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1204359) (lf 3195219) (lf 1098976173398310948) (lf 1204359)) (node (lf 2214830097) (lf 8043483061248158040088) (lf 2214830097) (lf 2214830097)) (node (lf 99740291233317385788735498) (lf 107764958093380) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1958125) (lf 1004418178912763974) (lf 1958125) (lf 1958125))) (node (node (lf 5033287691) (lf 3539327) (lf 8117477210822571278374) (lf 5033287691)) (node (lf 61026049810471) (lf 8043591149838238384156) (lf 61026049810471) (lf 61026049810471)) (node (lf 2007237) (lf 1004410478438940684) (lf 2007237) (lf 2007237)) (node (lf 9150697582724241866934) (lf 6124985639985762959368) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10182728842672787832836) (lf 98966985769012) (lf 1062964968028782652) (lf 10182728842672787832836)) (node (lf 65424633258007) (lf 117661435084840) (lf 65424633258007) (lf 65424633258007)) (node (lf 123709890863261) (lf 107764957872164) (lf 123709890863261) (lf 123709890863261)) (node (lf 1056887) (lf 9002893888271801679880) (lf 1056887) (lf 1056887))) (node (node (lf 10537361555) (lf 927827290380009488) (lf 10537361555) (lf 10537361555)) (node (lf 33539064504349) (lf 8265105215404137693238) (lf 33539064504349) (lf 33539064504349)) (node (lf 7986798663) (lf 1004411580500721714) (lf 7986798663) (lf 7986798663)) (node (lf 3473689) (lf 6789149498030877360148) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4630618117) (lf 3244381) (lf 1044942872669356068) (lf 4630618117)) (node (lf 352291) (lf 8264952076524132401176) (lf 352291) (lf 352291)) (node (lf 121509793849485) (lf 1004393985495842824) (lf 121509793849485) (lf 121509793849485)) (node (lf 16443662515) (lf 1044946177043005514) (lf 16443662515) (lf 16443662515))) (node (node (lf 1206980094371930122) (lf 138549404860432) (lf 8560172049193664806954) (lf 1206980094371930122)) (node (lf 133602945179827) (lf 1116978477548437532) (lf 133602945179827) (lf 133602945179827)) (node (lf 2040023) (lf 1098955282677751820) (lf 2040023) (lf 2040023)) (node (lf 16712114409) (lf 828737101985251336) (lf 16712114409) (lf 16712114409))) (node (node (lf 99516339626117) (lf 1116994973108994106) (lf 8560235114981610897478) (lf 99516339626117)) (node (lf 31339772813353) (lf 1135006070465789998) (lf 31339772813353) (lf 31339772813353)) (node (lf 1843297) (lf 129755190755364) (lf 1843297) (lf 1843297)) (node (lf 2023647) (lf 8707854069482969071624) (lf 2023647) (lf 2023647))) (node (node (lf 33537319477269) (lf 113254932529168) (lf 33537319477269) (lf 33537319477269)) (node (lf 1564855) (lf 117661435084864) (lf 1564855) (lf 1564855)) (node (lf 16712016103) (lf 891817741928415288) (lf 16712016103) (lf 16712016103)) (node (lf 3309861) (lf 7231952420594004721684) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764852231) (lf 3342697) (lf 6789167522324991524902) (lf 4764852231)) (node (lf 88859811084653856798556166) (lf 963882480644571160) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 999912930287337614) (lf 945860934235734024) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 136905641320629) (lf 1098993770618060882) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 3154239495) (lf 819744752848519196) (lf 882806686598266936) (lf 3154239495)) (node (lf 33538661834773) (lf 9150593952646429409308) (lf 33538661834773) (lf 33538661834773)) (node (lf 138003542139083) (lf 1004410478975811604) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980598971) (lf 9002758780282980319240) (lf 16980598971) (lf 16980598971))) (node (node (lf 12282159251) (lf 117661435715670) (lf 9003074072938827055186) (lf 12282159251)) (node (lf 66524816023593) (lf 927840484519837748) (lf 66524816023593) (lf 66524816023593)) (node (lf 1876163) (lf 1004411579695415334) (lf 1876163) (lf 1876163)) (node (lf 2105593) (lf 990868890009763852) (lf 2105593) (lf 2105593))) (node (node (lf 121506840682645) (lf 1116994970222805008) (lf 121506840682645) (lf 121506840682645)) (node (lf 1459221259480481796) (lf 981897982155374670) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040943819) (lf 122608834625596) (lf 16040943819) (lf 16040943819)) (node (lf 3277107) (lf 8560172037099036901396) (lf 3277107) (lf 3277107)))) (node (node (node (lf 22541666230281) (lf 3449251) (lf 7305739406784581795878) (lf 22541666230281)) (node (lf 57728185999369) (lf 810733698323644444) (lf 57728185999369) (lf 57728185999369)) (node (lf 14430134419) (lf 860268902083624972) (lf 14430134419) (lf 14430134419)) (node (lf 8121147495) (lf 1099005867393450088) (lf 8121147495) (lf 8121147495))) (node (node (lf 5570256915) (lf 13691543592) (lf 8560280143281303289912) (lf 5570256915)) (node (lf 134702591025331) (lf 100059853537320) (lf 134702591025331) (lf 134702591025331)) (node (lf 1567305453124927516) (lf 1062954525352886292) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 114852675792889672658419804) (lf 7748461248061741924360) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10268893321) (lf 1135030262339436640) (lf 10268893321) (lf 10268893321)) (node (lf 32439015923739) (lf 9150566944242804670516) (lf 32439015923739) (lf 32439015923739)) (node (lf 7852630117) (lf 882810541734133802) (lf 7852630117) (lf 7852630117)) (node (lf 3260685) (lf 8707809035685718540300) (lf 3260685) (lf 3260685))) (node (node (lf 86441664369572614215221262) (lf 1008919572671741968) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8486466157489704943750) (lf 8265123242996786741326) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16980484331) (lf 1004418178778546244) (lf 16980484331) (lf 16980484331)) (node (lf 3440961) (lf 91263491948580) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 155653) (lf 3178821) (lf 1044926379994693668) (lf 155653)) (node (lf 1826977) (lf 1117010363385823248) (lf 1826977) (lf 1826977)) (node (lf 581641) (lf 9298276019115222040654) (lf 581641) (lf 581641)) (node (lf 16980484325) (lf 1044942872669577284) (lf 16980484325) (lf 16980484325))) (node (node (lf 83572078723204) (lf 3375485) (lf 882796790993616934) (lf 83572078723204)) (node (lf 10994520702000933650442) (lf 927827290380107804) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1728709) (lf 860278797688422412) (lf 1728709) (lf 1728709)) (node (lf 7986798647) (lf 630578717038575624) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013707411) (lf 98966985670702) (lf 9003074058645175894072) (lf 12013707411)) (node (lf 1098979476296319124) (lf 102258876825640) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 139103322218715) (lf 1099000914557960212) (lf 139103322218715) (lf 139103322218715)) (node (lf 139105067245805) (lf 882780298319200264) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10268876937) (lf 83567178874896) (lf 10268876937) (lf 10268876937)) (node (lf 102816351084699) (lf 918836590779252790) (lf 102816351084699) (lf 102816351084699)) (node (lf 6778560549) (lf 1044940128319766570) (lf 6778560549) (lf 6778560549)) (node (lf 3457297) (lf 9003056020057410568204) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1597579) (lf 3359063) (lf 1044936275599491108) (lf 1597579)) (node (lf 6509830169) (lf 819738698689347608) (lf 6509830169) (lf 6509830169)) (node (lf 129207314800843) (lf 630578720997998600) (lf 129207314800843) (lf 129207314800843)) (node (lf 2105577) (lf 1044957722384859206) (lf 2105577) (lf 2105577))) (node (node (lf 11476770955) (lf 123156241842243) (lf 8707854085975643488294) (lf 11476770955)) (node (lf 1466419) (lf 819740898383806492) (lf 1466419) (lf 1466419)) (node (lf 16443482261) (lf 945832893937762316) (lf 16443482261) (lf 16443482261)) (node (lf 113643749955258445950943288) (lf 7231790284410349322248) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 86321931657363) (lf 100066497396790) (lf 1062977062656868412) (lf 86321931657363)) (node (lf 101717107957911) (lf 1008919572671741992) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103053652125) (lf 122608834625572) (lf 139103053652125) (lf 139103053652125)) (node (lf 115457138689183988937637950) (lf 8707754990291166740488) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698111123) (lf 98959536488464) (lf 14698111123) (lf 14698111123)) (node (lf 68723839311901) (lf 1008908577555349562) (lf 68723839311901) (lf 68723839311901)) (node (lf 15638257831) (lf 1044940128856637490) (lf 15638257831) (lf 15638257831)) (node (lf 3473693) (lf 765693304540315668) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10000343173) (lf 3375457) (lf 1044943972181000228) (lf 10000343173)) (node (lf 10773132748219717271556) (lf 9150404799263056248856) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 130306960629901) (lf 860288693024784392) (lf 130306960629901) (lf 130306960629901)) (node (lf 16309182643) (lf 1098989367538212938) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537246853) (lf 837759151089598488) (lf 990889780730888242) (lf 10537246853)) (node (lf 6863008549520194945170) (lf 1008918477186793500) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 2040033) (lf 860278798225293332) (lf 2040033) (lf 2040033)) (node (lf 17249018041) (lf 945830694041714696) (lf 17249018041) (lf 17249018041))) (node (node (lf 1237015) (lf 113262784528448) (lf 9003074066341757288518) (lf 1237015)) (node (lf 66524816023607) (lf 819754092523339828) (lf 66524816023607) (lf 66524816023607)) (node (lf 1153045214564941984) (lf 134155384815652) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9445859000902036996286) (lf 666609713080860684) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 51131384569869) (lf 927840484519739408) (lf 51131384569869) (lf 51131384569869)) (node (lf 11806492703664705601568) (lf 963883575726948416) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7315742795) (lf 990893079467360312) (lf 7315742795) (lf 7315742795)) (node (lf 3162411) (lf 8560117993903508357140) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11208302727) (lf 3342701) (lf 8560054953404329705510) (lf 11208302727)) (node (lf 1035927981061849222) (lf 7896134288639582126104) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 647185) (lf 990866691188293640) (lf 647185) (lf 647185)) (node (lf 16980582645) (lf 1044957723861254236) (lf 16980582645) (lf 16980582645))) (node (node (lf 113259295359110) (lf 927831143905607708) (lf 1098979471933276216) (lf 113259295359110)) (node (lf 33538930286629) (lf 819754091852234792) (lf 33538930286629) (lf 33538930286629)) (node (lf 9224371956933029675210) (lf 1004413777510744084) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846119099) (lf 8117333079141820743688) (lf 16846119099) (lf 16846119099))) (node (node (lf 1253401) (lf 138552156643452) (lf 1253401) (lf 1253401)) (node (lf 136901614297269) (lf 963882482523619380) (lf 136901614297269) (lf 136901614297269)) (node (lf 1892515) (lf 990896932522786854) (lf 1892515) (lf 1892515)) (node (lf 3227907) (lf 9002812825677532119052) (lf 3227907) (lf 3227907))) (node (node (lf 990879889489084556) (lf 123151745286160) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1630279) (lf 1008923977966157910) (lf 1630279) (lf 1630279)) (node (lf 9224444023324234301610) (lf 127558314950716) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3506487) (lf 8560199058696801173524) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342661) (lf 93462515236900) (lf 77978150488493595035746308)) (node (lf 1826971) (lf 1117015860944044048) (lf 1826971) (lf 1826971)) (node (lf 7046995977) (lf 9298167937122211463254) (lf 7046995977) (lf 7046995977)) (node (lf 7449731119) (lf 1062972120760156228) (lf 7449731119) (lf 7449731119))) (node (node (lf 10201669764) (lf 3506557) (lf 1062940778772791334) (lf 10201669764)) (node (lf 1053944578863022218) (lf 1116978477548240924) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16443482323) (lf 1004400582834143244) (lf 16443482323) (lf 16443482323)) (node (lf 16712130775) (lf 7231754255613330292744) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013756563) (lf 13086752814) (lf 1044942872669356092) (lf 12013756563)) (node (lf 1499191) (lf 13690732584) (lf 1499191) (lf 1499191)) (node (lf 14832853149) (lf 122606955348004) (lf 14832853149) (lf 14832853149)) (node (lf 139104664527069) (lf 1044909887320457224) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12416393353) (lf 1116976278524854288) (lf 12416393353) (lf 12416393353)) (node (lf 1126004372998078634) (lf 1008906378532094006) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16443613413) (lf 1098983323848310826) (lf 16443613413) (lf 16443613413)) (node (lf 3227925) (lf 81367887282196) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1089541) (lf 3539287) (lf 111055640952868) (lf 1089541)) (node (lf 10805813401) (lf 981868287690604568) (lf 10805813401) (lf 10805813401)) (node (lf 8634004080183119200394) (lf 666607518017028104) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7852679251) (lf 1099000917913403462) (lf 7852679251) (lf 7852679251))) (node (node (lf 11476885643) (lf 13086556176) (lf 9002812842170206535722) (lf 11476885643)) (node (lf 63225878470707) (lf 8264979100320919928860) (lf 63225878470707) (lf 63225878470707)) (node (lf 12618104422856248672278) (lf 990868890211549196) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13872528070710125199416) (lf 8117233999950018412552) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12147925139) (lf 1135007172595253302) (lf 8707755023276515573828) (lf 12147925139)) (node (lf 7010591510958326464662) (lf 1008926169741606952) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778331) (lf 115455096930340) (lf 778331) (lf 778331)) (node (lf 2105567) (lf 8560199052099731406856) (lf 2105567) (lf 2105567))) (node (node (lf 8043618171440365453450) (lf 13690535952) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11658900734477227950108) (lf 1117004870257147962) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 16577781927) (lf 1098983324385181746) (lf 16577781927) (lf 16577781927)) (node (lf 3440927) (lf 6789203541226405904404) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221666949) (lf 3514795) (lf 1062964968028782628) (lf 13221666949)) (node (lf 10773348927598900822020) (lf 9297996766251510611992) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1062970472097464460) (lf 882810539452432392) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 13724936103172250681444) (lf 1004423677276291154) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 918820095354028164) (lf 112163273506840) (lf 9002893911361545863218) (lf 918820095354028164)) (node (lf 8929061901273685835922) (lf 8265069172313467502620) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 136354475983000) (lf 1004400583371014164) (lf 136354475983000) (lf 136354475983000)) (node (lf 8389615707) (lf 1098953083654012936) (lf 8389615707) (lf 8389615707))) (node (node (lf 5838659603) (lf 119859854393408) (lf 8707854105766852788298) (lf 5838659603)) (node (lf 35737953542185) (lf 9297978767246163886132) (lf 35737953542185) (lf 35737953542185)) (node (lf 827459) (lf 860288695038050342) (lf 827459) (lf 827459)) (node (lf 8658067521) (lf 8117234002149041668108) (lf 8658067521) (lf 8658067521))) (node (node (lf 85837127663781805736280076) (lf 100059853537296) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 614467) (lf 981902372551442496) (lf 614467) (lf 614467)) (node (lf 8255266891) (lf 1062954527768805432) (lf 8255266891) (lf 8255266891)) (node (lf 3326251) (lf 891794094777925652) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11208417415) (lf 3228021) (lf 7231925408891845099558) (lf 11208417415)) (node (lf 57727112241189) (lf 8043744270026546003992) (lf 57727112241189) (lf 57727112241189)) (node (lf 1728595) (lf 1044957718224109576) (lf 1728595) (lf 1728595)) (node (lf 16712114357) (lf 1098999263142862940) (lf 16712114357) (lf 16712114357))) (node (node (lf 1204243) (lf 1008895937198424092) (lf 8707746009480191049784) (lf 1204243)) (node (lf 64325255864357) (lf 927840484519739432) (lf 64325255864357) (lf 64325255864357)) (node (lf 9224371956382669815962) (lf 990873288056496148) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727732084797) (lf 6789203534629336137736) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10330320810210796666888) (lf 1008923975214694486) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 136351858475188) (lf 1135019268364009524) (lf 136351858475188) (lf 136351858475188)) (node (lf 1597603) (lf 1062954526560845862) (lf 1597603) (lf 1597603)) (node (lf 3293443) (lf 8117396131735627300876) (lf 3293443) (lf 3293443))) (node (node (lf 270359) (lf 117661435084816) (lf 270359) (lf 270359)) (node (lf 127008023109831) (lf 1135026966556016730) (lf 127008023109831) (lf 127008023109831)) (node (lf 200118431989860) (lf 891820484734795844) (lf 200118431989860) (lf 200118431989860)) (node (lf 3440955) (lf 8707854076080038838292) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1335429) (lf 3293515) (lf 882803388063301668) (lf 1335429)) (node (lf 1564815) (lf 702645109048705048) (lf 1564815) (lf 1564815)) (node (lf 12175256455500754599946) (lf 9298276029010826690656) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040943823) (lf 909835989198389318) (lf 16040943823) (lf 16040943823))) (node (node (lf 2885787659) (lf 3441023) (lf 8560181054193896308774) (lf 2885787659)) (node (lf 1941645) (lf 6862999529118679597084) (lf 1941645) (lf 1941645)) (node (lf 1810629) (lf 76972189777932) (lf 1810629) (lf 1810629)) (node (lf 16577781975) (lf 8707493781512778776584) (lf 16577781975) (lf 16577781975))) (node (node (lf 1220629) (lf 123156241842222) (lf 1044943972181000252) (lf 1220629)) (node (lf 65424767508519) (lf 136347495432232) (lf 65424767508519) (lf 65424767508519)) (node (lf 16980386013) (lf 122607894986788) (lf 16980386013) (lf 16980386013)) (node (lf 1153060609606910172) (lf 8117450172732132589576) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 6107144219) (lf 837755296490422288) (lf 6107144219) (lf 6107144219)) (node (lf 35738222026805) (lf 1117004869988712502) (lf 35738222026805) (lf 35738222026805)) (node (lf 1892455) (lf 105015306321970) (lf 1892455) (lf 1892455)) (node (lf 3375385) (lf 1044916484390027284) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630585349) (lf 3490139) (lf 129749620326436) (lf 4630585349)) (node (lf 1335331) (lf 112160386957336) (lf 1335331) (lf 1335331)) (node (lf 130305886871749) (lf 74773166325768) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577896691) (lf 990902981514461258) (lf 16577896691) (lf 16577896691))) (node (node (lf 9887580933094851559428) (lf 13086752784) (lf 1044928579018129450) (lf 9887580933094851559428)) (node (lf 92487031319405306755432466) (lf 927827290380304412) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14430036119) (lf 1062954524816015372) (lf 14430036119) (lf 14430036119)) (node (lf 16712130745) (lf 747672307484622856) (lf 16712130745) (lf 16712130745))) (node (node (lf 99516071190661) (lf 927843788759089210) (lf 9003056050843736145988) (lf 99516071190661)) (node (lf 9076653868811560468630) (lf 1135030259721961512) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827035) (lf 122610311200804) (lf 1827035) (lf 1827035)) (node (lf 2056415) (lf 8707809033486695284744) (lf 2056415) (lf 2056415))) (node (node (lf 51129237069845) (lf 136347495235600) (lf 51129237069845) (lf 51129237069845)) (node (lf 516151) (lf 9298167921729048674362) (lf 516151) (lf 516151)) (node (lf 7047274537) (lf 882810542673657912) (lf 7047274537) (lf 7047274537)) (node (lf 3178789) (lf 8560090972305744085012) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617319431) (lf 3260771) (lf 1062977062656868388) (lf 2617319431)) (node (lf 56628540203047) (lf 1116976278525181976) (lf 56628540203047) (lf 56628540203047)) (node (lf 113813078204559) (lf 1004411577682149384) (lf 113813078204559) (lf 113813078204559)) (node (lf 13724936103172250566708) (lf 1062964973599031378) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 5301739535) (lf 1134996726496591896) (lf 9003001997752602951730) (lf 5301739535)) (node (lf 31339638579221) (lf 9298122869240100470812) (lf 31339638579221) (lf 31339638579221)) (node (lf 104576584825608357357961242) (lf 122605479100436) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599027) (lf 8117315064743311228936) (lf 16980599027) (lf 16980599027))) (node (node (lf 10268893319) (lf 136352529055808) (lf 9003002015344788996178) (lf 10268893319)) (node (lf 66524279119913) (lf 9150422829054728552500) (lf 66524279119913) (lf 66524279119913)) (node (lf 1892581) (lf 882810541465698342) (lf 1892581) (lf 1892581)) (node (lf 17249050873) (lf 828739301008506892) (lf 17249050873) (lf 17249050873))) (node (node (lf 121506572230805) (lf 102258876825616) (lf 121506572230805) (lf 121506572230805)) (node (lf 1663171) (lf 1135030259721961536) (lf 1663171) (lf 1663171)) (node (lf 16846266603) (lf 107764957872188) (lf 16846266603) (lf 16846266603)) (node (lf 3162419) (lf 1044916484390223892) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1122313) (lf 3252619) (lf 9002812839971183280166) (lf 1122313)) (node (lf 31338833158153) (lf 9298140881439586730008) (lf 31338833158153) (lf 31338833158153)) (node (lf 12470512451469747699730) (lf 1098983321566609416) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16443547829) (lf 1062977070374420584) (lf 16443547829) (lf 16443547829))) (node (node (lf 5570207763) (lf 107214597963816) (lf 8707755016679445807160) (lf 5570207763)) (node (lf 64325524299797) (lf 1116991671687872552) (lf 64325524299797) (lf 64325524299797)) (node (lf 68725718605853) (lf 1044940126843371540) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329366077) (lf 7231952413996934955016) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10330428900450345582600) (lf 1008926176385433690) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 136351858458776) (lf 9298086853637220974644) (lf 136351858458776) (lf 136351858458776)) (node (lf 7852597349) (lf 1004400584847409194) (lf 7852597349) (lf 7852597349)) (node (lf 3457287) (lf 8117477196528920117260) (lf 3457287) (lf 3457287))) (node (node (lf 221199) (lf 138552156323856) (lf 221199) (lf 221199)) (node (lf 963883583311200390) (lf 8265105228598277226574) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16980484331) (lf 1004413780731969604) (lf 16980484331) (lf 16980484331)) (node (lf 3350935) (lf 765703198936973348) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335431) (lf 3227987) (lf 101159096746020) (lf 1335431)) (node (lf 4362346525) (lf 8264843990133075312664) (lf 4362346525) (lf 4362346525)) (node (lf 120410416455883) (lf 115461539487826) (lf 120410416455883) (lf 120410416455883)) (node (lf 1958121) (lf 990900776048754758) (lf 1958121) (lf 1958121))) (node (node (lf 2885902347) (lf 10939293712) (lf 8707773021182350671910) (lf 2885902347)) (node (lf 61026049810447) (lf 8264952078723155656732) (lf 61026049810447) (lf 61026049810447)) (node (lf 1613973) (lf 1004411577950584844) (lf 1613973) (lf 1613973)) (node (lf 2039929) (lf 6272559592575707807752) (lf 2039929) (lf 2039929))) (node (node (lf 10182836931263069331474) (lf 112162266964020) (lf 1098993765584617532) (lf 10182836931263069331474)) (node (lf 93696104730989123407855654) (lf 123158993305640) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 139103322218653) (lf 107758515421220) (lf 139103322218653) (lf 139103322218653)) (node (lf 1056879) (lf 7453376393276635529224) (lf 1056879) (lf 1056879))) (node (node (lf 10537361547) (lf 981870486713761808) (lf 10537361547) (lf 10537361547)) (node (lf 68723570860085) (lf 8265123229802647207990) (lf 68723570860085) (lf 68723570860085)) (node (lf 6912794663) (lf 1004413779524010034) (lf 6912794663) (lf 6912794663)) (node (lf 3490073) (lf 747678906030800916) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483200005) (lf 3277149) (lf 1062957271447273508) (lf 2483200005)) (node (lf 417827) (lf 9150395792063801491480) (lf 417827) (lf 417827)) (node (lf 130305886871693) (lf 860280996443275272) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577880275) (lf 1044957722653294666) (lf 16577880275) (lf 16577880275))) (node (node (lf 1206980094170578948) (lf 734172511369134104) (lf 8560181056392919564330) (lf 1206980094170578948)) (node (lf 102816485367955) (lf 1134992876326354972) (lf 102816485367955) (lf 102816485367955)) (node (lf 1761433) (lf 1099000914021089292) (lf 1761433) (lf 1761433)) (node (lf 136905641238713) (lf 74770817515528) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10537312389) (lf 1135009371618508858) (lf 8560280150977884684358) (lf 10537312389)) (node (lf 31339772813337) (lf 138546787123246) (lf 31339772813337) (lf 31339772813337)) (node (lf 8657838173) (lf 129749620613156) (lf 8657838173) (lf 8657838173)) (node (lf 2023615) (lf 9003001974662858768392) (lf 2023615) (lf 2023615))) (node (node (lf 33537319477261) (lf 123151745138704) (lf 33537319477261) (lf 33537319477261)) (node (lf 70922862567481) (lf 119860458373184) (lf 70922862567481) (lf 70922862567481)) (node (lf 16712016101) (lf 1004411580903374904) (lf 16712016101) (lf 16712016101)) (node (lf 3326245) (lf 7305739396888977145876) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4765048839) (lf 3178861) (lf 765703200144965670) (lf 4765048839)) (node (lf 88859811120682653817520134) (lf 981896879154085912) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1071978770998050958) (lf 945830694914506760) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16980549875) (lf 1098993765584724050) (lf 16980549875) (lf 16980549875))) (node (node (lf 5301723143) (lf 837759151358033948) (lf 891813885987225656) (lf 5301723143)) (node (lf 64325524299827) (lf 9298167905236374257692) (lf 64325524299827) (lf 64325524299827)) (node (lf 121510733373595) (lf 891794096455729172) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846315739) (lf 6789167505832317108232) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429642899) (lf 119860458971226) (lf 8707908158857985982556) (lf 14429642899)) (node (lf 66524816023577) (lf 981883680853590068) (lf 66524816023577) (lf 66524816023577)) (node (lf 1876131) (lf 909832139229970470) (lf 1876131) (lf 1876131)) (node (lf 17249018081) (lf 1062926485121433612) (lf 17249018081) (lf 17249018081))) (node (node (lf 121506840682637) (lf 1135009369000722448) (lf 121506840682637) (lf 121506840682637)) (node (lf 15369609413) (lf 1008919579919646798) (lf 15369609413) (lf 15369609413)) (node (lf 16040943787) (lf 122609103093820) (lf 16040943787) (lf 16040943787)) (node (lf 3309875) (lf 9002893894868871446548) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1677860873) (lf 3506553) (lf 8117396146029278461990) (lf 1677860873)) (node (lf 10920940896786378440712) (lf 819740897712603164) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 16309248211) (lf 666609717040283660) (lf 16309248211) (lf 16309248211)) (node (lf 8121147479) (lf 1099008064269221996) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570453523) (lf 113262784528424) (lf 8707854095871248138296) (lf 5570453523)) (node (lf 134702322573461) (lf 112162400288808) (lf 134702322573461) (lf 134702322573461)) (node (lf 1567320846287716380) (lf 1062930883168428052) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 114852675792889672658419772) (lf 8117396129536604045320) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12416393367) (lf 1135043456478969976) (lf 12416393367) (lf 12416393367)) (node (lf 67623924949035) (lf 9150593965840568942644) (lf 67623924949035) (lf 67623924949035)) (node (lf 7315693637) (lf 1004410480452206634) (lf 7315693637) (lf 7315693637)) (node (lf 3293453) (lf 8560280119092047478796) (lf 3293453) (lf 3293453))) (node (node (lf 1319067) (lf 1117005965339246608) (lf 1319067) (lf 1319067)) (node (lf 581701) (lf 9150566958536455831630) (lf 581701) (lf 581701)) (node (lf 1941733) (lf 990899682979577924) (lf 1941733) (lf 1941733)) (node (lf 3473729) (lf 882796790993436708) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 548869) (lf 3227973) (lf 1062940778772611108) (lf 548869)) (node (lf 1269911) (lf 1135024762163740688) (lf 1269911) (lf 1269911)) (node (lf 7047012361) (lf 8265123247394833252438) (lf 7047012361) (lf 7047012361)) (node (lf 16980484301) (lf 1044957722250641476) (lf 16980484301) (lf 16980484301))) (node (node (lf 9195012228) (lf 3391869) (lf 909818389160493094) (lf 9195012228)) (node (lf 10994736881380318601250) (lf 963856087935942684) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 2007251) (lf 1004393985764278284) (lf 2007251) (lf 2007251)) (node (lf 7986667575) (lf 6567671468958578475016) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161191059) (lf 100066497314862) (lf 891820483057057852) (lf 14161191059)) (node (lf 1098979476296319124) (lf 112162668757032) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 123709890977949) (lf 105014500835364) (lf 123709890977949) (lf 123709890977949)) (node (lf 139105067245789) (lf 891787497708158984) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12416393365) (lf 112160386777104) (lf 12416393365) (lf 12416393365)) (node (lf 138001260109995) (lf 9150422830154240180278) (lf 138001260109995) (lf 138001260109995)) (node (lf 15906709733) (lf 1044957720505810986) (lf 15906709733) (lf 15906709733)) (node (lf 3490065) (lf 9003074034455920082956) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1335443) (lf 3408215) (lf 1062950674377408548) (lf 1335443)) (node (lf 4362346513) (lf 837753097467265048) (lf 4362346513) (lf 4362346513)) (node (lf 120410416439435) (lf 1004379691844468744) (lf 120410416439435) (lf 120410416439435)) (node (lf 140753462198504) (lf 1062958370959122502) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 13624254603) (lf 107212584452112) (lf 8707908129171172032550) (lf 13624254603)) (node (lf 32439284441139) (lf 918834390011133980) (lf 32439284441139) (lf 32439284441139)) (node (lf 16443285653) (lf 1004418175020449804) (lf 16443285653) (lf 16443285653)) (node (lf 13872528070710259515448) (lf 7305577260705321746440) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 99516071190675) (lf 107214598045750) (lf 1099008059235991612) (lf 99516071190675)) (node (lf 135802102669491) (lf 1117005965339246632) (lf 135802102669491) (lf 135802102669491)) (node (lf 9298167940976811278492) (lf 111063492804644) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2105595) (lf 9002902895471056437256) (lf 2105595) (lf 2105595))) (node (node (lf 12550627467) (lf 100059182333968) (lf 12550627467) (lf 12550627467)) (node (lf 68723570810909) (lf 1116994970222854202) (lf 68723570810909) (lf 68723570810909)) (node (lf 16040911047) (lf 1044957721042681906) (lf 16040911047) (lf 16040911047)) (node (lf 3490077) (lf 8117333085738890510356) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221568645) (lf 3408225) (lf 1098987168514752548) (lf 13221568645)) (node (lf 10773348927599102173218) (lf 9297978751853001097240) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1062970472097464516) (lf 1004403881100640264) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2007157) (lf 1099000918181838922) (lf 2007157) (lf 2007157))) (node (node (lf 112710479093893) (lf 89620398735384) (lf 1044932977064640562) (lf 112710479093893)) (node (lf 8929061901273753084066) (lf 1117004868243882012) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1843353) (lf 1004393986301149204) (lf 1843353) (lf 1843353)) (node (lf 16712016057) (lf 990866690986508296) (lf 16712016057) (lf 16712016057))) (node (node (lf 3691192343) (lf 117658683621440) (lf 8117513259410799607882) (lf 3691192343)) (node (lf 31339772715033) (lf 918834391621746740) (lf 31339772715033) (lf 31339772715033)) (node (lf 843877) (lf 860280998456541222) (lf 843877) (lf 843877)) (node (lf 2105473) (lf 6789068428839538032652) (lf 2105473) (lf 2105473))) (node (node (lf 85835946946058649289785356) (lf 1008905279020367888) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 11806492703664705568800) (lf 1008919572671742016) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7315742763) (lf 1044940129259290680) (lf 7315742763) (lf 7315742763)) (node (lf 3244331) (lf 8707691946493453205524) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13355786375) (lf 3285391) (lf 8707628905994274553894) (lf 13355786375)) (node (lf 1035927981061849222) (lf 8265069170114444247064) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6510206993) (lf 1004423672310235144) (lf 6510206993) (lf 6510206993)) (node (lf 139104933028021) (lf 1062970471157170268) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1140957193) (lf 963859940924637212) (lf 7305793459875714990136) (lf 1140957193)) (node (lf 33538930286613) (lf 837768490630152232) (lf 33538930286613) (lf 33538930286613)) (node (lf 8191345281055680184474) (lf 945860935041040404) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9298289549712696230074) (lf 8560054936911655288840) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 13745439023113) (lf 1008919577168183374) (lf 13745439023113) (lf 13745439023113)) (node (lf 136901614297241) (lf 981896881033134132) (lf 136901614297241) (lf 136901614297241)) (node (lf 1990891) (lf 1004423674323501094) (lf 1990891) (lf 1990891)) (node (lf 3252619) (lf 828739301277106188) (lf 3252619) (lf 3252619))) (node (node (lf 990878240020267148) (lf 136347495432208) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5839118407) (lf 1117010369023246422) (lf 5839118407) (lf 5839118407)) (node (lf 1941613) (lf 129757338239036) (lf 1941613) (lf 1941613)) (node (lf 3277113) (lf 8117513229723985657876) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1106053) (lf 3162443) (lf 1044928579017981988) (lf 1106053)) (node (lf 1237135) (lf 1135030259721961488) (lf 1237135) (lf 1237135)) (node (lf 860169) (lf 9150593986731289870426) (lf 860169) (lf 860169)) (node (lf 1958123) (lf 1098986074036666436) (lf 1958123) (lf 1958123))) (node (node (lf 1138699) (lf 3359103) (lf 1098969576328626214) (lf 1138699)) (node (lf 1400973) (lf 1134992876326158364) (lf 1400973) (lf 1400973)) (node (lf 16443400389) (lf 860288693293219852) (lf 16443400389) (lf 16443400389)) (node (lf 16712130743) (lf 7748263089678137262088) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161240211) (lf 13691543598) (lf 1062957271447273532) (lf 14161240211)) (node (lf 31339772796967) (lf 113254932676648) (lf 31339772796967) (lf 31339772796967)) (node (lf 139103053766861) (lf 105015306240036) (lf 139103053766861) (lf 139103053766861)) (node (lf 9445872513900345131228) (lf 1062924286098374664) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6789122479188201341064) (lf 1134990677302771728) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1126004372998078618) (lf 1116992771199598646) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15906676933) (lf 1099000916034355242) (lf 15906676933) (lf 15906676933)) (node (lf 3277077) (lf 882786895388770324) (lf 3277077) (lf 3277077)))) (node (node (node (lf 872488965) (lf 3359067) (lf 115454224334884) (lf 872488965)) (node (lf 15100813469) (lf 1008889885857480728) (lf 15100813469) (lf 15100813469)) (node (lf 8634058123378647646346) (lf 1004384089891045384) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7852679219) (lf 945866985240674378) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624369291) (lf 10939121680) (lf 828755793951522858) (lf 13624369291)) (node (lf 92484965266054652776169490) (lf 9150422815860589019164) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 12618104422856248573974) (lf 1004423672578670604) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 136905775554793) (lf 8559955857719852957704) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 86321931657349) (lf 102265520652346) (lf 8707809066472044118084) (lf 86321931657349)) (node (lf 9076653869361651925158) (lf 1117012562409111592) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778327) (lf 122609640030244) (lf 778327) (lf 778327)) (node (lf 2105535) (lf 9002920909869565952008) (lf 2105535) (lf 2105535))) (node (node (lf 1286173) (lf 113254932480016) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 1135019268766662714) (lf 1564735) (lf 1564735)) (node (lf 15503777959) (lf 1099000916571226162) (lf 15503777959) (lf 15503777959)) (node (lf 3473695) (lf 801722101559345172) (lf 3473695) (lf 3473695)))) (node (node (node (lf 882786900221427845) (lf 3539297) (lf 1044956066809085988) (lf 882786900221427845)) (node (lf 1368103) (lf 112160387104792) (lf 1368103) (lf 1368103)) (node (lf 1062970472097415308) (lf 882780300131205128) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 112434676557187077582389300) (lf 1044950575089516626) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1171471) (lf 927848735823216664) (lf 9002902918560800620594) (lf 1171471)) (node (lf 1482805) (lf 9298086840443081441308) (lf 1482805) (lf 1482805)) (node (lf 1794139) (lf 860288693830090772) (lf 1794139) (lf 1794139)) (node (lf 8389615675) (lf 6272640657369000624136) (lf 8389615675) (lf 8389615675))) (node (node (lf 5838659591) (lf 123156241842240) (lf 9003056054142271029322) (lf 5838659591)) (node (lf 35737953542169) (lf 837768491032854580) (lf 35737953542169) (lf 35737953542169)) (node (lf 942183) (lf 1004403883113906214) (lf 942183) (lf 942183)) (node (lf 8658034785) (lf 8559955859918876213260) (lf 8658034785) (lf 8658034785))) (node (node (lf 85837127663780156267462668) (lf 927841584031383568) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 680003) (lf 1008926169741606976) (lf 680003) (lf 680003)) (node (lf 8255266859) (lf 1062972119954849848) (lf 8255266859) (lf 8255266859)) (node (lf 3359023) (lf 909808493555843092) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355901063) (lf 3277173) (lf 7453286337776762372134) (lf 13355901063)) (node (lf 31338833174537) (lf 9298122867041077215256) (lf 31338833174537) (lf 31338833174537)) (node (lf 50033618214931) (lf 1062954524547579912) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980549861) (lf 1099000919389798492) (lf 16980549861) (lf 16980549861))) (node (node (lf 1543675923) (lf 1116982328255512604) (lf 9002893914660080746552) (lf 1543675923)) (node (lf 64325255864341) (lf 963869282075574312) (lf 64325255864341) (lf 64325255864341)) (node (lf 1810525) (lf 990896931314827284) (lf 1810525) (lf 1810525)) (node (lf 70926889558125) (lf 801715504489578504) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10330428900450345598996) (lf 1008923977362178134) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1116994424628740248) (lf 7896134304032744914996) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 8929278100447367282850) (lf 1062972118746890278) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3318163) (lf 8560117989505461846028) (lf 3318163) (lf 3318163))) (node (node (lf 270351) (lf 119860458373136) (lf 270351) (lf 270351)) (node (lf 118211393151111) (lf 1117015866581385312) (lf 118211393151111) (lf 118211393151111)) (node (lf 200119438647402) (lf 1004411581708681284) (lf 200119438647402) (lf 200119438647402)) (node (lf 3506491) (lf 8707908119275567382548) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597573) (lf 3211601) (lf 990889780730806308) (lf 1597573)) (node (lf 8191210140627507527822) (lf 918820096091324440) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12175328513094792527882) (lf 105012756471820) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040911055) (lf 1004413780866187334) (lf 16040911055) (lf 16040911055))) (node (node (lf 5033271307) (lf 3473791) (lf 9002902911963730853926) (lf 5033271307)) (node (lf 15839084684) (lf 810733699129049116) (lf 15839084684) (lf 15839084684)) (node (lf 2007261) (lf 882810539720867852) (lf 2007261) (lf 2007261)) (node (lf 16577781943) (lf 9002641686692668473352) (lf 16577781943) (lf 16577781943))) (node (node (lf 29139004497941) (lf 138549404860462) (lf 1044946171204288572) (lf 29139004497941)) (node (lf 30239992635415) (lf 138546787123240) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101304989) (lf 12818284580) (lf 15101304989) (lf 15101304989)) (node (lf 1139548161054703836) (lf 8560172030501967134728) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 3959644179) (lf 85766202163216) (lf 3959644179) (lf 3959644179)) (node (lf 35738222026781) (lf 8265069186607118663734) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047274567) (lf 882810542271004722) (lf 7047274567) (lf 7047274567)) (node (lf 3408153) (lf 1062930883167944724) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1409392645) (lf 3539291) (lf 134148203708452) (lf 1409392645)) (node (lf 303139) (lf 6715425574329711493144) (lf 303139) (lf 303139)) (node (lf 112713566560397) (lf 122604673597448) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846332147) (lf 990902975072010314) (lf 16846332147) (lf 16846332147))) (node (node (lf 9887580933094851559428) (lf 13691543568) (lf 1062942977796046890) (lf 9887580933094851559428)) (node (lf 102816619602099) (lf 981870486714056732) (lf 102816619602099) (lf 102816619602099)) (node (lf 9076798001593970114710) (lf 1062926485121916940) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956283625) (lf 765686706262540296) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10268876933) (lf 981886984287633466) (lf 9003074065242245660740) (lf 10268876933)) (node (lf 1515577) (lf 1135043453861691432) (lf 1515577) (lf 1515577)) (node (lf 1827031) (lf 127556167467044) (lf 1827031) (lf 1827031)) (node (lf 2056383) (lf 9002956938666584981512) (lf 2056383) (lf 2056383))) (node (node (lf 33537051025421) (lf 138546786926608) (lf 33537051025421) (lf 33537051025421)) (node (lf 516143) (lf 9298276008120105762874) (lf 516143) (lf 516143)) (node (lf 8121032745) (lf 882806688410271800) (lf 8121032745) (lf 8121032745)) (node (lf 3227941) (lf 9002812830075578630164) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4764803079) (lf 3309923) (lf 1099005860212703268) (lf 4764803079)) (node (lf 56628003266567) (lf 1134990677303099416) (lf 56628003266567) (lf 56628003266567)) (node (lf 131405532717199) (lf 909832137216704520) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104933028083) (lf 1062964968028889170) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3154239499) (lf 89620666974236) (lf 9003056040948131495986) (lf 3154239499)) (node (lf 64325255864371) (lf 8265123215508996046876) (lf 64325255864371) (lf 64325255864371)) (node (lf 104576584825608357357895706) (lf 882810540257738772) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599019) (lf 8560036922513145774088) (lf 16980599019) (lf 16980599019))) (node (node (lf 12282175639) (lf 138549404860480) (lf 8707908153360427843666) (lf 12282175639)) (node (lf 66524279119897) (lf 9297996781644673400884) (lf 66524279119897) (lf 66524279119897)) (node (lf 1925349) (lf 882796792805621798) (lf 1925349) (lf 1925349)) (node (lf 2105597) (lf 76969840771084) (lf 2105597) (lf 2105597))) (node (node (lf 121506572230797) (lf 112162668757008) (lf 121506572230797) (lf 121506572230797)) (node (lf 1728707) (lf 1135043453861691456) (lf 1728707) (lf 1728707)) (node (lf 15906726091) (lf 107758515421244) (lf 15906726091) (lf 15906726091)) (node (lf 3195187) (lf 1062930883168141332) (lf 3195187) (lf 3195187)))) (node (node (node (lf 22541129293831) (lf 3375481) (lf 828753594928267302) (lf 22541129293831)) (node (lf 57728185999397) (lf 9150593950447406153752) (lf 57728185999397) (lf 57728185999397)) (node (lf 12470512453668770955282) (lf 1098953083654496264) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 9298276040563618513076) (lf 1099005865245966440) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5570224147) (lf 102265520603176) (lf 9002902921859335503928) (lf 5570224147)) (node (lf 64324987297813) (lf 1135006070465789992) (lf 64324987297813) (lf 64324987297813)) (node (lf 68725987057693) (lf 1044916484390510612) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727329235005) (lf 7305739390291907379208) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 101715094462613) (lf 1135026963804553306) (lf 101715094462613) (lf 101715094462613)) (node (lf 1531963) (lf 8265105214304626065460) (lf 1531963) (lf 1531963)) (node (lf 7047258181) (lf 860288695306485802) (lf 7047258181) (lf 7047258181)) (node (lf 3178765) (lf 8117513225325939146764) (lf 3178765) (lf 3178765))) (node (node (lf 188431) (lf 963883575726948368) (lf 188431) (lf 188431)) (node (lf 1035941177349128326) (lf 9150548944137946316878) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906726093) (lf 945863686705791044) (lf 15906726093) (lf 15906726093)) (node (lf 3375425) (lf 801731996492808228) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597575) (lf 3277139) (lf 882806686598234148) (lf 1597575)) (node (lf 6509830173) (lf 9150287705672744402968) (lf 6509830173) (lf 6509830173)) (node (lf 129206509478091) (lf 122610311200831) (lf 129206509478091) (lf 129206509478091)) (node (lf 17248919785) (lf 1004423676470984774) (lf 17248919785) (lf 17248919785))) (node (node (lf 5033517067) (lf 89620667195420) (lf 9002920926362240368678) (lf 5033517067)) (node (lf 11142112669538808283150) (lf 9150395794262824747036) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 2007189) (lf 909832137485139980) (lf 2007189) (lf 2007189)) (node (lf 66528440393833) (lf 6567707497755597504520) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10182836929063844724740) (lf 1008905283517022260) (lf 1044956066809086012) (lf 10182836929063844724740)) (node (lf 93696104730989123407855638) (lf 136353133035560) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980353229) (lf 122608700391460) (lf 16980353229) (lf 16980353229)) (node (lf 1056863) (lf 7748524298456525225992) (lf 1056863) (lf 1056863))) (node (node (lf 12550643867) (lf 1008892084880637968) (lf 12550643867) (lf 12550643867)) (node (lf 68723570860061) (lf 9150593966940080570422) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040927463) (lf 945860937054306354) (lf 16040927463) (lf 16040927463)) (node (lf 3375389) (lf 8117315071340380995604) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630683653) (lf 3293533) (lf 1098986069003108388) (lf 4630683653)) (node (lf 1368227) (lf 9297969744653746339864) (lf 1368227) (lf 1368227)) (node (lf 130306960629957) (lf 1004396184519131144) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577880243) (lf 1062960575552520266) (lf 16577880243) (lf 16577880243))) (node (node (lf 1206980094371930116) (lf 89620398538776) (lf 8707854088174666743850) (lf 1206980094371930116)) (node (lf 133603213615283) (lf 927853683893977116) (lf 133603213615283) (lf 133603213615283)) (node (lf 16711950551) (lf 105013292859412) (lf 16711950551) (lf 16711950551)) (node (lf 16712114361) (lf 882780298319003656) (lf 16712114361) (lf 16712114361))) (node (node (lf 12147990677) (lf 13691543616) (lf 8707854103567829532742) (lf 12147990677)) (node (lf 66524279136309) (lf 123158993305646) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510321697) (lf 129757338239012) (lf 6510321697) (lf 6510321697)) (node (lf 1958111) (lf 8707908112678497615880) (lf 1958111) (lf 1958111))) (node (node (lf 33537050976269) (lf 819754091852234768) (lf 33537050976269) (lf 33537050976269)) (node (lf 11806208975238779568160) (lf 123158993305664) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 136355080093924) (lf 1004413779926663224) (lf 136355080093924) (lf 136355080093924)) (node (lf 3162407) (lf 7453313349478921994260) (lf 3162407) (lf 3162407)))) (node (node (node (lf 79187223900077411688054791) (lf 3244397) (lf 7231889380094826070054) (lf 79187223900077411688054791)) (node (lf 100066766635142) (lf 1008918476918358040) (lf 100066766635142) (lf 100066766635142)) (node (lf 1071978770998018190) (lf 1004418174752014344) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 139104664576181) (lf 1099000918718709842) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5301985295) (lf 89620667170844) (lf 990893079265771576) (lf 5301985295)) (node (lf 29140480991253) (lf 9298275991627431346204) (lf 29140480991253) (lf 29140480991253)) (node (lf 138003542139035) (lf 1004411578487455764) (lf 138003542139035) (lf 138003542139035)) (node (lf 16846315707) (lf 765686707470549000) (lf 16846315707) (lf 16846315707))) (node (node (lf 12282159239) (lf 123158993854560) (lf 9003056064037875679324) (lf 12282159239)) (node (lf 66524279021593) (lf 1008905279020466228) (lf 66524279021593) (lf 66524279021593)) (node (lf 1925351) (lf 1004413778718703654) (lf 1925351) (lf 1925351)) (node (lf 2105569) (lf 6789149493632830849036) (lf 2105569) (lf 2105569))) (node (node (lf 720662262378037388) (lf 13690732560) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13758931077) (lf 1117005970976735310) (lf 13758931077) (lf 13758931077)) (node (lf 16846250187) (lf 122609640030268) (lf 16846250187) (lf 16846250187)) (node (lf 3326259) (lf 7453376399873705295892) (lf 3326259) (lf 3326259)))) (node (node (node (lf 2751602697) (lf 3539321) (lf 8560118003799113007142) (lf 2751602697)) (node (lf 1400875) (lf 837755296490520604) (lf 1400875) (lf 1400875)) (node (lf 14698569875) (lf 1004384090159480844) (lf 14698569875) (lf 14698569875)) (node (lf 8121147447) (lf 1099008059235991647) (lf 8121147447) (lf 8121147447))) (node (node (lf 82814444134824463330082835) (lf 119857706909736) (lf 9003002001051137835064) (lf 82814444134824463330082835)) (node (lf 134702591025301) (lf 1008906378532012072) (lf 134702591025301) (lf 134702591025301)) (node (lf 1567320846489067548) (lf 1062972117538930708) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 114852675792889672658288700) (lf 8560117987306438590472) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 101715631349909) (lf 702645106632753168) (lf 101715631349909) (lf 101715631349909)) (node (lf 67623924883483) (lf 9298167918430513791028) (lf 67623924883483) (lf 67623924883483)) (node (lf 7315693605) (lf 1004411579963850794) (lf 7315693605) (lf 7315693605)) (node (lf 3326221) (lf 8707854071681992327180) (lf 3326221) (lf 3326221))) (node (node (lf 1319063) (lf 1135020364117164048) (lf 1319063) (lf 1319063)) (node (lf 7047012421) (lf 9298140911126400680014) (lf 7047012421) (lf 7047012421)) (node (lf 16980484301) (lf 990899676537126980) (lf 16980484301) (lf 16980484301)) (node (lf 3506497) (lf 891803990382395428) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 155655) (lf 3260741) (lf 1098969576328445988) (lf 155655)) (node (lf 1269903) (lf 1008926169741606928) (lf 1269903) (lf 1269903)) (node (lf 860229) (lf 9150566962934502342742) (lf 860229) (lf 860229)) (node (lf 1957999) (lf 1062957277017636932) (lf 1957999) (lf 1957999))) (node (node (lf 83572078723204) (lf 3416479) (lf 990883183661121574) (lf 83572078723204)) (node (lf 10994736874783047434250) (lf 981870486713860124) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1728661) (lf 860280996711710732) (lf 1728661) (lf 1728661)) (node (lf 16712130803) (lf 6789032397843495747592) (lf 16712130803) (lf 16712130803))) (node (node (lf 12013723795) (lf 102265520603182) (lf 945863679390810172) (lf 12013723795)) (node (lf 134152566751380) (lf 1116994970222805032) (lf 134152566751380) (lf 134152566751380)) (node (lf 14832853197) (lf 122606686879780) (lf 14832853197) (lf 14832853197)) (node (lf 141304224719085) (lf 909801896486076424) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10805780617) (lf 963853888912556048) (lf 10805780617) (lf 10805780617)) (node (lf 138001260109979) (lf 9297996782744185028662) (lf 138001260109979) (lf 138001260109979)) (node (lf 16443580645) (lf 1062954526829281322) (lf 16443580645) (lf 16443580645)) (node (lf 3424531) (lf 801722100888141844) (lf 3424531) (lf 3424531)))) (node (node (node (lf 1597587) (lf 3424599) (lf 1098979471933243428) (lf 1597587)) (node (lf 6509830161) (lf 83567179005976) (lf 6509830161) (lf 6509830161)) (node (lf 8634058124478226456770) (lf 666607515869544456) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1990771) (lf 1062972120894373958) (lf 1990771) (lf 1990771))) (node (node (lf 11476787339) (lf 89620666875920) (lf 9003056034351061729318) (lf 11476787339)) (node (lf 32439150206995) (lf 837755296893321244) (lf 32439150206995) (lf 32439150206995)) (node (lf 1098999269451923604) (lf 990868890009985036) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 13872496543863466164280) (lf 7453151213295266594824) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10268876947) (lf 981884785264377910) (lf 8117459212916736180292) (lf 10268876947)) (node (lf 135802102669479) (lf 1117010363385823272) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826911) (lf 122609103093796) (lf 1826911) (lf 1826911)) (node (lf 2105591) (lf 7748542312855034740744) (lf 2105591) (lf 2105591))) (node (node (lf 14698111115) (lf 102258474024976) (lf 14698111115) (lf 14698111115)) (node (lf 11658630518499585720348) (lf 1135009369000771642) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 16040911015) (lf 1062954527366152242) (lf 16040911015) (lf 16040911015)) (node (lf 3522845) (lf 8560054943508725055508) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000375941) (lf 3440993) (lf 990907372917112868) (lf 10000375941)) (node (lf 10773348921001831055364) (lf 837753097870065688) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 990904631520952460) (lf 105012487749640) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68727597867123) (lf 990907379560972370) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13758472325) (lf 107212584779800) (lf 1062947375842558002) (lf 13758472325)) (node (lf 8929043885775664726162) (lf 1135019266753396764) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2039961) (lf 1004396185324437524) (lf 2039961) (lf 2039961)) (node (lf 9445854497302812360888) (lf 1044909887320260616) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 5838675991) (lf 117660831105088) (lf 8560235117180634153034) (lf 5838675991)) (node (lf 66524279136297) (lf 8264961099116549947444) (lf 66524279136297) (lf 66524279136297)) (node (lf 876645) (lf 860285396503117862) (lf 876645) (lf 876645)) (node (lf 8658067577) (lf 666609714691473420) (lf 8658067577) (lf 8658067577))) (node (node (lf 85837127537679366701088780) (lf 1116991671687872528) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 565315) (lf 1117005965339246656) (lf 565315) (lf 565315)) (node (lf 7449960523) (lf 1044936275599810616) (lf 7449960523) (lf 7449960523)) (node (lf 3260715) (lf 9002839851673342902292) (lf 3260715) (lf 3260715)))) (node (node (node (lf 11208351879) (lf 3482023) (lf 9002776811174164250662) (lf 11208351879)) (node (lf 31338833174565) (lf 9150512885654113337368) (lf 31338833174565) (lf 31338833174565)) (node (lf 794641) (lf 1044940126038065160) (lf 794641) (lf 794641)) (node (lf 16712114405) (lf 1062970465587028060) (lf 16712114405) (lf 16712114405))) (node (node (lf 2214731789) (lf 981870486713819164) (lf 7453367412465659838520) (lf 2214731789)) (node (lf 64325524332597) (lf 98960341893160) (lf 64325524332597) (lf 64325524332597)) (node (lf 9224371956933029675162) (lf 945837291984273428) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2072701) (lf 8707628889501600137224) (lf 2072701) (lf 2072701))) (node (node (lf 31337759285257) (lf 1008919579315667022) (lf 31337759285257) (lf 31337759285257)) (node (lf 136901614280857) (lf 1008918478797406260) (lf 136901614280857) (lf 136901614280857)) (node (lf 1925283) (lf 1044940128051331110) (lf 1925283) (lf 1925283)) (node (lf 3260675) (lf 7231952416195958210572) (lf 3260675) (lf 3260675))) (node (node (lf 990879889489035404) (lf 138546787123216) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 6912925767) (lf 1135024767532761174) (lf 6912925767) (lf 6912925767)) (node (lf 1639378441399517284) (lf 134155384815676) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3359035) (lf 8707809040083765051412) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138821) (lf 3244363) (lf 828760191729549348) (lf 1138821)) (node (lf 1564823) (lf 702645107438092312) (lf 1564823) (lf 1564823)) (node (lf 1663051) (lf 9298167939321234718810) (lf 1663051) (lf 1663051)) (node (lf 1958119) (lf 1098986069003329604) (lf 1958119) (lf 1958119))) (node (node (lf 1006739467) (lf 3383707) (lf 8560172046994641551398) (lf 1006739467)) (node (lf 1941675) (lf 112160655392796) (lf 1941675) (lf 1941675)) (node (lf 14161584277) (lf 1004403881369075724) (lf 14161584277) (lf 14161584277)) (node (lf 16577880279) (lf 8117197971152999383048) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161436819) (lf 113260637044782) (lf 1098986069003108412) (lf 14161436819)) (node (lf 31339772796951) (lf 119852807749672) (lf 31339772796951) (lf 31339772796951)) (node (lf 139103053766813) (lf 122607492284452) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153060609606975724) (lf 1098953083654209544) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1269787) (lf 85764591550480) (lf 1269787) (lf 1269787)) (node (lf 1126004372998013082) (lf 1135007169977516086) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16443547845) (lf 860288695843356722) (lf 16443547845) (lf 16443547845)) (node (lf 3293461) (lf 891794094777729044) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1409359877) (lf 3391835) (lf 120952453562404) (lf 1409359877)) (node (lf 15100813465) (lf 1116976278524985368) (lf 15100813465) (lf 15100813465)) (node (lf 8634058124478159274122) (lf 74771018842120) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8255332403) (lf 945866978798223434) (lf 8255332403) (lf 8255332403))) (node (node (lf 13624500363) (lf 102265520603152) (lf 7231952432688632627242) (lf 13624500363)) (node (lf 92487031319406406334308386) (lf 9297996768450533867548) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 14430134471) (lf 1044940126306500620) (lf 14430134471) (lf 14430134471)) (node (lf 16712130793) (lf 8707529810309797806088) (lf 16712130793) (lf 16712130793))) (node (node (lf 99516339658901) (lf 107214866481210) (lf 8560280149878373056580) (lf 99516339658901)) (node (lf 9076653869361651925142) (lf 1135026961187029032) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778319) (lf 120959097602084) (lf 778319) (lf 778319)) (node (lf 2056439) (lf 8117513223126915891208) (lf 2056439) (lf 2056439))) (node (node (lf 15944730714125) (lf 117653515862032) (lf 15944730714125) (lf 15944730714125)) (node (lf 532543) (lf 8043744288718243676218) (lf 532543) (lf 532543)) (node (lf 9076870068535266164902) (lf 105015708975160) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490079) (lf 7231925398996240449556) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1105927) (lf 3162467) (lf 1062970465587003428) (lf 1105927)) (node (lf 30239724216359) (lf 927825091357048856) (lf 30239724216359) (lf 30239724216359)) (node (lf 5302214727) (lf 1004410478170505224) (lf 5302214727) (lf 5302214727)) (node (lf 13724918087124272316468) (lf 1044950569250971730) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1140973575) (lf 1008895936929988632) (lf 9002920932959310135346) (lf 1140973575)) (node (lf 33538930286643) (lf 8043744272225569259548) (lf 33538930286643) (lf 33538930286643)) (node (lf 51133398278219) (lf 1004403881905946644) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255332411) (lf 6789149491433807593480) (lf 8255332411) (lf 8255332411))) (node (node (lf 5838921751) (lf 123158389325888) (lf 8560280157574954451026) (lf 5838921751)) (node (lf 66524816023605) (lf 918836590645035060) (lf 66524816023605) (lf 66524816023605)) (node (lf 942187) (lf 105014501015590) (lf 942187) (lf 942187)) (node (lf 8658034753) (lf 8707529812508821061644) (lf 8658034753) (lf 8658034753))) (node (node (lf 85837127663781805736230924) (lf 1008906378532012048) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1614019) (lf 1135026961187029056) (lf 1614019) (lf 1614019)) (node (lf 7181262891) (lf 1098983324787834936) (lf 7181262891) (lf 7181262891)) (node (lf 3457327) (lf 945837291111677972) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13356032135) (lf 3309941) (lf 8117369124431514189862) (lf 13356032135)) (node (lf 57728185999399) (lf 8265123213309972791320) (lf 57728185999399) (lf 57728185999399)) (node (lf 12470512453668972421186) (lf 1062924286098661384) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 139104664461493) (lf 1062977068226936936) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1812111379) (lf 1134996726765027356) (lf 8117459206319666413624) (lf 1812111379)) (node (lf 33538661720085) (lf 981883680853491752) (lf 33538661720085) (lf 33538661720085)) (node (lf 68725987057755) (lf 990873288258060308) (lf 68725987057755) (lf 68725987057755)) (node (lf 70926889558077) (lf 9002812823478508863496) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 10330428896601853558792) (lf 1135024764781297750) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1116994424628740248) (lf 8265069185507607035956) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1876069) (lf 1098983323579875366) (lf 1876069) (lf 1876069)) (node (lf 3326211) (lf 1044912086343712780) (lf 3326211) (lf 3326211))) (node (node (lf 778273) (lf 123158993305616) (lf 778273) (lf 778273)) (node (lf 127007486173319) (lf 1135030265090900064) (lf 127007486173319) (lf 127007486173319)) (node (lf 1639378441399517284) (lf 909834889686761540) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3522875) (lf 9003056024455457079316) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1138823) (lf 3162451) (lf 1044932977064558628) (lf 1138823)) (node (lf 2214830105) (lf 7600761203478323494936) (lf 2214830105) (lf 2214830105)) (node (lf 12175328519691862294538) (lf 105013293342740) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040960233) (lf 945864779774967878) (lf 16040960233) (lf 16040960233))) (node (node (lf 2885804043) (lf 3506559) (lf 7748542329347709157414) (lf 2885804043)) (node (lf 25841409253391) (lf 918833290499489820) (lf 25841409253391) (lf 25841409253391)) (node (lf 1810581) (lf 882782499154460684) (lf 1810581) (lf 1810581)) (node (lf 16577650871) (lf 666607514057605128) (lf 16577650871) (lf 16577650871))) (node (node (lf 83417800140907063963435012) (lf 837768497676632116) (lf 990907372917112892) (lf 83417800140907063963435012)) (node (lf 65424633258023) (lf 113263388508200) (lf 65424633258023) (lf 65424633258023)) (node (lf 139103322218701) (lf 14965768228) (lf 139103322218701) (lf 139103322218701)) (node (lf 1153060609204256988) (lf 8707745983091911983112) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 6107389979) (lf 112160655245328) (lf 6107389979) (lf 6107389979)) (node (lf 68723839311931) (lf 8043744286519220420662) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047274535) (lf 1004410480989077554) (lf 7047274535) (lf 7047274535)) (node (lf 3424537) (lf 1098959680723779604) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483134469) (lf 3178845) (lf 891820483057057828) (lf 2483134469)) (node (lf 319523) (lf 810731500105793560) (lf 319523) (lf 319523)) (node (lf 130306960629963) (lf 860278797419986952) (lf 130306960629963) (lf 130306960629963)) (node (lf 16443662547) (lf 1004423676739420234) (lf 16443662547) (lf 16443662547))) (node (node (lf 1206973497100812292) (lf 123156241842192) (lf 7305793452179133595690) (lf 1206973497100812292)) (node (lf 100617462112403) (lf 1008892084880932892) (lf 100617462112403) (lf 100617462112403)) (node (lf 1843415) (lf 1098983321835044876) (lf 1843415) (lf 1843415)) (node (lf 17249018101) (lf 801715503818375176) (lf 17249018101) (lf 17249018101))) (node (node (lf 12147957909) (lf 1008908582051905594) (lf 9002920943954426413126) (lf 12147957909)) (node (lf 35737953558581) (lf 837768490630152238) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827023) (lf 127558314950692) (lf 1827023) (lf 1827023)) (node (lf 2023663) (lf 8560280116893024223240) (lf 2023663) (lf 2023663))) (node (node (lf 18143888187405) (lf 4295344144) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564859) (lf 113263388508224) (lf 1564859) (lf 1564859)) (node (lf 13282196222757368004648) (lf 1004410481391730744) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3260709) (lf 828743699323617300) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617368583) (lf 3342691) (lf 1099008059235991588) (lf 2617368583)) (node (lf 56628540137479) (lf 927853683625541656) (lf 56628540137479) (lf 56628540137479)) (node (lf 1071978770998051014) (lf 1004413776705437704) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16712114419) (lf 1062972121699680338) (lf 16712114419) (lf 16712114419))) (node (node (lf 5301723147) (lf 89620667023388) (lf 9003074055346641010738) (lf 5301723147)) (node (lf 33538661834789) (lf 9150566931048665137180) (lf 33538661834789) (lf 33538661834789)) (node (lf 121510733439179) (lf 882786897200971796) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599003) (lf 8707610875103090622472) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429659287) (lf 138551552344128) (lf 9003056058540317540434) (lf 14429659287)) (node (lf 35737953443865) (lf 112162266153012) (lf 35737953443865) (lf 35737953443865)) (node (lf 1990885) (lf 1004410480183771174) (lf 1990885) (lf 1990885)) (node (lf 17249050849) (lf 882782497342259212) (lf 17249050849) (lf 17249050849))) (node (node (lf 88521223348365) (lf 963872580610506768) (lf 88521223348365) (lf 88521223348365)) (node (lf 1613893) (lf 963883583645859918) (lf 1613893) (lf 1613893)) (node (lf 15906726059) (lf 122608700391484) (lf 15906726059) (lf 15906726059)) (node (lf 3227955) (lf 1098959680723976212) (lf 3227955) (lf 3227955)))) (node (node (node (lf 22541129293829) (lf 3424633) (lf 7231952430489609371686) (lf 22541129293829)) (node (lf 57727112224777) (lf 9298167903037351002136) (lf 57727112224777) (lf 57727112224777)) (node (lf 14698602707) (lf 1099000913752653832) (lf 14698602707) (lf 14698602707)) (node (lf 2023543) (lf 1099005860212703327) (lf 2023543) (lf 2023543))) (node (node (lf 3422773267) (lf 10939269160) (lf 8560199078488010473528) (lf 3422773267)) (node (lf 101716973740181) (lf 837769590141796392) (lf 101716973740181) (lf 101716973740181)) (node (lf 1567320846489067610) (lf 1044957719029415956) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 68726792364093) (lf 7453313342881852227592) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10268893333) (lf 1117015863829921888) (lf 10268893333) (lf 10268893333)) (node (lf 33539064487979) (lf 8265123228703135580212) (lf 33539064487979) (lf 33539064487979)) (node (lf 7047258149) (lf 1004403883382341674) (lf 7047258149) (lf 7047258149)) (node (lf 3244301) (lf 8560235083095773691916) (lf 3244301) (lf 3244301))) (node (node (lf 778263) (lf 981897974504865808) (lf 778263) (lf 778263)) (node (lf 1035945575395639430) (lf 9298122896727891165262) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1941739) (lf 945863680263340100) (lf 1941739) (lf 1941739)) (node (lf 3408193) (lf 828753594659684388) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204363) (lf 3293523) (lf 891813885987192868) (lf 1204363)) (node (lf 2214797329) (lf 9297861658262689251352) (lf 2214797329) (lf 2214797329)) (node (lf 113813212455051) (lf 127558314950719) (lf 113813212455051) (lf 113813212455051)) (node (lf 1941737) (lf 1044943978019749958) (lf 1941737) (lf 1941737))) (node (node (lf 9597722763) (lf 10939293736) (lf 8707809049979369701414) (lf 9597722763)) (node (lf 11142328850567594852366) (lf 9297969746852769595420) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16443482309) (lf 1004413776973873164) (lf 16443482309) (lf 16443482309)) (node (lf 70926621122665) (lf 6789068426640514777096) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10182836931262867980292) (lf 1135006073083625524) (lf 1062970465587003452) (lf 10182836931262867980292)) (node (lf 93696104730989123407757334) (lf 138552156323880) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14832738461) (lf 108864469516324) (lf 14832738461) (lf 14832738461)) (node (lf 974959) (lf 8117459179931387346952) (lf 974959) (lf 974959))) (node (node (lf 14698127515) (lf 1116978477548142608) (lf 14698127515) (lf 14698127515)) (node (lf 35738221977629) (lf 112162668806202) (lf 35738221977629) (lf 35738221977629)) (node (lf 16577798375) (lf 990896933328093234) (lf 16577798375) (lf 16577798375)) (node (lf 3391773) (lf 8707610881700160389140) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630814725) (lf 3342685) (lf 945864778902454308) (lf 4630814725)) (node (lf 1400995) (lf 819738699360550936) (lf 1400995) (lf 1400995)) (node (lf 121509793800333) (lf 860285394489851912) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846315731) (lf 1062960569982378058) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537246859) (lf 107212584583192) (lf 828760191998033970) (lf 10537246859)) (node (lf 102816619585683) (lf 963882480913006620) (lf 102816619585683) (lf 102816619585683)) (node (lf 15101255833) (lf 81370236092436) (lf 15101255833) (lf 15101255833)) (node (lf 17249018089) (lf 891787497707962376) (lf 17249018089) (lf 17249018089))) (node (node (lf 12147925125) (lf 13691805760) (lf 8707908146763358076998) (lf 12147925125)) (node (lf 35737953558569) (lf 1008919572671741998) (lf 35737953558569) (lf 35737953558569)) (node (lf 12987084341976450695200) (lf 134153237332004) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1958079) (lf 9003056017858387312648) (lf 1958079) (lf 1958079))) (node (node (lf 51129237020685) (lf 98960341893136) (lf 51129237020685) (lf 51129237020685)) (node (lf 11806492703664705601592) (lf 136353133035584) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1925227) (lf 945857083193573432) (lf 1925227) (lf 1925227)) (node (lf 3211559) (lf 7748461254658811691028) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9597689991) (lf 3260781) (lf 7453250308979743342630) (lf 9597689991)) (node (lf 126456052375714) (lf 1117004867975446552) (lf 126456052375714) (lf 126456052375714)) (node (lf 8781650092016033906830) (lf 990866690986729480) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662517) (lf 1044956072647655516) (lf 16443662517) (lf 16443662517))) (node (node (lf 13892706443) (lf 107212853215260) (lf 1044936275599523896) (lf 13892706443)) (node (lf 64324987412517) (lf 98959536537640) (lf 64324987412517) (lf 64324987412517)) (node (lf 138003407855819) (lf 909832138022010900) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846250203) (lf 7231889363602151653384) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429642887) (lf 123158994116704) (lf 9003074078436385194076) (lf 14429642887)) (node (lf 94300641436780481776877608) (lf 1116991671687970868) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1990887) (lf 945860936248999974) (lf 1990887) (lf 1990887)) (node (lf 3162371) (lf 747674507984289804) (lf 3162371) (lf 3162371))) (node (node (lf 8117288054694580748428) (lf 113254932676624) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15369543813) (lf 1135020369486250062) (lf 15369543813) (lf 15369543813)) (node (lf 16846250155) (lf 122610311200828) (lf 16846250155) (lf 16846250155)) (node (lf 3359031) (lf 9002902902068126203924) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2751668233) (lf 3187075) (lf 8707691956389057855526) (lf 2751668233)) (node (lf 32438747488267) (lf 85766202261532) (lf 32438747488267) (lf 32438747488267)) (node (lf 8929206034056095482002) (lf 105012755988492) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986896951) (lf 1099008066416705644) (lf 7986896951) (lf 7986896951))) (node (node (lf 10134659219) (lf 123156241842216) (lf 8707908139066776682552) (lf 10134659219)) (node (lf 101167217918100) (lf 1116992771199516712) (lf 101167217918100) (lf 101167217918100)) (node (lf 15101305051) (lf 1098983322371915796) (lf 15101305051) (lf 15101305051)) (node (lf 114852675792889672121417788) (lf 8707691939896383438856) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10805780629) (lf 83565568262160) (lf 10805780629) (lf 10805780629)) (node (lf 94905178124558541550665754) (lf 9298276004821570879540) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852564549) (lf 1004418177033715754) (lf 7852564549) (lf 7852564549)) (node (lf 3375377) (lf 9003001976861882023948) (lf 3375377) (lf 3375377))) (node (node (lf 1319055) (lf 981902372551442448) (lf 1319055) (lf 1319055)) (node (lf 4765294601) (lf 9150593980134220103758) (lf 4765294601) (lf 4765294601)) (node (lf 2072813) (lf 1004423676336767044) (lf 2072813) (lf 2072813)) (node (lf 3522881) (lf 909818389160312868) (lf 3522881) (lf 3522881)))))))
set_option maxRecDepth 524288 in
private def p30760 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe461db839087170edc1c54389876e0e2212fc23d04bd099611e8264a2f708fc8bd42c384820b0a163c241058d11fe1ea847e84bb08f412e43f787a20fda25ac53509690cae1dc832a865f0ee419742cb84820b2a162c24105890b2612082c8851708fc14543f987a20fe21fac3d107e90fc61e883f087e70f441f9442d87a610b2930c61122f913ae29984ea89cf14cc27344e58a661392274c53309d145c61e991708a8714c42a1456b87a24982131c56b04c5079e12081e6a3630ee48d8526f8b0e19d23cbc8790f2d09862d68260a4db157c33a47c190f21f02935c7e31053212c41447e190f21f82934c19d03b9499e404886ea4cb1e3c43752638b56168c363526180de16b41fc46d384821b6436982caa4bf158400e91f8a4bb14a43a8853ea4b716142de47a790021e9a924c2292491496636c838aa4af168c2de52558c1e18342b6525387720554195487790f221da928d25124a6289c1a18a22a4a70d6c1a48af8a4a30d741a38359147d493e92792510382070c74052519d5606f4747524f9d423a240df8f0895ff1c9c397870c94872bfc521524d833602fc0ee524b8eaa17fc38752498a521d4429f91f107853e761e985e10ad93d867ce8f61037a421a131c561003a098a1c6c3b707192e360fd820503191f2e3f987ca95ff2e341ab834115fd2e3658983451719491e10182110319290e5218a2f067e294a922c0190101490e0318262a48316ac2d38742856308ec158523f845606325d5cbbf158a0e545d551e78eaa479a47dc8fb119a0d5c4a1523d808648ee0c18086a4730cc40aa815d010d48de11e85a304bd48d606882a0871f0edc1c75233876e1b641c75231a2ee48b2917c23901260a0a916c23901260a22915c5c50472024c90a828922ef46343ba4b49a2ee48ac9168b4306b62d22916c34106922d7a915d177147628d41a18a36a3070f2c2e79183244d48a601c83d8a44f08e404e828887b315ec1ec47618af617141e38239012600e43b0480990822022912c0f300760bd48d491a102391e3e420878ea447188c30d8742903b160411a881d102e219443f87b710d209241ae864ea4430f1c0df91af23c2487e40587918fe61e4290ec55d0abe1b9290dc5550aae1b928bfc5ad22fd48663a583c08e2f032405f871700ce00a290bc5790062471290ac09323a1473e2bc91cea42715f42e28239012647241439211a31a1eca907c7d30f1148368fd87530e85482e1e885370a6a0fe2360c6b10d821d0a3e9c87f0fa54826904827304da3fea904d07704d2407289ad2090b0215f489a5209a07615e481e5207821e11fa18ec3b3063947b61d791ec84c308f40378260a40b0c848bf5203814a10a2900c19f033610a28ffc7f50f9b223c3e651fd908a1e7e443879ea3f71b54369856ca3f308f4130442b814a10aa8bfc23d22fd143e36b850f0e2547de0c984d4a3eb029421651f38db611ec27351f18ffa21264258848a3df0ecc19f91ed84520f128f5c6d1032e0dfa8f4c3b70dc2479e3068742a3cb14cc1db86e30e85478e02583e083cf190c08782c683cb07940fd81e6a39b15448e685eea3c30b84078811ea3bf0d5c1a28b88a3bb15dc12451db8db21d0a8ecc7550e19475e8db87b4a3ab09dc12351d38de217ba8e8c02d10bb039405b47658eca21742f551cf8de617ba8e6c85b10fe213a8e5c6f10ca1091611a8244a39308d401b824aa38f170c2f551c5846a470e178824aa3830f1c1ec51bf8b8a17aa8dec6f30bd946ee0b1811ca37320148dbc87310b946d617891b38de619423e1c85b0bd51da63b4886d0ca11d8614487c30ec2200c1ec51b18d2e0584197480d901a21fc40151af8afe00f41ec461d8c3a185c3a151ad8c821b8c16451ab81e6047a8d4c58105ea092a8d3c21d03f214fc3d4888f108546961e6862b01e611d28d1c11f23431edc3c6c8650f191ad6406887f0ee91ab635686b50e85467e02483e0a33b06fc05e519b828e19ec8ccc171232f1aa48cac79b109621ea045c6d709cd0226045800d011117c635786bf0e8504061e981008bdb17c42a385eca327464c0be8140a32703fc10a81750281459e2e185ee82031784057842a81ff040407f82148e2f07440eb80bf042a03fc8b347158e2a1c9438b5167847a032c01481d103ae459a8bac24105f645d222dc53708b54646434918f90fe20328c6c87f0f85462e37b85eea30b17148c251898ed220723ecc7690fb1461e40788731035461642d85eea30710543b6c76d0f91204e406887f10b51efe44087be8edb1db440947bd90fe1ef28c0c7d70f8b21cc3e2478390ce1e0a0adc15b02be00a20a9c15d02b200a20a8c15302a200a28bfc06f04c545f6299841b08b50f0e1d783c2a2f7029c1455179a2f20d3c19b834b15fd45e68bc8b8d06722c4a8bcc33d06a62be28bbd17722f20d5419e8a3ea2f345dc5c6833b14a545de1a78337069a290a8bac1030c720b1a8b9c1fd040a078a8b8c19b033e10b28b6c5730d42192a8b5c1ff040e078a123c235048d45a68b5916922da40d416890c8a2d745ac17382cf05c640628b7c72d0e4a06741c6516d85aa0bac8085169a2d245ae8b582db05e2403a8b5d02705ae43028b4d01b217e0b7c871516780d608528b2d16522ce00b40188f42a2cf459474b80371d014596017803500763a0a8b1c2290781) (ReplayFast.packedGroup 6 0x118c5f9463d8c8218f2988c6cd0dfd4c3e01d8242a61b163c8cf530b8152027c224530983521b8c27352cd845e1d5c966530783221b341bf53058a2e1d5c981c6050e254c06342814f063d4bfe27a81ca8957051c33d84aaa5fb1eec3d652fb890a12d297cc349028a19f418f52f7a23a3dbc0df8fd2a5eb058425a52f389de287a086c67b0d490426086810904294bc611083a10e960d341e052ef876e067410a52ed833a0e3a962c07b25894bae16692d922d149ce3f487f6941708a493949fb93f6282c2318bfe93f7119c23089faa5d30cdc4e847e3829e1a140fc87e3063904d6093813500514b9e8c48474a5cb1dcc3cb8168a5c7162c33a52e180f605c296fcbed09ea2b1296ec32b0d220b2296dc0c903b94b6608182c2a5af11dc39784e6a5ab0f541e984e4a5a706740f052bb80320502950c41b24fd1e563ca81c4a4ff1c94394927589d22de6103845a96d3014c2cb91ca9477081c27449c7938e28ec5b48b7f16f1498639a871296ff08b49564b7b80ca48f25b8c74b25420f125b4cb690a3e28ea5afcf09210e09a48174b538bfe4aea579c4f524912a763cb87f9078928ee5b88b7f16d2271c5af8a9d0eaa17f438986d908ce2d4c5bd8395098a02245798373147601f41ab8ef0a34f1b5c93f4b7f96e2271c5b4851716f3119c5bd4b7196fe2da44e392d324ea2dec54e8b5f04364a243fe87f30eba150c0ff8b79234e2dc25bcc4f316f249845b8c46316e14b4e93a8b7b0a222da293aca9d16be086c94487fd109249d2968cf0d259f422c1349032a59b145c2a15287845a1d7494352b584564ad2965c22d0a324ab2964c3c303961e943fe52c78a3a113228dc7570a350e060c88380833706640cd802887030e741c052c5828a05c2961c7270e5e1c4a960c5ef257f1df443152bd8daa0a2c14a52bb8db21c4a95cc4c501114ade3478742a56b04c40ee463d8c7a1d0a959c0650105140e36b85030e254ac63af87b304954a261d19288a55f06441c0c6cd07014ab63ae8542a5571d2c954c3c30dfe4a9e43687f6a54b1eec40552a3841a0632950c79b02e14a7e0a98330a53b1b8c275529b8bf615b294cc685029e12b294bc155065d4a5602380caa527196c386529182aa0cc2947c06323f14a362d191f8a517062c04452898e960f0a28dc22d0a36150a943c5150a854a162d683f6a507064c27992818d96135293fc41b09d149f62be927ba4e249e68eb85eea4ef08ac09881dea4eb13d492e52738ea20f0a91cc5870b791e563cf8794a46b0d5c1de479b8f361ff2912d1dd0109488630582a0a433168c92151f7a312201a8f7c11f001202ea8f3c86d0dfd469e3089261234e116a8f0c8090f551f2e3e587aca3bb017c0308214a3971dac3d551c583f2214a8dac017010146a63088624a34f2de420788798d9621e28cec14722c5460e087864305911c5e0238716a2c714a48d34a43877248e240ec2eb1039226601a919c912f15e48e548958b0246d2449c57923a5224636a91e6911f02748c1488d876a48d2443d251148522161d79218910308d491243d9878e0f6243fc03d244121e629591f690e700ec8d448678b024712425c23523b921063a891ee906700f48f042ad84760ab2121c23504850f161d783c4853f0ed414f428584720a12144c23905110a1e11c828688330f2c20c431f87660c7a12dc23704b5096611b825885430ed4150429d876a0a7220ac3cb08290c6e1d9831a849308d4124428384720a0a125c23504950ace11d82b2855f08ec1574801875e458a1e0c3af07810efe1d783be877b0ebc1de4473879a11ca237c3cd08dd11c61e6847089ab14ac26a478790021e1a3ffc8010ffd1fbe40087ee83f3212c0fc47a590961e923f9c84b10651e1642587848f37212c3cd400b8fe6002a3ddc7f30f751df63f9877c8fbb1fcc3ee476b90821daa41ec84110791dee420877a903f210440f476f90ce1dba3e7c8670f9d03f643c80fc904f21e4413486d910e2212417c887105d1fa644387e8909f223c4274771911e1dc2416c88f1059208e44788228fcf223c3f347df911e1f7a432c86510d920ee432883a8fe321943f847e590ca1f9241cc8731071203e439880e8eef21cc3bb4815910220523d7c87f0f5d1d7e43f875e902f21fc40b4723912a1c8a42bc8990e452156448872290a7225c391485191261c8a427c88d0e45154642985508f6321442a847af909e15423d6c8570aa11eae42a855083f31ebc0fc47a98f5a07e23c3c7b103f11dce3d581f88ee31ea40fc40fd8f0e03f202ec77100b91dbe3b9805c80171dbc005476b8ed6002a3b3c76700151d8e3b1800a8ebf1d7c00551c3846a15e48e1437f87620dfa1c0c3b10701134e29584d2895714b425544ad8a5a12b2209c3cb0825105e1e5841688230f2c2084475879a11d229fc5290a7d4976114925ca4b30edc92c408b8a66022a921c23d24853e7611f8f9ca40b16b490251ed8ea247b2913c5cf244d48061e99200a4070f4c90152078c86481a8fac3d323e946be1e391aea4e315f48e451ad848246b28f5c3b123d510ae1e9842aa3c70f3c8f1519f879e467a8f9c53323e5117e29b845e87c30f3c1f044e38a66138a217c3d3085d10a61e98428884f0f4c21344598a6e116222bc53708ad117629b845c865b0ee4196433187720cc2199c3b90665)) (q (ReplayFast.packedGroup 6 0x46ec16192d9058a03ac00f8cd50c4e159401d828b109635e43d988170f5e11d42e285cf099a381c6f793938876330a8ddc1e704d6091464a87b90f6e1e3c432840d18960a4c70393511bea0edc1dc93931c1a0bec31c8cd5059600ec00c80f3008246ec0415395876e175c0515393a6a237d431588951ba54e2e8db938aa7231714449538f899e105a9c6c7bb04894d963b2824483cf079c9b2538b882e02ec279916683cf18040f35389813a173c9c3c44f0829474604987b90ef647429b4c5c50b86360c9b48e38a70b0ddc9a25365a6ca4e0e39f872d0c494d7601d935d18514e063788c36a6ff1bdc61b4d8f8772373c8ba8d8e98a30ddc6bc41e783ce35ac628537d807e00cc618537b8aca0a2a72cc0f3076e0ee49a882cb0c7239629bcc4cb0c561a6c3275377812602546bc93691bdd1f2e2e787cb244d4dd68c68288a6b34d642bb85751a314d6670085831a6931460f3935918a14dce1db83b926e3040c165536fa32a05b2993d32715c52d2634d8b4906da36ca9b6c5650ce94dae16b8dd2a67b0b3c68a532187724c8298dc2c50586157c00c82649adf0edc1dc8e0d267a3652628cd6f18a2380470f931b07fe319a051c0a3051537a604980b698a337a4628931b189531466b783fd263631426f4cd6f080a102c6f45369876e4d9e2f080af05154d660f393590772154c12f53659ad6079a9b1c00d07c14d669ac81e6a6c31e3c08f535f8b9e10529aec031005e32f29acc3b926b20f829adc58105be0922998c0f105ba4cc29acc00d04b94d5e2c08e74a6ab207c3dc53538ed61ee29a6c4930a854cfe39a82090906124c2734d6f877245fa6b5c3b9246d354e01d82e902ce4cc2661c5d523e930de2be824b23ae459a0f3cc371986079c24d8d529a0b005c06541e79a0a00fc2c181e7059a359e8e093231015358e04a8d5f8f72353e3bd80ba9a9712bc6a3c06507ed351604e85cf082d30de6af8d4b0f6e21940f382cd1a0a00ec3dc878f023e351c61b8d451add30de61b81e7059a4cfc32883a31a9d351e6828d471ac6160c2c08d53093e35ba6a3cd05046a35146b788731a0a357c01d81e7059a1ee43c78d469a97341401d93551a0a079c166824a9a8b341401d81e7059a12646a985831a8a1ee41254d459a0a160c01d8c839012470261bcd451ac6341461b8d670aee079c1668c830076092c3dc878f1abe351e9a9811e9a8b30dc6b38493080e354a641cc3703ce330c6a582fd1ace4d5c6b7933f05ee351c6a78d050aee0b346b58d4506ee4d341498c83006e4ca26b5d33f1a0a079c166828d051e320c6b592710de61edc432864ca6af0ee434d8d5b830a0dc26a5cd5b1a0a30dc6b38d4b04ea0edc5814d5b83ce4d5c17d8d471a9e0ddc6a281e71a0a0b3461b8d670aee352c13a82450f6a46dc1478d5b1ad54d5e6828c371ace352c13a872d0e7635bc36386a1162530de6828c3726ab160c2c08d53093235ba9a9c1c11a9d30de9a98d6f1a0a079c1668c370076092c3dc878f1abe047c6a781c1092a358a9a9cd0503ce0b3461b803b04961edc432933f26a6358c32886f51a9d4d4e68281e7059a30dc01d824b0f7220248d784931aa54cfe316933f1a8d357e07980f11abe351c9a8c3b70772043e087864305954d3e02283e0a69316248cf533f876e0ee4313862b0596043c6af4c37998634140f382cd1a9e4d3c6a382fb1ade160461b934904961edc4329351267d4d26682802b006e00fc64193491aa54d4637a84971ac54cfe1db83b902060b2c3138d0503ce0bec6b78581059a194261bd34f1a8e0edc1dc81030596189c68281e705f635bc2c082f71a9e0b346b586f3186e1da43db4c379ad634146b785811a9e079c1669217048a4cfc61b534f9a0a079c166861f1ad615f49a78c8324e21ed48db8d5b8bd617146ad8d44a69f353c30f81e7076e0ee41468d4506ee2e04581934d05fa352c1a28137148d4d366b58d4f0e6a0edc3968d6f0e1e1bcc5d3534ba686090a9a4c585268f11041f053458002000c144918105654d0e3dc877b016d1d963b287b4a6830474932864ea67f353c6a58d6f0e6a1cb41dc8d6b0e1e1bcc5c783450306295299ec63905894cee1ca8b54a673024c05d4d5b876e16fc2e1828b015e356a99bc5c524594cd63bb87b4a6670ee40c286bd06d92a4e54a8a93072e2a7a998c11d2342212a997c03b265b04748d08248a63b1cb439d84990d8d2bb62d083f69523219432741e7876e0ee45768d051522351c16281e725b24c7431c8d5f19862d0c5718d6f1102058c1ab932ca63f21943db4a919a0a4c7c5768d4f07722d0c1db8b410e6a1cb41bb8397072a35145a58a91051e1c4c2918b44a65b0da46a55321a6420daa995c62d0c9d4ca6327932590e24c8e3dd824a95db0ee49948369066a341499293230d8a062c2608d67186e09dc2028aed0d0a053c980926ba4d612b2994d3231a964c9c2639324a64f4c9c19f8345146d4c9e510834115cd4c9699183b9138e0dac6a58343068e2b9a990c72d07721cec99086c6a63f4c746a383b905a20b7c6a5931f1add4c8e98e8d471a0a0b5c6a75321830a0da298fc6bd06d54c761db83b9058a4b6431c8cc31ade0bd4682531b87724c66031825c910b0e84442531787621b3442752db83fe081c96d53158ffe215a989d31308ce11844fa53139402) (ReplayFast.packedGroup 6 0x79c66a8b81061a36cc07882dd0076374c5c1824b0a8e15242be8e07272a35e41bb930f0566093c3eb87c505092e0e6ca8cd501e20b7401d87b90f1e04740b183b906d20dc43358306970303c416e803b0526381c146857d1ba635e412583770f661f4c1564b418fa61eca59cc21b25912cde16f82dd19fd21ee07d863108e9110e2c1803f1acd028e3ff887c812f152c6868d1918fe110c04b8b81197a345416c8d1903ce0edc1dc80a31a120ddc3edcb3716722d02051cd1505b203c41e39395014621ec69c85bf1a7e15ec31687da9703152c68c8c7f0886025c6888d0d1702345416d93331a7d2e061db8d150a96343468c8c7f0886025c1468d0906ee0ee45a081e7166e2ce61278ae48fb7079c11b87350e5a0ee432286f30e1e2ce48e682531695025e68a8d111a1a0b3404b8cbd05fa34fc2bf862d0fb634249ca80a31a7216fc6664b5590ca217a3edcd1105fa34fc2bf82cd1a2a320c1bb862d05661f6c3eb87d3103e1f1443486510de61bd469c8d2f244e34949c984cd09ae11d469440979a1a044c04b83068fbb1d3c1e2409781e20b3404b85491b95025e68a82cd01e221ec6848377007a0acc3ee809690f74e5469c857b10f5025e40583d91921015e11b809700ae002a550c3b707722e045c383a3154118a61db83b9154a2e241ca8b82888734340f3830d18fe1cd410486290a9215ec2bf8d391a7e4e54684933d16aa2e146ba8cbd092234a425180fb088634bc27382b119861f6c692881f1bf7133c23a4d7581e200f408e920f05612e169ca8d0903ce0c341db83b906b62e145c04b55a72a34245aa8b8586ee34525aac3b707722d043358b848c5334345aa933d197a18a4641c0fb090e34a2314ccbd1aea320c0f3830d0c5a18a26bad37d1a3f060c0444c83893a34fa5aacd0d01e200f41698b55023a30563c6880723812d5663f8167186201046ba806507f6347a314c2b119061f6a2a5c6290a96346463f8b55059a305469f82fb197a396465e8dcb90f634526bac16302ce020c618487b807a4704405879110f530563148c7f192218a49a88d290a9631fc5aa82cd1a3235d49b98cbd182a363c68a4443888610ec6978d25013a173c2678475230e105a6bacc910aca028c68485c526a234a431582cd1a2a3336379865110d646dc8e74b55a6a20edc1dc82c325b20b14075863916a932369d188610bdd2d5669f8d291a3232f468a8c8d16aa32461498d38991b1cd439682930e1d2d5601e83b705e61bcc6c78b5516c221bc1ca9360982b4e8c437454b8c52152c2bf8d188a9718a49a883b70772346469f863905960b1417d80eb1a5232f401e85750af615242a581e7046e0edc1dc863905960b1400c82cd1a2a34d463f8d39272a342443d8789102e11cc23a84a9099a4e4c692809d0ebe016c5768d1e90f7047c0e084951a5d18a615181e70c52160c2c08d6f1c1a0b3417c82fb1b66374c66a82670076396498787b90f1e047c0e084951bf518a69a881e7076e0ee48dd8c91236600fc6668ca118f203cc3148cb70c7249441658c8d1b96004400c826704921ee43c7811d02c6059c0418c208c5346cc64891bb199a31e49a88ca101e6305401f83b707720bd43158d75049221ec3dc87b70f1e219408e811f0c9e194410b86289aeb0bd49a88ca1182a079c11b8e7a999b35d46664e7b84ce4e726bac1e7046e35d48d7880b1b171eec4394d75807e470440588050f7646dc6ba925105260a3473d91bf1b1535d601f8d751b9609229d1c809235d373e008801f0195372e1db83b9059a0ba416286391b9d35d601f81e704ce0a4c6e5828d1aea17149cfd1c1237217aa666ccf32746333436283b906e2062c9cf53a58aae157c2de53a383ce099c66882e3272f00fc9cb4e5981d63962314c34906b618a41ce8b808c5319149a882a3076e0ee41a4835b1702064425384ed03961e743f3837f260e18a432853a18812310a43dc2f510f609229cfc40918514e7643d8872a4a30edc1dc863905f20b128d9cc910546325466a9251236521ee31580f3079a079c11b83ad0f661ee43db88170f1e219423984752356047432786510cf6051c36584f30326085c3a386a9233621ec02987f303f21d7c04c84d4a4a30b3417a8d6ea3670a4c7038dd300764d446fa83b70772092c3d987b90f6e1ed48c6878f10ca46dc6c78e0d0c720b2c008801f235606b40e080cb1bf610e46f791b3051a35e28d9c5c50bde0e749134d8f8c5646ca648d1bb03ce0edc1dc917526e64b6431382cd05ee324464a8db304ce09143db88651ba6383414988951c0d32a61cb864c8bd317142f44c9187720edc96c82cd007e4c941dc83b725b20b349b9862722ea363c65b8c910ca21bd424b8ca89b1f0ee41db92d905ee4dcc2ab855f22ea49446c7869b273a1a6c1dc939f1b5e060c443539f8c4e1a6c44a85570abe0a4c2de8e6ea73b16f473a40a3876e028a6c7c3b9007e0edc96c82cd03ce363c1339397a72e0922928c3b9076e4b6416693730c4e45d4928864f081231ca6c7c3b9076e4b6417b82cd26e6189c151864f1b1d49461dc83b725b20bdc9b985570abe1a6c2de8dc5077204dc928539b8d42193a8ddd1bb007e079c1359399848e4e5e64187b8a3770a8c1db83b923760b3496c8d6f05ea33528ddd3511bea0f3464a81e70b2e09ac11b83b70772))) (q (q (ReplayFast.packedGroup 6 0x4e7a0a6c62f0d9a0aca07cc06f2509033e50c92f3143501763aa91da80b301140258e8b00ba016474b80cf05e63aea067c04500963a5c079862b07ba00ac00780f91d8210b4266847510421e4406740f9808a012c74b802b0cf1033e6ba8eba80b3017474580f9019e016417a85810c560f74022802b001e49c46e587b3037e205c23a84cd085a124c73d8f2880b300ac07c8e8b0b02033c6b382f5046a18ac02283cd10e622043d987b90f6e205c3c7886508ea11cc8d586510c9e14ac0a381b7035e06fc3a386cb0cf61bfc444888b104e1fcc25684d5012a1dac02c81f90926317a067c0f91d16160402e862b07ba0114025802b001e033c907814c819f03e4745858100ba18ac1ee8045009600ac00780cf1d3e0bac0a6c14d0495033e007804b008a017407c8e8b0b0218ac1ee83df0056004c008800d079e033c123814d8f66205c23a84cd085a3a9c26787a8819f30b461480cf0ada190465e82551d31033e6138c2b0b0208d431583cd0b261a042168ea7012a1dbc166824b1d421ecc3dc87b7102e1d7c3d7877b10ca11d423985c70b96194432784d1029a1bbc33d8d5f016e214c0dd80cf03f11dbe2c9855f185a30a411a82c9058e0dd419283210f963a6474d826b070a3ab42ce86230e851a062c0862b099a11d441087bb0d010fa62de86110d8103e6025804501e63a2c1f4804b008a03cc2c0862b0056092c3db88650ca203e437a87a881f3012c02280f31d4101767458045009600ac2df805d01f203cc74b8ea70ede1ecc8c787c50f53124c755476f8b021a0212ac26b1d5a16f430d86c081f33a2c02e862b008a012c015800d01f23a5c75382350b02025412a87b30d03092c1f4c2f11d4109562ae85bf079a205c3d7875f08e612a41f48d9c81f33a2c02280f90d021dbc6c5876f0b02011407c86810b7e18ac1e688210f5a11cc1f3800d0aba12a41fb82f500ba01140158f1b266609523b7c04500ba16fc3158ec10ede206c40787a90f8b02549c7476f808a11d426787a88d0308d411c8ec90bae3ad207cc045005615e466180f9046a3aea07cc5790b7e18ac1e6868101f21eba340c02b0af2330c02287b310e63aea33cd3330f5103e60158579198601742ae862b008a00341e6881708e612a41fb80f90ebe0fa475f8f1b05ea367c12ac4931e3d03e604a8f0680bb16fc3158045009600ac00683cd0baa17843b782a301f23a5c7648eb501e615e411c809319861f14916828704aa01743d74255808a216c3e4405d879a205c3af847508e6053406c825507d247ac3f4805c81f31dbc151800d002200ac025804507be46cc2f085d50b7e18ac1e682350b021a0412580f301f21ecc3db8c2b184e3abc74d918d0f5e219444a9213245a194432786090d9a1d1c33c878b90aa1fa41bf476f808a012c3c5868101f603cc74e46818b020034008802b009601141ef91b30c5617542f0824b0f6e219432786510e8e1ed48db82350b7e0f343d987af102e157423a84730a5612a436583f7185e224c34084931dc51a0634082350126484c3af83b50c12053406c825507d21dbc3914c2f9dce3c8c04983e90ebd1e2e00680110056012c02283df236617842ea85bf0c5630cc74b8c2f1d923ad475b80f30af208e4049918106f21f14143878b236e1f2644987a989263b123c5c0f30c560f3440d878b0f621d8c23991ab029a036412a83e9036e1ea23e2c55d0b7e0f343e487c5103e1dac3d8847309520fa48dd51818566460499b51b3a366483e90782df05c23a5a907ce9d05ea3ada8d9c2cd0bc217542b2855d0c560f3416482c706ea0edc8d98e971d923ad407982ed0472024c99b8eb90f920c8440f876b1d6611cc02d84a923770fdc75f51b38bc217742ec85d50aba16fc11a82f50b020bac6168eaf1d363a7c99b83210f8a3a643d88597267a3ab2745c045009600ac7588ecb01e63a2c7a0857d23753a2e0228e8b1e5a3b2c0258eb101e60f74015800f0baa10b426691b3102e11d42a491bb9ace3c3a8d9c0451d96012c75880f3005646ec3c491b3023d3a2e022804b1d6200ac90793331d154cf636085bca667025407981bf099e047c3c4918f102e105c964c54f08e9483e022804b1d623b2c8ddc2ef1e1d46ce0df8e8b89263cea73dc5c30ec939662d083f48f531dbc3d44dcba34649c26cfc62b01e606fc2678899a35611d440b878889fb119427c40e791261bc40df85790c5603cc42d886110be205c3c7877b107a219423991ab0232226427e864b05da039c29d919a9b3b0fdc7524d938e6e18926afc58105e2357c1254d7585e606f48d54d6785de06f48d1824a9a1b17842164cff81ca02f2668c095016d02461e680f901221d7a666c18902f60852664c0950b861052661c2f31b1e06f4437878f235532f6190826499231e4408e466f8cde1c3a641c69725e92d0601b80311d151f6607d82d705662d0412547d78fb2152412287b3231a1f4c3eb47d9855e4d143ec8b878f6e090a3e3c03b06ee03c414487c7231a1f643d982b30a92092a5c2d1f723811f5e15782ad0a9e00241444285812e152c14287d7170a110c16b82dd19a12e162c1803f1992364c177824b0f721e3c5c281c1092a367a3ebc7d708852e1608f80f3090a36725c1c583007e092a5c0c3c1166f028c35247d7966e332417a8daa850b025c2a58c951b2a) (ReplayFast.packedGroup 6 0x132a50cc5350a6e165c2ca89999aca15ac70e4779801612746788ce3012a1de467e8a19091a33642ba80392382202c3be8998943333c405882030416077c50c858b0a6633a42678a73199618e46608cd303862b0454c860505c619d435e8cce94e71fbc41087bb198220cc16b8cd2943302541668cc1006e20cc3dc877b133302ec0e18cd2906715dc8e447ef899e21ea3bcc095001615c42e1877919d2123466c80392382200c4058805231e1df49c547798b860f2c3e2918f100648a424c8cd8895718e408182fb0591015e21b8700801712ac70280570016058c2988535093a33dc26586bd1b92059c63587ef00ca1de23f7c5350956381429b83f30ef30fec71144ab8932015a073c62b1b1646aa02bc73d0e56015c70280e70926398c2418e510956110431244ab8a6614dc9018e3b099e14cc29b8bd90a6211845f440e780ae381473c84ab11ce388c65885350406082c29985370926120c24d8e631ca233dc0ef81bf01ce38ec2678ac907ca2b3a073c49b19ee120c72884931cc601cc299853701ce109c2aa934e8ecf14cc29b844f099e2b22073c035236610cc6c28e730b8a039a255c0571c0a31ac2498e63196214c4101820b0a6e126c67b81df037e03944cc84611339035e8c4876680af322c73c857f2382201c43280570c56035c255920f0c9d035e06b84ab8d36002c20ac163036714c40a6c5350995035e67b8e7900ae18ac06b857f2382201c432880b0efa192c3bc85330a6e133c27986f11c7639cc380843b0baa10bc658808d0175015e06b8e790afe4704403886510061f4c405800b183e14d429385331ca20f549038da523d618b43c8857f078e0b8441980f10ca2193c10b8193029a0acc15884f309a60e740a28831106a1f843f7878725f2015c95740d79cf215fc8e0880710ca202c3c888030fa60f1c0058c1f0a6a14cc20a8e5107aa481c6d2823b0c5a1204731848719ee0b8441980f10c9e085c0d982b101ae13d432840d78a6214d429385330a6e30145fc814f0956035c4138772882b39e42bf91c11006205c315847501e633dc20a8779892e398a20ac4151cf11c2e1ae919a882b15fc8e0862b0016201c53988650afe058c29885350c96036e34d84ca801734dc6e58e050016398c06d8e3b0e1615ec2e1803f07b220148db918b1bc5002e8e5800b00120004771880b0f22047424a920f1cf1002e771880b1b96381424b8cf7007a286406d8e3b0e16170c401918f082e1de4728846d082a0f2c00583e51c45482e3a69162801714d429b856b07e635a4027823700151de66e58e05007a3b8c40587910a6a14cc1ea9207091636943bc8e789e3701949054ee38e16372c70283d9007a472a6e5c4991cf2120c728862b01b638ec249849b1b96398c67b8811099e03cc9734dcb8906394424c8e7901b638ec38585e50e661cac29885330926398c38684cf0de2372c2308c0e9b97170c267841091cf14d429b86788e171c2c7718cb08ef303c4170811c8e171de438584851ca11c2e24a8499093a398c06d8e3b099e1c2c058820b24ee381401c80950796286429a85330a6e33dc0df80f311ce2b2408c878907ca1d7c711804f07e51de66e58e63092e33dc3bc8e7898bf03cc176811c8ef3317c01a80db1c76025405d87790f1a484a6e5ce7901b638ec04a8f1b1b9633dc0df80bb0ef21e3490f4dcb9e36036c71d8e79012a126c702857f1b96470278dc03500723c6c67b5265842214d439c85370ad60fc4198855f058d487e01a81bf24270484907c2f31bc547ae2438cf6a3b7324440551cb892e33da8ddc0b1052946ce2998537230302bc2f0842e9e37126c7024ee78c720b226e5c80b0efa02ec0e18de281b7036c7398701086638141fd8e9b1c45036e2f280da98bf06f46f1470b9b96125c67b84951cf2120472880f30926381401e91af10161e4408e870b18be0e946f14c5f892e124c240849519ee38147288e79007a46bc0798c5e8e171c2c06d4eb7893e1c3a06dc73d0e56189206bc0d701b61d7a6cec8650c951c2e38584971b951c2e3008a6119ee372c3858e791bc60bcc73c8dcb092612047028e51007a15fc079862b1b39372e75b8dcb1dce14c4731853314c2033c101820b0192077a75bc49d1d6d3b9e73185310a66372c06782030416378c0f186f71dc70a4c7394eb79cc6372c73c85310a66033c101820b1bc6078c37a80c914c13a7629a85330f913a6e29a85330a6e0fc41f9855d002e10ba74cc66306e53a2e01f93989b97372c399872b093a1c426e5c7330e561c4c6f18e630406082c67b81e10382181450a4d9f8e661cac33887109b3b04746c5d2650ca129ce37a8de2819f033c6c58a6f09ea29ca6c5c4f109e629da6afc13d03c1326e29a853317c213bc5f34c8b807e34da642c5350a6613bc27a8ace98bf487c08c4a1994321cf43958c2f8c021892613c5310a6e14d49894a4781e618ac8e54a198a6a27ac29a8537143211945eb4a198a6214d45f14889816e1ddc3b146fda54e1bf2082c10508fd1f2e29a853301d603cc0788ca51916190c23f47c987aa481a3d4c2f504911dbe64d856b19091c0629985370d031754213467980ca0fca317c7490e01172e33d81470e9e0d6c1e287f90f2e209c43b8171095a101435445c78dc606a41c744d187460e7452342558e961b2c95441b78af6)) (q (ReplayFast.packedGroup 6 0x1de617787789b0b00c46c2521f86420daa3bcc5350a6e1de267bd1a12395015e4738dd911ce487c3b78d2319ee157c2d8857700ad487e4738d59240f018c2a6405780ae47546b3c03b1acd475629a853301d603cc23f8ee2a31714d4299862b0c5a3b8c90385b29afb173c2e18d7d0522389a78dc03b1cc70bd412485b50c9d34de2bb939699ef3c6c9478d58997b062c043454d808202122a2c5b10b26165c2ca85450a9a30e478d8cbd09fa34dc67b85b305be398a67bc5b10b26165c2ca854d18723c6c65e84fd19ee35348c58e6299ef3c6c8ea4cbd8b2e16542a68c390a8a164c6ac8d3705ba0ba42d98cbd1a9915362a6840b19ed16ce29a85370b65462e2a282eb1a6d15362d8920f0b26462c2ca85970a9a126460f454d8a8a16541798dd88a8b16542cb85930b6215342038cf72316356450c8c390a8a483e24d84fc9433062c0228c6a8a8b00bc2ca8597080e33dc2418ee30b2e16542038cf70b26462c6ec920f183e151490984931431484e0e086f501cd483e203849919ed47ae13b8248a3c34c7c12451d59ab232f60318cbca39700ec08e47799bb215ac6a845b39b3215ac6a4454d8b2e16546a691cb1d3a16cc61c8779005e3b8c079854c9dc714d429b8d610ad638623bcc7790b6239423bcc5970b2a353439587390b62307c36386a1138e1de427e81371dc51de639587390b621b1c2d985310a6a044c92384ca8b671cac29885350e7216c42d98e790b66472c8ea8779093233dc74e859511ce38648f080f30b2e16544738d5900c6125450c91eb023e06fc3b792038082021a8f5c545182916ce8e58e9d0b2a239c70c91d50ef24784079854502c604743c687b70b66092469b51e1807634da8eac1831dc5472e2cb85950b26084439c832f23961de48ea8d5923c200bc9218c52a3c3165c2ca91d51ab2084439c832f0b26490c8e587790b2a165c6a691d51b3203c461c854d82ce16542cb85450a9a102c08e8cf70f1e1264437939b183d47562c9918aa397165c2ca8ee30306103461c518b8a6a14dc1f84c398a6a14dc629856b18713b8e24e85b10e5614c429a87391cf31b1c2654d4d8a6a14dc6dd856b1a991dbe29a85370edd39ce1358277187134de29a85371a6d394624e84fc9c77163402493469c4714cc29b80a5085d378e2998537086a480a43dce7f1cda1bdc6f34793869a1d860b6879b07811c0672084cf1cad035e06b80570ec21c04219800b080e34723b0c0d72366002c6f185710ec21de466382390b8a1e4c2408495092633a46818cd9079a39423c9c76101ae46cc6638de3001633c43bc857110f6340c24c879319b121ee2e282391c461bc466c848319d20f3471d47619bc6015c06b800b2366342c24b8d330ec2126c68e47618b8a024c2b883c70072388c6a184871a5a48a43b08803101620141ba88170efa46dc25580bb0bde343c279887a8c971bc43254e63893a307a728c62b23c248a271dc62b2399388e1e39391237248a26f1c00b01ae378c67e4e058c56193a6f1ce9b1c4e0ff424d8e0a8f271e4c1fe8cdc97f74bf46c2405781ae46cc8dd800b080e14cc06b85370baa10bc00f808d001e1c042198057006e002c2bb80b10406082c66c8dff1bc61dec3dc82471066361413a82cd189e36dc0c08bfa9bc700dc05d81c31bad372e08181409b931f4c1574da5889e216c8c78cc89b17239c6914d858aee4752406c577048d035e06b8497101935fe1868d569a6f165c2ca8cb19a0e15ac6914c4984521d441e28c2da3e24972406c0d70016203424983fd19b12b260c584ca901b035c0058cdd11ce30b4249840b19b1035e06b84fc8f27239c2058c2c8ef314d429b85970b2a33142b58cdc89fb002c2008cdd11ce103461640d789362b243bc800b090e035c1e38575007213f43c98e311c8a18ac8e08803101a1ebc11a8d26901b14d429b85970b2a35742b58e148f2700e40058575012a20342058792901b00e43e2880d23811e4e0058575090e317447391c11c32200c8c7938689fb121c27e8e310b86173c72b828f1afd13f6564877901ae002c27e87930816315a3c9c77909fa2b2406b800b11ce0ff470a44fd95921de406b8039001615d48e08803102e153c058872b0a6214d4101820b0e72133c3f7847501d613f46d6840b18ee010c0c184cb19621b1a27ec54f0ef22b2406b8039001615d48e08803102e133c23a846f029603ac8c780950826201c41d886510161df427e87930c961bd42058c488f271a8469b81850816311227ec095016214cc0398043030613f434e86a1088e296c0b7844f0f26208c25644fd8c9e0b340a081ad09fa02d269bc5310a6a036a06bc00b0a6214d46f98e1101ae1a6c3508a731b6d33de29a85370b2e1654645cd570ad637b2093c6f51bad035e70884871bf2133c00580950e561ce409386c719ee37b42028c4f1916355c11b805b1a6e365c06b80371a3934de02181850162080c1058103196133de0c284871bf2025405885350406082c29b856b07e6355c006804f0032019411b8c4f005a035c6cb8cb185ee2fee0f1814081af0f2c3f780fb01ad049e29885350a6614dc5fd8c0709960f9409b8127030a37b44e38db724ca0b546cb4c8b80860604635c063010d307e29a85371ae215ac71541058a6a14cc0824bd982060b22564c00b0936101c6ff4a73830a) (ReplayFast.packedGroup 6 0x1be20b9c7310cba17fc0b99254937b26f49da89e4937b4ba41a7834313794ba697489c69323507c1d083a31321507e4d0839f139150762888444a83707ec2a1541987da01c2a0bc7310e521c3a4fec46113f9505689489ce978b2f144f15413802600840654d05801a3412949c7310e524a4aa08c1e3092e0772a07c74717a51aae01b86aaa81b02aca00540b8e9e0f02a04cab717460e745e95405a80a2b1ca03c397155150169ea839517590fe62d283f89547045455153b18e9e4ec29d9c74f2765500e114821d0446284aa00c5db05154ffe2d283f0a7fb0b6486053fba1c63edc17090be979f2aec2788bce8cbb19749254aaf87260e7c1d08aaea73b294410b8ab6973319f45cc4e158cda385289dc3a1273944be89d83ff225d4fe6050809f04294cf699e89aaa7ef003400780e2935b26c423089aca7eb01a41fa53f3a4d6248a5b2c4ef16c9458e278819322c520a641487fca7cb0d849f253f1869a271a9dcc32f065a05748fc4773a7721dca9f7c51d0e192cde1ad92f10c922cda9f6c5fd0e194dbe08a936ea7d7011c0a053e9833a4f9e15a838ca7a7147c0f2526b847a090419651a38c2a468a3b0c34d0ec146568ca926a8e331c649e94761844204541cf876081730d0c05c53e585724a5a411d04307fe40e238cc67b104621d435446ab8afa091a353c6ab0e321a9a9f1c67b0d514f8610e8994a7bb120c25a536fa6de1a929e6c16106654cf629c933ca3fb47f429f52afa55e4f349ee9054a7bf3fbc2038fdaa7bb0b8417a9016a7b70fec81c53d9856a0c1a9ebc1fb09cd4f5627a83a310014f4e0a393cea7a3081419953cf87ca12b633d84aca79b4abc7c94795842e1e540b653cb8816101481b53c9807e47029e3c67307b6164287ec6f70de643f29e2c5870b123c629e1c171232a1a929e0c16106614efe01f8248a77b3cf489883ff227d20be41787f68cdf147c93b41cf806e073c6f441e9806e00040e7d335048d07360e681e9039d05ce39887290cdd05be0b981eb02dd4eee17a8442a7731f8418e53b78996120425a53b593960cf44df52c5a03a102475c51978cfa465c96253b384424ec61e093af81461aa29d6c06d09660fda9d3d01d274e3ae29d5d1b907b14ea61188214a36b003c8da53a787fe407a92ec02f1d7947c608182c6a2571014205912a900349748f888008213042423f40bd826e0c2205cc67d0d51000605e800101714e8e0328e58a73f06741c6539d8c920d3c871539b80ca0fd29cac62d01e20aca9c7c0f11ab91c5e11e8716a6cb15f49b247d98c621f623e3c2d90f8d1f8e29687e2a71715cc9cd4f21844a3c82325c5790c95363e1798d8e998715e46614cff805a33fa998c03b26614bfe10e92fea58b087c96252a782164a9a6fdc4f11bf547ae2bb91eaa70f00dc123477980761de202ec3b700b935d601a8d74a6fb15ec8b353618ae2471a91ac21f2469499634b9264968300fc5a05307873a4c1a982c6d926094a2610d9288a34f14348d35229878e48a2439c23510e520063a888009ad3015c6b45347a68e4d8449d839511dd4d861cb83a311b54d1e4968955073a23729a2c401080e40da99ecb1708ca2c6a99bc0930b8a0a1a999c41f01be1162996c5870d72495a98fc59d0b3e1d0a989c589269d4be628592f8863b19f418e45058a0a2dfa97cc4772273067c27349f793ee119c2318bf893ef281c23089f69e630ba41768eca9e3b3cc420684011e393cc689c84031e614bd603683f2a5e7176421752e780d208524f4c9e913de118c5ed49e988ce11844f44bc588c62f12894c46317293c861de91ff11193c468948f111e42100478a4f119e2244a620491289e233c8478852c98806410a12cc59704b14abe95790d505ea3eca957c2df05ba3fba894c40d080644a2790c40707f63c82954c1e704d6099c6e252a784160824942c63d059149ae110816ca4cb121497a524384360894110897ca42720e440d51d587260e5454d51a38c2615b28c5c50108364a84771c54303f607fc274873108b5388e05684db0859385639487310e1937ee0c98d8c839308740e44d8d843a072a073c03b05ea039a6bece45236636326aec62d0561354e17a82e11a1d35362778a60996303cc6fd4c8b902e11ca61cc5350a6618dc23f4c1f8c7219d25fdc03b234609223e2cc81037e34ca3bcc2e904911dbe3d785bf1c451a1626792c90f89015e200805684c713cc568405780ae098a321c2f3242516ce07280b484c714d429b8cb080af16c413184fd00ae121c77140578b62098c06b876f00ae30e40188577046a15141e685b3183e18ac3218bfb0b7e388c6be8e148c87098c2d880d70ede14d429b856b052616cc60f862b079a16c413180d70ede015c61c80310aee08d42a28d6d17f616fc2e18e231ab916ce13185b109fa190c25285b28c87015c2058c388b6714d429b8c8a84c7190c02b8c39006209dc2bb85350a6e1de412487b30f721edc3e988170f1e21946a9932d023e490c6a681650ad6098c2d986851dc6102c2418dec8d0b18c4158847326021a1493542638a6e14d42b5805718723a741908ee304c6102c6f68499183e462c328847509e6124c70e464381e603c48ea8ee30c8616ca921cd5907a2015c61c8277006215dc12487b710ca14c429a8d53265a35340b184cb0d361af460f918b0c9d)))) (q (q (q (ReplayFast.packedGroup 6 0x206462d8487185646bc403883b090232e463148198a5614b440c4c758a5614b463a8d21007e32fc70b88198c5620641ec4cbf88860bd42438cda99731bc427b4c758aa6351c2578c751a5600fc2a98d47095e01941ec880b0f7621cc91e8ce698eb01942b7852b0a5a18ac2379189100e47048d7802b007e48ec65f48378b0a15bc2a9852b0a5a389469d8c6f1a8e00fc2578e550c56470440cd1f708dd205604f80a508b51046297852b0b861042238c2750ef111a604a8412832b065468084691c1e00f4204840707f631d473b8e290b42351c2578e5b08e2462440391c10b063502234c1951a02390c63a840d080639dc71485890b4220dc006804907ee32e425780e51cb611c429785291032205423448378a5614a441b8483092639ac65c4e43832a340402294a3197220dc2c48e77080252047144837906e39f4297852b07c210d42418e431cb6170c208918708e1528e0ca8d010a5614a424984831cd739ac72d81bf08e2528690984f8a93f06fc27c44718a5614b40798470906f14bc29585290b1a38ec1f08cb9087a10cc7358e43037e025427c8413231e20daa4dc75d235106560ca949b18ea0fec5bd8e28a93710240cac49b1c1d026e8c6809b051206543af42b18c620ac26e4c52328fd105e2e184168ee7099c18682430fae1ecc2a78dc881db03bc07680f10ee552669b3845aa7970ee43468742a53717dc94d470b843e01e43854d0d815e343285cc06f293542de2dd85b90ad9404e3ae86110a8607fc22e4fafa0260bd416f8fae9dbf42dc85c84051dbd208ea4c93cb104552764d1807b1441526e2d683f4a9333b1c75e83fd1d7d260603f807d1301404e7c682e12025525e2ae85550b79525631e82c4a65316049944acd87ca2ff231fc3e5159918ee31f863b0e8518ce31a86330e850436112874f021a0f124ebca05072e275a910c0dd2441180e34486870ad917e62fc8602a9270d949484cc9841a117235accd10d6a3322256c14709594b8610f92e0a92317b495f8000a91f0084216548d87462ce2a45c5d5085d4ffe1f893ff291316a43a15157844a0f0a8a6d14d22ba133c8ab548782aa06328d0c03b0492468408b548582620782a41c08500be019422e406987ee01a422d548180ca02129d7d3af078951fe3028714a8fb198c363547b8a421c52a3cc52128ef19c438a547586e646c2a39c5bb0b7247eaa38c15506e551ae1b9832e8243015c005411b8242000c08d5353846a09a40298ba1a6a6090a53ec39714f92ace5598ba1073a2f22a04ca7f162a0e745814bb397665022a23cab717a613cc5e6542d966613cc5445403a80643a41fd90f081cf16040734d8f8af2363a661c0351985503e2c19446a7cb1794a1653c18e9a503a974c21f25d147ae01891eaa66f1a449f24b938d2e4f021f4c53707d12e2699b8b9317122efa5c9c33f06b22e4a5c4c347171141f683e947128d62efaa38c35906ba2932a37c74d0a7d51b613782752001408683d90f904d64082a35c35714bd49160089244a8d309eca33c7c10ff12c165408b05072a2c2aa32c0ab0706042c0d5546387f6101c889479b82e21e6c1de54618b4a11449cd545f80c65112a2ec1bf023e002405a545b86b229d2a2ad455067e0d645ce5459872a2ea2a27d44f2897512c13b82692141169e2d3825ea8af0be41994afb94522c2c1a08afaa66f2c74585834315f53b5e76b9025266e3b2276bd457266e099c76b54579dfe09a483f533784e609b48025177a42a45dc99b5003a006429482982691e79400e8018ec904d63b5a801c277200551565e883471715514e5888afd06862cc2a28c07f02e1172e11085caa6bf02749af544f9da63b141358f36a10309cc1349080a89b09b4803544ba09a09c48004ecf9d9e0dc2a24c57f20a941f65148b1d06b62c2a801d00504e2414a7fec05300aa3ff27fbc43f0e193b561848ecf86420c1a759cff71d9e3b1c759826f1d713b3e767827504ce3b52767cecf1df93fde7fb827904da09cc8014ff7a0fa3fdc1389022a0fb09dc134907ca88f15ec2ba9052a26315dc2be8583226151162d391f89d9f09ac76754438c5a1942a20c331110d3b36772826b1d9950fe432943d8c561942a19d4331e163aec1358ed0a86750cc81882711ff150ce13482772111418e1ca94329fb33f642048eaca01b403413882771fe54036806826920c550bea178edf080e3b92a17c40d285d50eea1d8f0b080e3c0aa1dc40d0812442a9a5c093269550e601d8ea2a86f15f412452c18b8a024c96080b6a86b00ec61b542d8af644d29f7c67127dd4e76a16939ca867064459c5431826e2e329eed3dd0995500e203840121c94e76a01939c81471d3c05183c4973319ec5cc542f881242e2858d0b108123b72a16d4030442086c50d4bb397660e5c1d18aaa97672ecc1ca8adaa85711e42654bb585960c1a556cbb5072e0e8c5564bb595ba0e545da54299326279a2edc73f0e7a176c145940d014e0852284c5090e190e6e1cd8b9ea84f11844e154258a2e1132353c6490147028c353542393ce0e944df53038e621ca42919302a84304f40f2541f827a4f4a4c9c993132a0e744e94abb87320e6c55d540f8e9e503a9dac0410195264e1cb83a313250436051810ca5d3088410b8994956b13bc55a46f99f6e42fc16e901a8c07180c2b6465d90da) (ReplayFast.packedGroup 6 0x1b6c36f856c8833184422d4195883212dc20c81950a52104425d84b914ba2fb42348b1a88df160437a82f128791066294852d083206545f144198822065439081ef0e3a14b45dc84c3098a2f9441f8a58832b14bc2968c170d7e106c2088419183611bc5fa852917e62f0c0ca872103de21645fb84c514c60d6c41c93b108121bcc6fe84331ccd11be29685290a5e2fcc2648a6313ea01ec2374c1b8a5a14a429786bf0836305c5f9841908220654261852d0a5e14a45f98bc30e4207bc5fa84c510b2298c5fb835b0dea4ec260bc4b7182e1afc20d852f0a5212e45ff4c178d7e12dc2088529083614bc25d8a6517cf11a459148598eae1b5c9f646bf8832108425b86be907f0d6c9d7483b9c420fec70146bf8a5614a435f84190842104425d881994de14a42958c0d165611a603f84688d7f106425c842088df02246314421882214ac2968529180a2f2c3ae89ff0a8608bc53584210986301a210c35b00f620e220cc52b0a5a14a420c842108de1444602446f8a5e14b4294850108362fca234c35d1071108620c852b0a5a14a45f184ff17c110661ef852b0a4e14a420c846f08d220ec2108427085a003c05483e11832184422e88190a822fa2210c469086211bc20c83d3096e104470183df0a5e14ac294897117f21a3c30886bf0b4216e425d84208d7f14a429589710ada306429585270a522cac2de84c10d7e1b14537863d1b6a46c41a28b9a907711a4237841908220f7c10380ad085a10bc2188e030c2211741f584b90b7920e639081ef03ee1c748cc44518e6e114425a44698902125c23448198966114c10a4469832a15fc23784690872206465c9189100e46bc8e0803918f520660ca8ce7235e202c3dd88731a5511be25b846e90231024634446f88de0f7c20c850709b60f4c2938529092e12ec25c850b1076204460b895d0d1e2062408c811032a20e465c9189100e46ba41dc195107232e48c48807092e104440891af19e920e628584b9097611bc40884db09ae20e460d8527103120e625883fb1c2d20663088819084111be283846e9023141c40848198966114c9d44811832a135c26c84b7092637dc65c881710d2125c66b8c190822380c20c83d307be149c294895d1022382430e868f8b3e1a3c2b648119a02065227cc5a10b79108666493b688331064210842308df14bc29484b717b511a62958529096e2fa220cc52f0a5614a425b8bf9083a2fa2208c41108d2065420c84071a36101c2068c4d2902101c0218cd719b621ca208c49308220654237849b090633bc724862b1972205c4348c6f081a370c9458c6288df10340ca857308321bc463a8469186620ec41e885f10de179c2a7916d18b6011403280830906062c6df441188d2065420c84070bca15cc2d8852d0a5237f463a86f11bee10442578df1081a3134a30881917ce2f8c3ab862488d311a40ca8419080e10046f58e1b18ea38a2234c4070802124c6f54419883211a42038e0888d30a4c237841909f2111c0ca8407192e37c42348811231232e42408df689f3101c0ca846f0832325c2008deb09f2206e2068c4c89f310dc6fe852b0a5220646fb8cb9103620e427c81bf1a752066032852b0a5a14a42578d4b0cf2157c20d8c0508fe13140088082883311bc20c8441087a10cc0ca852b0a52126c2418819103632e46518e491c5e339c23481bf102220ec27c48198a5614a441c8819195631ec27c81c11925206641c880f0a5614a42348e35293e338220cc46f032a14ac2948419196a20642348e3f0862399c24d848319f639540df94a11971206640c81948833065420c8819902246246e3441988de10d471f84191031191e30c87428b6f207c43744f7806e219a20cc52f0a5602742e7841888df101c20083df081a11bc6f58c4d032a308c6fb8481090e352c6fe8cd70b5a35540ca852b0a52346c01d82f504d6212c3dd883f10b221c465e84f70b2615cc32385b6997b15cc6908650984701943158cb9102e21a46118b7b19ae31bc65e8db498df0bb49c54c239972205c43488210f7618ac2b9804319ae3c6c68d446f87c2467c9a78c2300b2316a1efc1950aa611bc2c4858d07be39c4200840d1c4a31bc02280651a82351a1efc3df0b12120c7278c7509263982208c5c30822204c2f343df881a100469883df18b65204714c4831c2d316e2418c5a9a6315bc69884930c5632e441088170f7621a463a8f1b093633ba698c493090634c463a8d2a9c1f1d643124dd58c22520a6e3ccb9090639526c7c0452901362642d91669a8312ec0434d218dea3752237c46f0329317e17a91ea88d314bc295846890330a346c4446f8ade154c295852d10323484204840707f631a471080651a8e12bc727862b08de46244038d410a5a18ac295846f10421e440b18183031633d46e3803d18bd3506041802b2381348640c8e03080237ac2068c4d1a42154c6a384af1bee15bc64b8d1b006e18ac295852d08de208440b87bb10d2398c69dcb7b19ad34862a98d470976019490147c38b861f0a680cd8f1ba932e6315852b0a5a11ba40cc5851032382465c8cdb8f6a46dc2f686f31ba932fe031928c997316147048d1b10e6335c24b8dfd18ea121c6fb4c758a5614b43158c33242611ba619c52b0a5232e2615c7bb10e520de0528028903310241fd88370a5614a463a8c33007e)) (q (ReplayFast.packedGroup 6 0x19cc05b8e690eea171496091d1245645dc04d87af0de61bb43749271054e18242cc878a8853168c29985370852005c8fc46b78cae39b42c08cad0d6e18d420785310a6e187c22589e88d6f025401b82470f721dec42e46578d16195a352c4330d011a2e29a853700a601544cc4657995a1a2c71b91b31b02024c3338dff091a392c1e686568d1732b41e580950cce37fc32bc673095e195a339c037046a1d8c3bb885c8ccf14d429b840b07fe002c0d38e1c8cbf14dc20383fb0812002c70e93a318c9195e2528cf08c6f16048f0943c895f03cc07884ae8c6b002c2fac26b00ad13ae316862b095f368474e8e4a884318ac23a431d886a012406541f78cce195c2b641ef8bfa18920cac421063a065432287210a5e07bc0fb871d0a5a12dc262849909862fd45e18a6306b64f0c039881b1022069e2d083f08347069c0d14455808220da210c4eb084214b4294852f063a2fcc0ca86450e4207bc0fb871d2172115425784b1092a12ec25c8a6517fe17d4408807327860cd41a48b93172917d6297852b0a522fe44b389650a4e168423484e70412488a275c529063a14bc2968bf3097614a418e852f0a5a2fcc0ca86450e4207bc0fb871d14ca13ac5ff849924ca206c51d8b9489d714a418e852f0a5a12e45f9445589320652210c1950b0e163c2a9831d10764e6c408431d863a10840ca8455092a4a8222ac19508421adc31b831d0bea1ca439287270e4207bc0fb871d0a5a14a45f1895d12be191424284bb25f2115422884eb08460fac339856c863b18d418e865f096e1314611465f8a5214ac31a831d0a5a301425d8a6f06ba2caa18ec637084214ac294831d0eaa303a18ec6350cbe21f43ff88750fbe18dc21087250a5607bc0fb8529179a0c74a05465f832a1914390871d0d490c7644283a3072e2ddc56a8bb122de4fa4151831d173518de3ae84208c6b108431a852b0a5a14a4602875b180d18d625b8421032a14ac29486b7181917d621081950c8a18e42fa86350eb61d5c25b87270e4214ac0f7871d0a5a30245e58c070c6e2e04296852b17960cd46118343252e2e5a31bc52b0a5a0e8c1cb8acf22de2eba31ac5290bea14ac21081950a5a3014390871d0d6e30343aa8c0f179a12ec5378b370cbe2dda2fac1950c6e1084394872508aa106c4fa9139032a14b432f85f5096e13143b08abe8beb14b42948be3032a195c32f86450e4207bc0fb871d0a5212ec275cac314ba2d9c5f6835526dd115622b84eb08b5114640c845c884327d40ca86db08aa0fac22889d70a5214ac21089710e3a1c842fa89730c8a07bc0fb8499097612e45378c0d17d210742b685870ce620445bb807306aa4f0a2fac65f0cb6195c25d8b77181e30345378b3717991156295852913ae108436d81950c8a1c840f781f70e3a49945cd84550cbe195c25d8b77181a29bc19e849910364f0a22ac9d70db61084295852908aa11444b88973032a468c22e820d17d210742b6869325f511560ca858f0b0e20ea228c9d70a5214ac210897112e61b6c0ca845508a220e422b8637234511464eb84210a5614a436d81950c8a1c840f781f70e3a114432f865709762ddc6068a6f06aa4f0c03d8a0688a3275c21084550a5214ac4b889732346114222ac1950a5614a42c7858b088a2fa2228c5290842275c29586db07d611444b88973032a149c22d82130e861a2c5f48be10ada17d4a4b91a888a3275c294852b084225c44b986db032a1cc431a845707d62fa45f0856d0ba6126422244218db6114423b842088a31b6c4eb841b08a2081c22a92d716f1114620d84230db6275c0ca852912da1144398863512ba0f4c0ca8be10ad9114636d852708ee139c102820908a21d0c258845c93ff11a42b6842309d11b6e36d89d70a5a14a42958c05032a2f8c20d848508411b6e4eb852d0a5214ac36d8c0493af275c4fac4950329275e25b8543045e065432287210a5607bc0fb871d0a5a275c4ff8bcb14d6130c03d89f5180d275e2a1822f03f60654322872103de07dc38e852d2316275c5dc8a5900f6130c5f289f586b64f0a4ebc1950c8a1c840f781f70e3a14b44f0898709861214501808b26120d6c4eb89f4984714ac2968bcb06b629aa3b0c1f70e3a14b45b18bb90ec2296260dc41b0889305e0d486e307192f9e2d08d46903710242018dea9023206c4088e0296f3084c10685270e862de41e883eb032a14a44ae846917c3162c2c3862496f312d426f84569037101c40d4a3b86924f0a4fad3c3081a4eca4b6c61507d6117241dc83b080e10046f541a3834600a2275c20708a613aa42cc349232d20fea47856c9073115c22c87371033083425a46bf840e13aa23dc45708b21cc451d442189c613943988b78882339ec93843df83524a720cac421082214ac294847b032a12ec25c8818832b108423d84110a5e14a40ca84bb097229945f38bfe832b0f7c0ca842108f614a4308845b08ae081c1e884af0d7e1394283895c88f714b42948421032a14bc5f9852b180a0f7c23d845b08ae03841fb85a117c6141c93f8c2e88f714b4294896b0a5e2fcc2958c0512da1cc48d1847b09c61b6e2838be28843130c25b842109fe14ac296851117c1108625b8421032a1b6c93f8ee28db712dc208852f0a5a2fd45e184c514c60d6c41c807b13e91afe22b845b095e0fac10384eb08d3) (ReplayFast.packedGroup 6 0x138c96a81910e62081c22f894301ba131c8ce88c6934f0f441e98898934b1adc3524999a006513c37b943293130f441ea867d0cf62494641894692e70ad4180496d898a231a4b3c4bf128d259649786cb07be252a4afc20503fa0782465c3d107a6116244cc61108ad2216202912690fb0ad408748758d1a0cb493193b89037206c58d486784564bba42ec3a30c6920ee31a8aaf267520e641c82f10d4920e641c8f9705b63e1a41cc2d905e6406241bc8110661206e54093d5163d206615a8372902316a434b8d468fe30e5c98847e58a1a10ba3a9c75328f91f7e26f84a682933ebc0a445d3869a0cec57c45d18ba2174c3a1435586aa2b9a3edc2fd06e51f5e2aa936c8cc344c4a07903b0ae240e232ac6550cc215b23c5c3a5174d1dde7c982d9202d1dce4d48343134906c60d880ef023d0fe630883f88ed70d1c5a147618d2e4f320a4c14920791d6e00b800f01091c862ee84d908591c7641084728ddf1e3c08d46db8926434a35bc2df05e20bd47d646a58d4a0b7417790c88d4b3f5c16b8fb482d3034c29787f90ffa1e5c3c281f902d206bc07446738d1a524a333c191073a072a326c61107da117231aca93155e2aec55345cda71a21c22ccc267261d152624f830684af1f4c11b862d01e21ebc3af82571ab9151e29a92b6882318f416543bb8fc20c6a1d6c62b01e64d021d5c0f31ace0bbc2a4889887530ecc0a28786874f08141c6435f8e96064c2798b3886271a44198833305720dca188c35923d90bee2be8410856715742b282c927710ac649f893d00510abe46588c900510ab60b7822115390a1e3a5874f17e103ee07d82b085071cdca2f833084a317542164243a2161004882419b847e0a520a4cfaf21960b747ed41178aea5122059c03704964cd4059410f8d1a0cba07bc58909f102ee3a78147232a4f8a048c19b03b9020e6e98667059a34640f383b7010635e49b3828f051a37bc7038c950b8615f49389377006e49ec3dc86e70de61dec706865f017633540d6839d05fa0bec55085991b65020e33382cd1a32079c1db83b901220ddc6ca810f0a9637d49bb8037079a03dc7069251095618e46d98cd50596099c0de80f30022006412193530f72312c3c7811702c6020a07bc27d01220ddc6ca854b01620a5468c803707720edc0878df50cce0b340f3858110ce18ac3dc87b70f1e21943f28d7519aa0bdc9b98db30abe099c07b81490d361a8492d8e00829332a41af40f79a3202441bb8d950a960ee41db810f1bea00dc43387b90f1e35d466a8667059a0bdc6d981e704ce1edc43287b3231a18ac2c083cd26ee08dc32680f70f5e094c14340f785022b82048c6671a320edc1dc80f71b2a043c2a58df5006e024417b9251055a335470687b90f1e35d2048c3b9076e03dc6ca810f1bea0f3468c854b006e4ddc33382cd03ce08dc60c83ad1b66099c12187b30f721edc8c6877b0fe20a0c1448299052e17340a4825106260c443b5809101d60b2c31c8e0d055e06ec0fc885307761bbc1d442af875602cc1d386ef044a47120a4cd1903ce36cc13383b707722bda07bc667059a34640f380f7029236cc133830d048a151c3eb414981ee199c68c814910b60ab401b8c95050a0a4c17e8e071c1a17148e742ad8cce0b3468c824b0afa4d6430f8e068293199c1668d190fa605242a3854f0496000c15940f78cce0b3468c81e70f6646343e982ad1b66052407b854f05660abc004824f05050ab6186877300060ab207bc7b301ee05263e9918d0cce0b349168289050a002417e8635056503de19a87b30fa6463433382cd1832079c1db83ad0a9e171415982af0012052407880f70506335414b8b030ce6312c0c08a2504424b92339c3b71c0e0a4c64a80e5134d199e68c81e7076e0ee433986671ba60b5c3ed46678ce634643338c95006e4dac3524667851a199a352c6731a320edc6e983771af24d9c147828d1bde381c64a85c30afa49c49bb927b0f720e746a7468b84d64cc2339cd19076e0ee46ca8d6f021e152c96c82c51bea00dc66a862711020bd40b18b49265119361cb83430c99199e6288dd28cbf00d40de80ba8caf0e745cf46358c5a38322ccc30d1b2913ae35c9238895f0884112898888db05541dc874325220ccc1b08387254d026e04d8d32885308e4049875e87cf100400540fd8a6a14dc0d3409b813615f42bb8e690c3e002a04dc09b0cbe37fc6f18e371c7639a42e183e70bd6216c43180fd0f763194018824687cf026c32f8dff1bc638dc29a85371c7639a42e185eb10b603f463282690806266207ec09b0cbe37fc6f18e371c7639a42e183cb046a239c70e8c2707ce1ebc24c84eb1cd9026e04d865f1bfd026e04d8c65085218d498980fd0297187c22540fd813631946568037085218d40228537274638741e482350a6214cc20791b30ad6360473480930afa17142cc9271237e216c430918d0ef60a2405d8191184e02144fb804f0da21d7c26a84af054e052c23680fd106116663da91b7237d15ae29985370d4910a62148dff0ad6160424c8e6c8ad732b42148dff0ad6126c678456b895e359c6ef4429995a00dc2c19398813732b432b8e6d0b021adc71b809b2366360405bc0e5039d026e8d98d81012613ac2c0868b006e08d460e85350a4e14dc31a82691aca15ac70e83c90cce37fc07284290866))) (q (q (ReplayFast.packedGroup 6 0x239448988fd049e22ac1d183a5129213cc0e387c712830a54300893c8f8f0a4c3d3c8ab06ea090411e823f200a41c483290a30752426c2e7809d244e1f1c8c68f9f0f6612845c19090838f22ac1d1894909e60e944898241047e0e240ce88fd0de614ac45281c68a5708f411f8ff320c2419c24f84d3888641720e3c23f0bca0a544558375047a071c8009007093e3fec2bd83a91ffe489c8c687c2875300542b4855b0ace158c1d441c7802a171411f85e5052a02c445583750ad209042ad8567047a158c2be81c720de41cc24f906b17061ecc8c6922720da0ea621c883e838f22ac4a4852b048208fc1c4818f07161b241ba819b122a134c41a87a7038e1f1c01d80f101aa092c1d48cf6922b18c49c287d891fb248c1d188d891cb23dc1d188d4886f066c4728437049e23f2472c241047e0e240ce838b0d92244c4558923124e239446c4437847a3fe41209069122623f421b82cd06720b7c16e9075211a3e6c1b4836b0d7625b247ec241047e0e240ce838b0d9222ac47b88fd11aa239610d84f306be2444955443786ea22ac120823f0712067411e905b031e066c21b88dd11d21d2c19f83bf0ff21ff43fa87e10fe61f34980922111ca21e4447928090f313bc25b88ea886f08f47fc823f20b609041c586c906ea21e48458915210e250449e8437087a4214841922724222e0a4a0c21b25552456120823f071207ec1c58725115613b427a84f30a8625c243cc23d1ff221e43788443211a126484148799156090411f83890bca0a54058818f10f225243a5948c90f3090411f83890bca0a54058835f10f202c40c78dfb0396253410b84c5118921e6058835f047e09041c4820707161cc40cd879d0f9a20b491088791282103c22d4913848208f411f838b07121cbc9e849118bca46ea487c23d047e416c134900a921b0cfc929892892131474a3b431786ce254218ac37b062a0c5c8e241ef8eaa07ba483c8eb072a24da482c8b1115e0e544534903a0fe43fc135902491e3112c249844891af140421748c19eba3d4c1348e86915b130c09883728f2b006c00980848a5f0b740e2419b921a235c4848795122a0e8c00d823d002623c4297819b0c3e0214a19452f8f2a2454484890d11ae4a243fe87850f4a22b41d189a712261d7410d83af0162504c1af89111156462c2808907121e150c0c8852f01a608bc0e281f901d205944604795934e244c3ae890d11ae2424120823d047e25942ff8907052a0e540c880b1282623c428b92cd0a864b0c38a88c103fa240c1ab879506660514482490d921a13b44d38b7f122526260648601033524364c48907121222b4112890d1212066c2f285ff122a0e5c36692aa93af448481782df21851a9608982e10d49269e23388ac9313090411f83de920704543388902921b0324486496d830250ca352c2410d4a40d24b3d08d206a09a478748ab835222aa4b2c241047e49624abc01528e6488a1c8c2bf0721204607c88112521254e02280848dfb1d2c37e83be929f0e84563494b80820a52370c0150dba1b8485b494791ea01f44574943914e01f446a493f8bfe1892497c90100fa22e247dc26903d523ce1ce8b60917f087410d821913c522ae120823f0dc60e42452c21b043222c22acc4f50dfd0eae0de83aa87a3058434b93b6879f490c1de4087810e3c0c202910a810f0ffc1fe8f0a8047131c043401d880a439200ac8a5002a007404280230ab20f3c1e88f110d8a23ca452c559098e22ac45288be915701fc03d88aa914b01f445248f39de623461fd8ef4919b3bd41fe8efc91970ffc20590f0804715642638023125e23444d384611199008e011925f02c60cd42ac834106ae22ac479890b041a232c23188fa925f130c2ac4925881642ea485c68d066114fe3a4853e91bf1b6492548c7851a4bb2459cf131e3e0ff479b485d902e21a4a1e48578eaa2d4a429c35106ba271a2b0c2b505fd15662ac85610b7a0f3c1e88f11003a005404248519e26110c76248458192079232ec65d108921261d1835e907749cc983482784161d0a3f7c03f0b062e143f746078b064efa28cc68d0659111ea1f885e87bf06741c443d5846a00dc04a92b087a708d42be85c325fa092a1d3c5831d150c2e163830b04b50ac642e883a83d700c42be8765048d053e15a832d06561cbc1d340278e5e1c3a011c14f12ae007400a802700460ac42fe83cf07a61474222414f829e253c4d3894308ca22ca0a7c14f11be0f3c1e9893f0a320324223414f829e0864459414f92160ed40a7895313121d1c429893f0c0e21244a783d510ae07ac0c8892487ab14ac297894b2316250a0f5c849129e251c10b88c712ce251c0f58965029e254c3a3860712160ed4429898907aa0f4c49783df129614ac4288827279d251e42983d507a624bc1ef894b0326053c4a987471312242c1da86070a56215c424894f124b27d43c38925128e051c4b6492587a20f5464184bf124a05144634965934e250a429c3d307aa1b344b248498c0e053c4a987471312242c1da83d307aa14a410e84f50a7e210c4248853262e2592303c90b07a20f4c303860b08ae250a0a7c9f50986253c3a489d7129612e44a3890b076a458c0a3814f118e2494346925f292527d648580d11165275e25c89470986253c27a8749127e242c1da83d107a60f541ef8507125e) (ReplayFast.packedGroup 6 0xe7c461900906c2245a0b4c241047a47b418883350a3224e20a0c19b115e03443e880818f0a251c07440758282071c0cd823f131218049a38295016201d446e88ef114e1d2c068822507861ff43c283a880eb071c0cd8141131205a411f8601052a02c49a38081114a01d449d88b9032203440e482af01d2243c3178d45102617b2157c95504821e043c1879f0ff607141de8113066a0d2c17f891e8393066c03a88b901a2071c4aa88a5028226240b4823f0c020a540589347039203a43c087830f3e1fec6fd923512f2131446941c9925e01d60e38141131205a49a38081081e01d4458807d033622c4068892d0322229411f8601052a02c4074877f0f021f9c3cf93070cce071427684d30f2a111403bc4991e1d01d645281c7033605044c48169047e180414a80b1268e0204944835f0ffa1e1403a88af01a203a448785cf013a35143b6828880eb4a243fa87e70ffa1e143d2835f114a0f2c0cd823307d2064423d9307070213d40e2809d1a8a22dc078880f01a203a403b80750ec505a69a388f7120223d446a83e908f613d447f414191f205040e3896302d2072449e4169927a256c0b4895d250e14aa0b4c4ef2491050649e8963038e23e411f874b02820a540589413035a14142458397077e1ff43c2895d072e0abc9244141838e0a4c00d80130392021421b4081838e05040408169250e23720b4c169250e4d1a0b4c169250e23ba0b4c74b03361e540b488a701a208948ab87fd086e1e1405883a9928603a20b4c0150f2a15a42ad8567047a158c4c48505107e42148158f0704d223e2040c1c702d202020e4c4d512c505a60e49347047e26240b48295075213561cb893082d3258c1cb8168839307249a340818282020446e81c9931224f2040c141010223bc0e4823f07520a520e4c0c912c502060a0874b077e1ff43fb878510da072426a80810162152406482af12b918be11e92ce855f13b40cd80250036008400984ef0452256c45a819f01a203a403c82af0ab308aca42454991d6119c4534081828208fc14a87c702821d2c1df87f710da072426a84ed03ca08fc14a801b047a004c30f94330262020226ac8d5131223e21dfc241047a0f0c1df8a0b04420cd447f890d119d07263a58141038e08fc0e486ff0bca0a5492488eb01922572245c16911b5072636688db131224c20b4c0c9126105060e381ad268e05a42458141032224b457989368283071c0d6934702d2122c0a087fd11164a244a681c90e92087427a91fc89a71914120811305c20c1c48c4141838e06b49a3816909161e940a087e70fea220c94481c9847e24b44a686cd0e924bfc488855882831e940e381ad268e05a42458141129a134c97f41418f4a090411f92890fee21b40a0893709ea4bfc0e480b102260a542f2862f0c8a0c1c48b86b70d4a40420a0d2890fee21b4983819b0d9a086c3a587850f4a08fc1f484f511fe050437d85e5052a02c445b80d100fa03a20a0c3e909ea25740d68025047a004c32284d5123a0a9416f86490d4a24a44bb8f8b0ce6050226ac6450436090411f83070226071405886010529122e0b481c7035a4d1c26a848a8a5708f411f8795282650cc30f8294891723d42ad823d0ac6122a26ac55b047a158c23d88f709171e54245943289a708fc058894088f7086c3ae823d25121ff43c283e909da1e5421b80b10a8608bc23d94330ab6158c245c4c30b7911ee0cd88a9117a034403d80e8886f08f411f82950c3e1804a1988f887d34a243fb886d0e96064411f87f112222ce20b4c1c7035a4d1c0b481ad120208f43ca9433125e08fc7838f090c3e0a5421c941282d3090411e84ed086e24ac3b0816912f213c44ba896307d225a423288b887d313b400d856308360fdc23d416992aa05a44b483b91202090400d855b047a158c00992ad03fa08bc199832b01021cbc1f4943282d3090411e876112de086c480819b076a4ab40fe822f065622e44698335246a01e40a38168886f255410d8901033608f4127833f210a0ef43fc87f50fc21f34980922112de25a421b89750836258a21bc4f1096e25e20e3c19b048208fc455838b0712244c3648725031e07ec0ce81c712aa2404495897511de0cfc10d824f086e122c43c84d4891720c441a87e10ffe4c048f683c512de25e43a784bd12f510de0cd81c71202244c495824f12aa090411f8389033a23bc455897503f60e2c3928375047a103c21b8295105e0e7c48f88790f4e122c8008949231a216c9be8ffb09421522245c7a7048208fc1ba823d091641842958645060e1284269487989da13c42a18978905f08f411f905b1ff2422c245d2270afa46346c44437838e0ea63008962838f090411f8389033a07ec0c7838b0e4a244c0cd843711ca23f412781c711ba0cfc4b283a90526090411f838b0e620e240ce88dd0e96103c1d088ab040e0dd424587a70de614ac41788eb111e1194453482f833620bc1e287f50f9a488422d88e2905f088426288ba891723a42b48025047a1bdc43c84cf08fe427a1d4c3a1033622ac474824f0526122c1d4882e89170dd4120823d047e426c7ff905f20da1bdc379857d0b8a426484e89150916425a4b2c241047e0e240ce81c70f8e0a52417c54311d613bc420882f2501252611e823f1fe6489c7ff47c78c0223820e3c19b048208fc1c4819d086e)) (q (ReplayFast.packedGroup 6 0xa21f4c7370e521b1a1dfc23517410ece2d29488802b005432a43a9802a17e20fbc01503ed0e4600a845486fb00544ff437b802a11a21bcc0150d1d068e00a81a2812300540484377802a51ca1afc0150c050c7600a929e8637005485b4319802a4a6a0b9c01502e50c5e00a91a2826b005409a4315802a4952188c0150e2d0c3e00a920c855f00548fd4153802a054a0a8c01502a1056e00a815a8053005401442ab802a15b2154c6f10bd90a96328854f11250a869c88b550c950a6e3aa893e853313cc83d4281a5923b1a13fc4c306e5094e25d8698847f40347668eb4846708843cd421d83ce34d41378d1083e7082441341ed8dae14220e5c1a10721071e1b1887c838b038432641178b06045a0cdc57708e1064611484ae831f029418e4169806a51720a0c037269503761d987e281b30e4c55d40d58bfa509205cc74f017102062bd85e680eb14849614005800a119c040400580ea2624002407592ba001428d8074810300144c488b4804b01e4074400580ea00143ab8563047e17fc14a94130a2e1c4c38a873109d61892010c22f0a85006e3ab8502800b0094002801b048208fc03a9259033617fc14a890501620084483808111b623541bb824f067e21043fc87f50fc21f3418d871f11190206112819b01a20e5447a884101021ff2010c23f00ea17fc14a9413004a001400d824124b21b9c0cd8021047a253446e892d11ee0ddc1cc824f20e23fd42f6885b10c6463c3dd8b8320d60c7421f906d20de13c46a24025800a090411f807524b2066c1da823d004a03542ff892311ba24b40e388b10ec20e64068894512320abc06c836106c623144a881472415036603a824127e60bfc18084a3258503564a68025800a090411f807524b2241c03a85ff048208f401288d911aa0abc624833506b214644764025847e01d42ff8005048249641ca892111ea0abc6168168800b090411f807524b200940a080051242236449187510eaa17fc14a80b120c613b427887130dae249a002c141031e006c120823f00ea496400288db01ba24b4120823f00ea49640cd80d5049e23d206ac241047e01d492c819b1416072c3fe893103e6034406c80d50f4a071206ec241047e01d492c88db0282006c0cd823d0e36182c14c89330bfe24b414a83bf0162504c3fe87a5111e37ec842841b1269001600d80750dce066c1208233047a0a040c890691ff20aac15280dd0c1217fc845857d0bde4734431800526450376120823d032241a4152801b06f60de40cd82810282063c29483b503da037415087d1043a07e43a68145061e231483a8317123108763e887cf03f20c6439140dd80ea0374302893c81bb08f40cd801b01ba3fe403a86e7004208fc14a908b0afa17bc42d8863231e1eec9af8b83210a0c7484141ed848208f40c8906905520aac00d837b06f2066c13f8281028214a41da87511416072c3fe87f501a203643d2884f0d0607b4845823d1ff215f40a0818f003601d43738233239a22740e288a083db08f47fc8075046618141498f5f006e228444441cb941647fc15041918036066c1408141031e14a403a86e7076a0904119829904a6072c808821d0ea2282c3fa829b03da06441be8605113a213c863867f0afa473214dca0b0fea1f9c0cd8253049e01d41bf86cf0536181447c429b8482404403a86e70466431c2be889f239908760cd824f11ed072e0cd824f052e0a6429483b506f20c543a888f6831f08a410e88dc82830094494801b0336090411f807524b224dc0a0818f0502228c3738233047a0a4c47f824f20d23fe484582ab0afa22dc4a691cd067e18247904193a4f2092a0c7c19b047a3d7c12788fe828301d411f80b1052a18144ae4025804a2534475895d048208f43b0896b0a5a086c11f807524b224dc0c8819b0c0a0a5405888b701a205043fe9157077a1d3c19a851912ed050603a819b076a090411e87a503f2072c0a18140804b090411f807524b200940c781ed0326236c453819708ca23a48d388e28327063c120823f00ea49640c88193115e24d423291a7126507b6120823f00ea4964498819111c1071e496819111b900960cd81c701a222c40cd81c701a2229c0cd801b038e282c3fe87a50fea1d4414b80d501b203440f68529038a08f400d819b052e35441209069053603343b083b9047e01d492c83b5004a158c009893112b20dec42786770cf60ccc9dc8961040a05541b191931192246c08a8f9a838b08f47fc824120d201d43738233047e181414a908b016217142be81c5113617bc078803b236e1d8a0e3c529048208f403a819b076a08fc2ff82950162504c15781c7062208743b88143066614749614311a49223720e3c79d0fea36340e342af80ea090411e856309da4b0c38a8333277205540e4c6711d31071e50588dc82830ccc27692c28037006c4a684671161006e0a08241047e01d492c801b072a23ac23389048037050411e823f20b6402c0e388eb11fe086c133801b0779071e1148a0b00371ff43d2823f2016090485480750dce17fc14a90b5016215f42f688630f76006c46a8245032214ba00dc23f0036004c48780851db90506120823f00ea496449b8241047e01d492c892d048208fc03a925911ea066c45780d111b608742ff82950162050414e824f124205a43fe878501d2243c03c826904da) (q (ReplayFast.packedGroup 6 0x2b22027c04f186a001c24c8d1d0d6e102c00546b79a3a30d407e83ff1a451a2e1228c52809f013c00580ef01fa1a2c35b8ded0812314a35bc04f001603bc122868b8932001a027c00709321adc00380570a6214d435e84cb02c6062c345804f06171034627404f8aee015c13585450a6a14dc1fe93c9272e102c40182cd18a631043de83f30c72013c00c830a8d6f16c472880068cff1bdc8b385e90cfd1a0e2778a868c3b00dc994446b8d8a356a122c3fb0806313a077c18b0a6214d436284ca800f03bc30f800681df001c23580ef01fa38aa077c46b048a001c077861d01fa126c66e4659882e0024210461d81fa37b2077c46b000e03bc37880fd1c4d03be07785812792201c43283d708d6001c27686090c3a191c253461d9d3a03f46cc46098b020b7ca21446b81de091400384ed0792149c30e86590b02191c66c8cc5094e4f242cd846b1d3a18243168cca8cff37cc8d98d7a8c13160411a8803100e1ebc432865105be09642e185c50c1246cc6b94659800e091468186478a6214d43628a728c3b13b443d80ef048a149c30e858301a600fc8e08803079208d427686f11ada33f42cd84871cae18ac226876f0889187670886f11c15149e293849b19f9149e1e482350e561ccc276870d0a6a14cc29b857d0936120c6818cc519d21bc42cd862b0a4e2b34604452799d2133c67191b3198e17148e643b587ca3002077c245000e0cd46a18d071a7a33042bc80ef046e0ed42938d270c3a0f2c3d788690c961a6c29885350d06132a293cd431a7a1bc407785790a4e3a6c6914527876a08dc3234245800e09146a18d071a7a15e411b86f1076a189c2938d271d36348c323c3c90cfd149e6a18627046e34f430e85268c4f18ac31686b71a5918762cd80fd1a45149e1e583b51a8615e43d587af103e21a465888971a5a3a7432343b58b86171469391b31a150916122857d0b0239fa122c007048a14c429a86c5099603f40c58e2b080631da122c0070a6214d412286c50996058c440424585ea00ec1228d611ada3a746a4862d264a225a122c2f50076044c00384ed0a6214d429983b5094e091436284cb04d24e940b1818b08fe313c075866e876b0bd401d83b50de2149c44b854f0325182629a85331b361f24718452785ea00ec99243b58906395a003c73d0e56001c31242598a6a14cc6d487c91cad091627684a71d3a19349cb82491c22382c6cb87b70de218b43b440079ad20a4c003410585e209143db87b510ca46dc328854f239d03be313862b020a34b2076c73d0e5638ec3124007801618242768203041618740038c8101ae06fc08981df01da19641f38d8a81db03b42068c3481db14d429b83b51b15001e00584ed0a6a080c105853704d6001c65d80d7037e044c0ef84831cba03cc07680ef04b231dc4738e2b076b2a0c1f28a8484b301ec0f440ef8a6214dc50d8461142d03b601b816302321e343db8246800f002c1358335000e483c06ec2f500761f2c124932f0f6e058c43284830a6214d49bc8ca4800f002c135854509da14c429a82030416149c06b81bf006e044c17a81df17f6092400380f101de1ecc3dc87b70f7a1e3c3bd886504b2096c08d8169076a034410f80dd01da2b4464286528c3b002c30484ed0d9a09ac3678e111932035c0df811305ea129c5fd8e9d0c391b3e366800b0c123a2a366c4ed1a86347464080d7022621fc25386b79d3a343a347c9a1133613bc4ce467f8b364732337d1af007a476a303c6070b064a949e44659849a39cc1388c348c171f1466045298f9237021dec2210a510ec60c281978d8a0dca0b6c6f10dea3792069c4ed01a61ccc39585ff0e25034e06986b709da080c10585330a6e199c64d865903c2044c098867f0446051c0cb816d0f2e1fe434792f117be11944f941978a66034c33384ed0406082c0f081310cfe1adc32c834d0d1d034e27687330a62080c10580d31752065c33788c703c5065e399872b041648cc147871281a714c459e85350a622f8c35b8b6713de034c5f6867b0a662fa436883b10a6e2f6c293860b177a0e4c112834f0e9e4c541e040d38a622cf4298853717b6034c2998be9032e0ec435b8b670a6a2f8c293860b177a2c6c1c9822506960ef479087fd049a093c0fc8b91028e19cc52e46b789da080c1058d9f1abe19ba341c68319811a964f984ef13d91a3e5dd84ef17811a0e0c28d128cff353452d466f8a6214cc334c66717de2fa42798ac28ccf199c56384ef1581199e27884f517d5196629885330a9315245b546559cba0bd4696464d8c8e340c66082df1995191e6a98dad05ba350a317c1c11bb918760788d968c1315cc2bb8d428c073a746cb45fd86620ccc1b082c88bf313643ef421da5520872268c4d114220e5c50945ef872e20022eac6210c8d17363348659055515b606f80e102690eb61768167075915a62e382ca8acf161c35d8c1e8a932d945b3452f953613cc5bb452da8e20cca295c3f71e2114a60a387928a17032433745099a8a463c8c2450380da4b9a26ac1a90dc64f9a269d393085a177438944af84562e340ee44a3849a49042d18120891740d4170901088f7038401444718a3a1c521ddc67d077511a6285819f0ab10de621985d50b1a16841f0800d001e0fdc216837906f6187222ac58105d609d42e6938a886f158c2d185a100e2) (ReplayFast.packedGroup 6 0x15c073862b0a5e14c429a820304220634265869b0ad6192c437877b04b603ec67191b31bc6331c90a8c7c84b7013c315853100b614d410182110936001c011818d09961a6c62b91b3054230f207dc00702ce36f48d98de31aee485464740e79ba2096c68140b599fa059c6e6405780b61264395873309da1c3402782030422126c0038023031a120c0698531041614cc29b80cf03be10d402b82910de21c044fb405780b6126c10185310422001c011818d0a6e29a42308a76809f080c108805b0936001c011818d0906126407e84ed0e661cac29a85371c3233a46e08c5d02ce013c02b870d14d20f94536405780b6126c2418ce9000e37040118c5d02ce080c108818d01a613b4105844103be32940df80e512f9013e02d849b090633a40038dc1004631740b384991cba080c108818d01a613b4298820b0a661b9c37880cf1cae11040ef402380b6120c0118d2d0046013c07d856b00ad008e069805b07ba0f6c01184830936126407e8007016a36ec7158cdd1c323564176803b009e099c31b40b581a6016c1ee83db00460ed405a8421009e039c07d4421800e016c24184991b8239746b08e570b02099c37881051bb902d61da803b01a6016c1ee83db0046120c24d8499000e13b42988203041614dc2f28441086603ec0ef8dc10caa39746b08ca51c62160413381bf012a113c1248acb0f72119c3bd80b4876b034c02d83dd07b6008c241849b093233a421d85268047018c011925681cf15ac02d84990e561ccc27685e50e1a001c0738dd11c8a35f41748de30b8a49f465d40e781e614c429b862b05ea039c44b8869102e108423984f1076915ae02d84990e561ccc27685e50e1a126c07e80070a6a14cc29b84cf17fa30241f28dbb1c563374176862b196216dc44b405780b61264395873309da03ec2f2870d009e016c24d80fd09da080c1058d231a4e378c0ef860b00ad03ee027805b01a603ec21984131a4e013c2098d8b09f713b4105805b0936080c069844103be15aa21dc04f0826016c24d8cc08827034c02d84330882126c24c80fd000e10ec6678cdd1a0631f467182eb0b02113c2678095287a4644209443b89da082c02d849b0406034c22081df0866126407e843b037e039c71587671c8910ee65d8c9f0c56160417a885d196103ee027805b093633f407e8e2709321cac39984ed0e1a034c422805703823792027c05b093203ec71d804e81f710ec37a80fb00b6126c07e84ed0406082c0ef84fb1bb6348c2b5c60b0ecd14be02d8499009d13ee02d84990ad6013a21dc0fb00b612646a140fb80b6126c24c800701a613b4101820b0876077c07d857d0b02052c6e88cbb1cfe03cc01d82e9037e10cc08f8e45024e1e2221dc05b0936034c0038e3b086a0a4431586f119fa373472080f300760bd46588821103a3242148c05b01a610d424c85310a6614dc72284cf13ed03ee02d849b0932034c1ed800701f6058c26382911ba2340c17480f3265e099c92b8d70852313b4105805b0936080c0ef86f11102052e02d849b01fa034c29885330a6e337467e843319c6133c22782910ecd049e8c788170d0903ee069805b09da082c24d820303be12641ee800704221ce48da924518d60cc407d830900b6126c24c85310a660d24163864c81f7034c27685330a6e1594217814a80b7016c24e86471c22049c02d852f0306010c21d80070c8e121c6fc8db7093a384468e82eb0c5614c429a84cb0d36160432788690fa603ec6e581ad10d646dc437883d0a6614dc27d84cf1be646cc6bd85e91c1646d4a45443b8a62016c29781830a6a132c34d849d0c8e38442438df90c5618fc06984ed0e661cac2998537059a34742c0864f10e221ac3dd91b70e22375c37a84f70cfe3264705843b1be6133c2278bfc81f736dc1088739065e365c90c8d7f01f514be02d849d0c8e38440038db70a5e0bac68e452f8c8e313c02d849d1c22121c6fc80071b6e14bc68e803104e618da297c64700b612740938e10869314bc27a84ef15310c366e0846f1b61016e31f83fb00b508ee8d788030fa603c411d429189ea2fe212dc16718ed08ee316938f0afe46bc337880706922a4202dc211000e1ce42768599094e3a74197863f079214cc29b8db719b238446cb82ed047603c431686b700b6313c02a8167023a1e243c7875f10de023444b8e0b291637cc04a809d19320a446bd405b81e2001c6db82ed0c7e48646ab859b00b60c346ae87d50f7e096c1338d1c8d6f336401d8d1c8b33191c68e864719b212146fc80f3000e36dc35c85310a6a0ba4265816323964cb43c68d570f6e1662317d1cb023603cc317464787f618fe07e80071b7637b431f849d090a1ae466e8e19007a03cc20a864710161e4408e82e51bb1191e07e8cdd007a034c1ec86011c4d18fe07e8ded000e36ec2768e2b0afe18fc2538cdd1d3a46bc1768d991006201c078862d0fa62194337938f0692193a31fc57f01fa121c70c863f0c8e47044038865287a1bd46ec464781fa00cc68f8c528c7f001c6dd82e71bb105b606984ed0e661cac9f640578a6a14dc31f8ad2809f13b40b6887a800f013c0058007049a015a027c007009e034c27685350a6614dc36285a30c8e495c9d2949724b61624253847f003e10bc222404f849a1d04399872b094613ac09040078a6214d4003804f0d7a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x254c03180450b1217442de859f1486186c31184c500c2017c2d88073076e0c4402e820b042a16dc1c385d50a5f14bc8b488bf0a6e0f9454d45d5826e0c0a2e8c4c7011114be29b83e5178a1744a0a824f0a5d174659f8463137514be3a5833f28d20f121f2c46708c226e44e689df067e093c2974299853227e44e789c5140226ec1f2824f067241e214cc46322522cfc5b78acb049e0ce414c45b78b6e30042318a0c8b6f119c4fe44478af21bc422382a88b3316f4a4b820b076e0a2a2bac3b70dc2016a093c0f3037e00d40938789023d034e04a80d28aa315e42e183cb099e18ac3d88551101e462432c456b889e1ad20d2c1a5034200a22a2c611008a520a29bc9ad08c6119c591453582b20442299c1ff2545122e4d2848b1f1514c620492088a5f09eca3391ec8a53108c36f86bf08bd149e25d83d08a073e742eb844889fb11dc283930889f716242de44918b064f22236c06b00ce013a21dc207240245c4309845c884300d40df91aa882b0b849c744138156013a208d17915c6271c1a18ae6800f001c28143b3800e0eca1bcc00706f10f9e00385d4876b001c4ab4349800e525219dc0070ba10c460038866861f001c2f8430d800e3332185c00708210a86003846c8523001c942425b800e4fe212cc0070c75091600386328477001c9ff4215800e4892108c0072795082e003931e8407001c911405d800e01720d9c0070c7905b600392ee829b001c8ee414b800e2242090c0070621042600386c081ff001c18740fd800e1ab2077c00723d1026e00380fe80b7001c3a1404f800e0852011c0070c760422005c0070a060fd2003c04f0136002c003853709fa4e8c1fd8cdc8017026c01e800700b614d4299853707f6101c33c800b01de008c6dd8e2b0afe46bc11d880b100e36643c888650f923864079862b023a193c34d8414819f2f744f8846517d9026e067809a81f706f4059409b800e239c6f6809b00460f9c07780ed8112060c18440d3a4e200dc9a1409b800e239c6f6809b07ca034c02d853708ce270a04dc00711ce37b4069805b0a6a14dc2308b6c800f001c04d849301da002c203830a81db001c04d849301fa03b41228dec81db03f4003809b0926102434540e7887e4d2206ec43f233d035e1ac8aac81a7016c29885350a6e2dbc1f28b74819f001c249809a816b09a4123405b8046016c6a18de705de013c681405b800e026c02d8d1705ea125c669405b85e20bcc0278cc080af003495d404f800e125c04d4023800e125404d4007800e015c20a804e800f013c0b1853100461ce4003872b00b61b1c0a6405b809e008c27e805b02ce002c090826f093202d419d80d311ce033c2008dec819f008c0058575272e033a069c0230016313c69b8c34816b001c39c821100460484126833100b613f402784ed0406082c0f080b5069a2a8a05ac4ed0406082c0f080070e7208440118121049a0cc402781630a6214d429984cb0cd6198c1a48b4a80b7001c05a8db70046002c2058c4507fa016a05ac04f02c6008c003872b0a6214d439c80fa809f013c24c8007016a034c011800b024209ac06b857700764e646db40d7816a001c39c82110046013c090824d0662002c0698577046a151427e80d7094a12448ba8c8f1b6e37046c883c727921fbc31888030ede36f205ac023009e3944011804f0242002c069826b0aee1de4174932f0f7203ac3c78c390c5d013e011800b01a615dc276804f016a09d406e811305d24cc425393970c05037605a80d3004613f406e82eb05c6379a06ec0230016034c05a8275009e1ce4003872b0d8e15dc2988533272e384435089c7026e04f450e8a7109e229d205ac04f0046002c0698577000e36dc6e8803f2792202c3dd80b51b2217d49ad40b58046002c2bb80071b6e4f2440388651ba214d429987c90619013e0698023000e126c27e804f1ba2037464780b50f1a1edc43940dd804603b2027c023093613f402788e70016034c2bb827505d2066c998932f0f721edc079878f10ca046c0df80e701ba1a8471d86530de20962027c0230e72001c39586c701a6013c0058c4518ee0bac35089c7036604dc92340fb893239e205ac0070a6a14cc0df8035023202d407985291b21039e715802307cd034e06980230016001c6898d1d0932350c07686271902035c0df8c6f05da1bbc43740d38046002c0278c3511ce033e1fe8d22816b001c078811d05a60b846e8405b91ce36ea027c023009e13f400580070936016c2058db680b7008c02784fd0a62015c29a84cb026e126c24e800b016a016c175840b1a39016e011804f09fa126c24e805b001502d6011800b138e1a8402dc40b1c21015e01180070e561ce424e86c6809f080c1088073000e044c0c6802309da14c410587390a66013c3a981e1019d013e101821100e6001c0c681b28047001c06984ed042214c4101820b0a66016c24c849b0046063402b844103be03ec02780e702da033a027c0fb09da082c02d849b0406034c02b844103be10cc027802301fa314c62b80b5184903ee276820b00b6126c10180d300ae11040ef84330bca013c07e8cdd19c6052c20984fa81cf13b4105805b0936080c06980570882077c219804f01fa001c0b38dbb1b7a323c05ac1bf0ecd015e011805b0936001c02b80e7016a31c2073c04f000e016c24c849b0046) (ReplayFast.packedGroup 6 0x23de283844c91c3477c47048e991d223ae47583a107462a6a47ac2f105b640521a6c8f5069a0d2c51648f594720d5c57848f3978213d455848ed865e49ac0a947f18fe223b2477c8ef11e60d3c4558b1c91e72c2c1a98bbe91df2ba44558b568fe31fc41ab835d17a123b65888b3106b628b2475cb5d074a2ada474cadb17a60e7c5be474d8e9a2f5218ed26b06391c5e38b90de82b7167c2d084cb02b612d423c843691cf042c02748c5918a2eca472d0d907f6436a471ccd1257e471a470ca4d067e290246dc7590d8d2316a0288c491b3236c46c486790ce29521a0c3411461237646e88e116ba0e645d148e1a3aa0e7c5a848dd956e475455548dba8120e8c1ca8b0891b32a3453e8a7e91ab0aec1c442bd857a0e2a469cb3315120e8c58848cf8cda0c523c5c8f31699036606c878a917b22f478447a9862a1ea2464c00506ee1aec92547c786ee1f1a463c0ab051523165cf8ab1073a2f02461c2b1281122f688e8405222122ee3aa8713092a1f1a2a3c54700b504261bb81089173203c21c84a6916f1d5438948b588da47e2458c4cb090e320a19dc19f067522be0a28b70905320a41e248ab86960d644e348a98db21f1a453c7310e2522962008f24867708240f9819d0675228e451827304da3fe2451cebb04ce3b42450c6b90611227644e889f913e40c41398f0a913f09d413c8eba913b437c80d82771de121be437901b1ff209bc818486f90de09d4133908882673a847cd82691f15049609981250051226e24d84991da9223e0f3888f04da099c6184893880640da448d0eb08864092447c1e7188609a4688488da4123bca445c4cb0d2e4f72444c4950899220e306860f0b9a0fa243ece1510f921fe126825f0947079c251487da5260c5237ec6490d961bf243dc3b30f110f4e1e583d2900318948d492f284b3016c12c85f9100121e639287310c490b0640c8370857b0af416083688c9b47e400b864c81b712a406d486fa0ea09ac86f41a383461392274c20909d121b68178f0904ee4472435c38702160b2a433cb15068a2e3a3bac2b50ee9214e01e8f42909f214c427834b06a6294a427c84f138d1a4e34985ae90bb41dc80e826b21d1216e13782751ff5213e1ae8359146d21062c6934e9037206c585483f876e013a29ac2b70a6910468bc8410907b283c5188a27109228aa41aca8b14f60d0c53f482f905e103420490e890631c9c6c9482f9de6101c77e48198662206419943d187a2132a413c15302a20dc226dc42f09b6113240fc40d1d7d207620084031d8d204e409913f081a3c8a409c40108063cf2391c72307c10eb601783ac901f10d49a448018bba1b923fdc3b905561d8c0d993b88fef2d9c6248b568fe3516c52847efa67a2c6a3f1c3730e551dae5108a27069e28ba1f9c3f107e6154c9b144118822271c1ac876a8fbf2c0458a834316691f5624d83088fa3058434b82b506651f3e2cf86988f97134450f47c78eaa1c3a3e2c24503660c1a3dfc64106011ef63b192968f6301ec4d947ab8ec60cca3b6c4bb0d3209143b647a98bc60aaa107c201041e06323d3c57f0b064f9482b47718b0e091433a473d8e7a3bfa077c3b700b603bc3b8479d8e5e1e721ffd0eb1dfe0ffc87947a58cb246d23cfc4f515691e762f1876286770cec372479ba68a4f6c8214795848a4b8a3c9c4b109951e2600383f68f0311b412e477f8ec6016a3bac361252d0d061a08b008ee31b7415545478a8e1a4c155433d867a2f420a4d2af080e05223b7c465176d088e11189828edb09642534769802a0fa23b3c3b307e91d8e34a869105551d5e2ee805a8ea7407481183fd203d1ace35986c300b51d2e32086e48e871d0478283fb1e051d06201840922091cf620490ea8e733bc420490d88e673b6c20490ae8e572e4c26547238926112a38dc22b03b91c5e20390d88487518c12143ed87da132a380d3bd22563c5c1fe8f228dff3b7c37f89251dc11bfe1fe83ff1dc91bee37f86fb1e151bfe37d840322251bee200840d1e091bbe86f840d1de11afe0bb817f009d021e04386bf22091b8e25c80f88dc33b2420690528dbf11844ef46d1840e1b3e0ff81e08d9b1b3475e840d20711b3620384091d8d076e0ed81d5009d1b0676783728d7f444c2058f048d6f438c17a8fb68d6b040c28546ad86be03fa350c70704891a2e18983708d0b00bc321467fa062102c75d467388ce2d7232cc179030e013a32ac2ed2069194e08180288c9f48c46f4464d86f60c12325c3b70576096c014433d867a2e2a323c63d0f7118fe0e086f7153d18f601a878f0ef647ba31dcc8b0f1118ce35d85bd06e60dc42cf945689d31cd427446318b0200ec3d4462f837e15f40f446278936120c7df460b8d56180e8eb82a88beb15f42c08ff08be32bac2308af08baf37a421487748bab509c4e2406189260182297c3830529142e0d982c687cb4a44339859f0b790c162ee842e80c302240c5806085331bdc2f640618ba24e944a98063008a16242de859f1486006403082cb0112061c24d84990976188c30f84c527464c4c2d88073060a14bc10a8735267e1c3428589f70b6e14dc1f282988a5f126424d85d1274a254c03180450b1216f42cf8a430032018416583050112525c30d86230c3e13142d881f30a5e1c542db452f80e61b9c372819f0a5d018604481870932)) (q (ReplayFast.packedGroup 6 0x1dac0ac89291dae0a341a542df9d7220fc778414f82b24a1c166814f20fa223420484431d71053e0ac851128ee1d74494861b1dae0a3416f814f12d60d2e49185c512f90b7e44387ca856719cc4df41598d0e19ac15982df0eb21da41dc851912161a3410281fd02b21b1c77386450d120fe42f286190c020a4c1f391e51d661b24a08834b273a199ca1d86cd0a7e0b8c57a43f985be0acc3b48759121605745c983f91e211da6343866b034d1a2602e80050c1a183c3b44687856620ba335c2b305be00143ac866b0d8e1a1c344831905be0acc3ac80051106189232ed0fd22061bd487d453f8e92197429f45df870a177a335c66b05bd1efe3ac80050aea0a421a0c15f13210ace16f85bb0b721d64002861b0c3e1abc35c857506820ee443a890b0ff606cc1068159275a0acc2ec8915131211144f443418682069c3df82df0682069c30f87590d5e1ae430d80050aea16ec2dc80ff0692016c1bd88e9052a45a49b38449125923a68b487390bde032449645ef931e119c474434185be187c35c85bb0b7225c42f780830f7e0d0420488c5988e31cc3798c6c8f7f4e8404145ef85be186c30f80050d5e15d43df85ef136223822f7c2df0c36187c00286af0aea1efc2dc85bb0d7225c4462941f0e7a1ce449a84670bdd231616f861b0c3e001435785750f7e16e42dd86b912e226c446287388f7f1ae405887bf0602152c18749f5844e14fa3dfc7bf12c926e62e28764936300143ac86af089a11242ec849713720c6a040c08107b1264607094188bdf27744f989d50dee17ba4c7c99128462652461c9a9131e0e8c4da48bb806606da00ed0e9003a3bca0dbc5c5036d1cae054842c85bf0b7c395888685bf20bc2d8861b0c46187c2658b9305be1f2c301844d09da223c4d88b31145a2c4457e874f10b1223e2338c4913511f2e446888f0a620fec75c8ef5088616844fc42df8c3e132c146873d0e6617144be873913fe180c16f83b70e6a22ec06488c285bf2e4c30f86230c361f2c9d3873d12fa273c16f81eb05de27d23e5cb930c3e188c30d85a109d60b7e39e897d139e0b7c20487ca93ff0b344e7497d911a14c44be49fd90f23c448d4876693f313ac16682de93eb127474f49cf91224d94962497d92fa06da4e1c989089924be0028755125d26ee2328ab2937306cc1228302935b125c38a49a7910e053c3b542db85b60bcc7d549a5825207440038028821b2ca458a8b35021a26d2040d1b90101266e2798c0c9313125c4bfc495061125f601f8eb88d0713d4341497b9b9e4faa4bcc65b0cda0aaa4bbc51328ed25d612d80ca92e30014157924a92df14640d347658afa1d94125496d9e020bd474f48ff92da0d5c47f496d93060d644c5496b91460d76433835d09a125a606b942892cb0c049b883088c072c6c23389aa868b15f430182468673170c0f541a786720d14993406980d2069a4b1cb3116220d3c5784927a4f2091a3e5c1eb2039134626887cb14aa0e545254923a01241641348eda90cf2ab449346b580321ad21a0c86712460d022efc5df0dc9255685c89548ee71dcc4d949618b421e224aec1370821256e22e80e12519256610582aa92af1d8c198495597260fc497a85a9066125464bf89b306b626a24a7c0a506091a6602d83b30d311ad600b81ab08d9174e9dc9236869b00cc01e8e9e86970d3458843458696174a19cc339068a28dc19f8a34868b0d5c1a28b4285bf3ae478082df05ea3bac35a8e9e929b4204813494982b2242a4a3c46d2519251694680190565250e2798a068d6f1adc80d42c9820e0b224a0c45b13d10c5e18b845687370e6c5e0493f87260e845d64927924e2e941ce8bd4927b2f5c5ee8a570b962eda49dc50311f124e65d68bc1072a2b1a492c92507ed24de484844a8c7b06fc31e4935977a24ce5d4839717dd24c6146844c925f17fc0b98624925b15243fb48398b0245821fcc3f90c490e961d28b57152e0e8c5b5448b9072122a1d2c92d17820e94558492d873e253a19dc33b03b924ae4879030925314442264927955a2ae2286c50d2301249690e83b2921b08144864909a6ce0a52473c605121120fe1778b828f3b1cdc3ce47578aa649b2083c10711cd16be30785ae8ba7288c19b8a2686a31cec39686c686970d442e942c58216041c41f82c486730d441a58339147d17662ec8756909f124c21683e98906139a08ac11502dd07de0fb83e88ed7213c1aac76b06aa0d6c9f8435586aa2c4a48fc03f123d1dfe1dc877e92470d5c19f8a4486830d04433438387064dec16545038aba15542b285028d2b1a5494749218dee070ca4848538072214a48fc03700763d22463c19d118d246e48d9366923b343460b93669237305c8c04919a6ce112246bc8d7089923864708afa922f08040ee4915862e1172489c58d08664d3a488c2b5071a1cbc40c490f921e0bbc16b8fb2921f431416e8fd292030c840d98900921b07f40ee45758eb215d2483c571237d03ee17780fa8bfb05542fe48ad827a22b2048c005012124162be85e881770d6c05d45298c2614a2435c54500c1159e17c85668c83190443544a3849a128a1eac3cb07a90eae01d83aa8edf27743b78bbc920317ec0028319062a16ba47fc35d13c923f617782f11f8d235e46b84488f5300143d446df978a119c36f44db89b6112247cc449085e) (ReplayFast.packedGroup 6 0x232e44981c303823d12460c0c9283d04ee09d812900511f7e3ef84f509e23042449cfb721ba06fc7b24891818e0132348c55f0d224ee2090c24d03ce048235bcb6b16ae0e5c5a746558d6e21d444886551f15224617382e51f2d1ade35b88fd204e0bcc7c4488f85e244021a6c7270699223611393e090eb0ba417182eb1fad0b5616a93fa868f0d641a389ca8a2b478c28a81e4909b50a44c989db072a2682421c2130e7e116a41fcfd1205e0bd4890477580c6254a2b6c2610ee914662b6845c86630cc44f241178a32045c81e8573207120f623d845c906b0edc16145a58b4a351a417c5771acd0e4623d839108b10ac6158840708123cfa416c38502b11ffe0eb89a48d9f117421d86ce841f083c01447df9336304a3e5c033007a3a5a3c5c0bf018600a23bfc32126351dd622c845701c251123b8c20703fe07721c3c323064a0e1c0f9804e8a7f125417c853e8ed30ad49ec84970a7d1cf61db80d88e773cfc13490a68c6b09dc1358ed885633c64206913281b31cec31a82b101b11cee158878b0c691ce628f87338262211219bc0050836245419b921c88f7037c23d46c796ae2ac41cc8b9e8d27117406f82508d1312ec07c452d8a5a0daa343c3eb0d250ea625183a88ce70bc417793de83b307640e9804e877b0e841de466d81ca30c21c3c04f070e0b22335c1530665199e0de8f7a8a7f0e2c1c485318e4a506a28cc1170b0215dc89944ff81ca3d52257c4d100fe2362232c19f09c90d3e1a789d688273b2c82a8271200d0d561b38088869f23d482882d721a50d3639787370e76151a162c2c5058d0d2e8178f8b037e3d5219ec131247d0cc64ec8395133d0c1615a87750e5e0e2a13ccbbd28b22b0a05dc26f04f23b4a00dc0bb098e006a086c61b0ae902ee00d80bb0262001400d80bb066212ba05dc0bb021a17fc3aa882f1e2246a449789550821043605d801b000a0c1419e882f0bee17ec0868b88867b18041824337840e0e22182c0bb00360c1425f875d06a90c161a58603060a0d2c05d8337069a006c418844d08924a44276840f28a61dcc41a87df13ea0cf4421884d083620b43ff928325122c3a1a5c0bb1d650cf6a298773106a1f7c4fa884d0ffe11949448b0c866f0a4c1828337003602ec418929112b90cde05d833d0eaa0cdc43c8712867b02ec00d8eb3171a0a3405d8879071e2364a1d4337892e006c0028305066e17dc2fd8989021a104219bc0bb060a006c418929112fe1042182c0bb105d0bb618289c716ba0d0c5a342d5866e0bb416a8fac866f3f5c16990c8845f08bca43400b800e013c00580df00510c1619e8337069e2e72107c15100e104363b192908177006c26280ba820b0c1463640d789da1fda05dc10d020a187c00d80d70262125c24e88ef0e2a02ea06bc0d722ca006c30f810d020a12bc47780bb0dce083c30142df88ce2c6a107ced7111a06de9d585ec821b041430d801b026e14cc0db8308820b035c30f844d09da4b1c28f820f05be04344b1834b02090b7e107801b0c3e035c22684970a66147c47b92c70c3611342768449052a460422e85a10b7a15bc16f888f0e7223ac59942dfa2ca22348e0840910163a7c3dd82de841f035c30f89c2820b119c92489a881af035c30d801b020a04c494a881513d1041600d861b01ae12ec0028533066234145768104836f13ac2d0810588ba27a206bc0d701920a3405893a50c3e006c25d81b7092e127438a81050822494c5ec85c7021a258c1078467136a26a489d89b2841f2b9c57a8a7910922bba086c5ef1145041638a92c50e7a1ccc39c93e521fa17144be8105021906de00d861f0976035c06080c9051a188c30d8b8d0a66083c0db84710826104492992910e5e167c1c785ef05221d0c00c83f6882717bc39c434b88ce263a0dbd3a5292e49bc24a848509d6111404585a108ba10ba06bc005018e006c06081510192186c47381370a660c2417f84eb0b4210dc22e82bb036e1d0c06b88d8836f006c09b83090b0e0f94299861f11ce001406380c102a20324311861b0f9606da198c0c3017e054491f40d7914625a45d980d71375029e0538412865b0cb44498ebc865b0fec2048ebe82b3040c148401b82b2130c00d85fb0bee17fc1a581590eba001430c88870ed6269c3b1832d06621dfc15c81fd0dca13fc2a143f987ee1e2400b81aa80370564261801b069605643ae888717260d5643c91a9270608ec78841f78c4a183430781f6869b1d7422491a910624e0c4fe85d9002e235a1a5c01b105d007600e88cb1199020637880808037187c00d4305937230ea00dc01b098605620a7c8ff12a102ee1d28738803705640a7801b096e2c745858a290b962c6200dc34b029e05643ae85110a8608044948445014a12dc002861b01761c4c238866d00360abc18285a1202502ee1aa85b10ee21cf439c90fd166a043457a8a3116522c5417980ba86970b340ac875d0a22150c0fe81fb125202c4965814f0696221c4a8833106560ad4397859f27de13ac46c8309090e139c41e807b1e06181c75d434b82b2053c1668929051a22444e785c50e6506de1668891051a0c2417f84eb086e0aec4e788d90b8a42b20a7c14f0ed60d2c0db8159250e1dac76b888d118248a440291b70a6217b437383a51de106de0ac8ed7111a4a1c4bd828d069a06dc491434b829e))) (q (q (ReplayFast.packedGroup 6 0x3b9c32a44a38f3e511a15cc2b90d210e4e3978727094626c213cc727064a142a0b9c0e902e60e5434041738726195c49c85ff02e609e2314c74f06b24eba13cc97704f10a860e08c4882e7119c4ea40e9932e2ac411283930cae24e400285ff02e624bc5478b0501a219945d5874f06b20f143fc87fd10ee1e1431486d50dae118c03e8abd01d202c415046298b62492c32286a30cee19f431482028ccb001433287c68d27130c56143938d8e1a4c5548393152d1a4e1ca839f169d1a064ee8657127217fc5588b9f07322d5c4bb846704f1195e32b94071561195e1d1865682ff1a4c34040cf819e1dbc1ac87ee82ef05fc0bb89748c5f495c00d4379805e0bd4057c2770c6d004e00990d50e12001480c870520e6004c86a826b0aee36ac20384012196433402280652566058c0c18187031605e47da90c105d202bc7b1849304b6434c01480eb2342070486440af8026435420390cb008a100486692b30316430480c870520e6060c7da85770ef20de486b87b5236e1ee43c782e90076058c032800505f6241c86790ab015e00a4075811c86f3004c86a84072196011420090cd2566060c7da90190316430417482931082124c7b184830866434c8688127219d004e1bc8eef12e2126c0094519800a010c28c924510790de668f80138e26004c1bc8eef0812432c2d080f70c3612e4034437980261c4c4648d8f2902010430f844880271c4c7da870520e640640098eef1b1e1f6a009c0131f6a1c14839901904d2102486585890a8e10cc2188f6321ae434c072862e80271c4c7da870520e640646d588c91dde09a420490cb0b12151c1f08f63002603941bc90d70afa07a40df86da91933ed4382907320324c4c3edd0cb0b06124440587bb0ef24a2c8604713a19a0fec86590cd10d61c4a3bcc2670ef11c262068eee8e0b1c2486a82610e091c4e2018eee8e1332fc777826108064332382c40121991b3e36280f68a8f10d48cf45238a8e2622287c7270a590b6e16d93fd1f8d134e1778bfa89571b3c21540278e4e009a22fc209122d052e3848705048a256203ac07502950abe11280e880eb17fc3aa80050192148c6e4930322d64b0c389858700ba0abc14a85a126ce117c03a414b8fb6052c29086110bfe1d5428780050e2a1c4c0f28587055e134c2d086d108bd052e2ff87550a1e001425585870a42255496187290e2601740a582af0b421f6c15080c309a6117c094847a8fb7148403a44ab8bfe51ea150c2951a1a45ec22d40758bfe1c54961872900ba01d442280c909560a5448d844a80eb00143aa85ff0e260ddc38a858724ae01d415088c900361f6c4af86329193478c98681e4854317fc38a8499045600143aa85ff0e261c542c382af06ee495c03a801b030a05ec92681e503c2030c1038199086d01d62ff947900c232fc2ff875513b623241b5837313f20ee4115815503024934071804f00ea0a824edc9db13f3148439449db8a42276a4fad25713c7022400d49db93b21d54002851b0e2a255496187130b0e052c1bb82af24ae168400d80890e7208ac09881e1040e09b44f449d98eaa1892493c07b135521ee2be89268e0712c443d46bf90a64702350c47b0d7d185e01991c0870f00dc6b1938684474084a368222827304e402642c5870e0b122f9c7550b0e1c0c2f986170d4225624ebc14728a1273e31c82aa92df0ee444348a792de1daa429c91f10a520ee41d92888e531ca445349a395e2119c4d149c585c24e524e1c01100320212071c05f01c526ee26184c506e104461038110936b3cbc02c8e8e93630c9c12f44b38966132a4d3ca4d142a0e8c53049a58b120f824cfc441087e1c524cdc4411fed22964cd840d1149266e8a084031e7d0fce25b83f2932708d42ca85508f274134202904086830d0426546b38d661e4a2efc1b30bbe016a4c8c2370aa108e611c85508c0f0bac303469586561a5494b498f840e5034a4c498987660fda4bfc669289d25f61fd8db884db117c0f9c0ad04da07ca495c5c5125525c620490ca92d7500c133879a8f4f1e9c89a4969847a01bc014496395ce4924578426d89c210b205dc0bb1e6e09b485044b5869a12d24aec2ef265d25563969260925715e4646490f84ce423a3bbc90f0eee24aa4a8c5650bf9088e1119020831b126c0c648398ae2414c2bc90548ae315dc2b9857120ad098e12494371071041e02781070155088e82682672141087e6058263180906460c8822282b306444a8821f13c50446106811108f503be0778158927f47941928c16873724fc1cd49518322088c52841f583ea03a2496c9dd189227ba3cfc79f179d20d601d8764844f04f494a4223844e088a285c8350a15248e4df8c491389242e7bd8e8f04ee3d6247fd243142523f696f8bf091eb13d44f948eb82fa011c0ba812f12e91a9635289ee8e7b0ee439e88e9882236ba090c12902411c1e7508fd304ee3e2a054c0a912290e5e5728af5072e2b9a05bcfd31f163e8c7508f470aee02da1d4c65b0e061c1c1d448d78caa2f648b44383a5d61952055c0ab07051a1e033825c8ca7185434342418482194a3b6c7270ed9056e2b1815a84af0b8412b48a186ce2282319c5870c650af636e82bc8c9b08f4326464b8482192a269c0a509a51f7ea2a945289df1f7c56c8add09de2b5a466c65523e245a20a0c0e50281) (ReplayFast.packedGroup 6 0x3c721a8c14103ce09ac1348c66828b020c0258045009200ac0a081e7046e308465b8caf18f232746438ca10ae60e0c2e7862b02890bf624c808285a3120c04140598106016462c414182820a16249808282830e64142800505fa020c2c481e7076e1cfc109872d040208241dc8543082a0f844f4800f0022187c22e845b0b424d9c168842d0b7e1594165835104d20f1c6d38cb31b0e33e416e8140878f23ec0f34351882a020c2c483e1001e084c39f82010e5a150c4f4845b000a082422e85a105a210b42df8399078e187c17e828522ca31b41a88764882b0edc17e861f126d0e6624d8082870703c40798c8926a23282142c399050a0e0c1e3c86b01050e0e109873f0706116c17e83b726ce020c63f8c311a1248543be88630926020c6979391093234fa1c1c3830733187c69c4383810627a41c184310106018417e8c7f0cda34bc4908d14870727a404183dd0c3e0bf42c4872285fb020c2c487350e7e084c3968e3b26920374407828509d2116c17e8d391a5e34944fb84cf1a52123469f899b0de216da17ec08304261cfc407845b00c20a149a480831c76079c1db8537019209a462382fd04450d4661482ef188d0bf604187350e5a3adc4aa42a789824ba447f428581061cb4100934c84af0e644e9412f8c9e0a9c2eb4083878e04bc0418257080e319a12bc083025e095c94584071b89095e19a8257050a0bf40c1833507720d4417f841086a30cd41dc8411076e0ee4184863913860b2a17ec4c7050b0cd409781e7049a0a144b782fd05fe229a17ec49d06a10a1619a8257025e25bc1db83b906a218e492282ca84af079c126801a83030604044412f85fa04bc6888285076e1cfc10983b904ae0e0c0d3861f09920a549b3844912810e0e09781e7049a278c12b86c71141095e17e812f1a220a141db83b90c3e0a5448c8b88825f0bf468a8285076e0ee41c186c506e2187c14a93670892095c097817287070ee4362836a85fb0a1439a83b70e5a0ee41e383830b0e105435d836b05fa187c14a93670892095c2cc875b188d10561e38083082a311c62182e308851056142808303ce0edc39f82130772187c14a93670892116c9d1897d04ce23845c484c90fdd0e0e20a808307720edc1c18442882b0f1c04183b9251631cc23593bb18510f1e20480828703160c01f82470f72202491442858162025c142431f9ad6251a12bc45f02e5085e2d185d283f31dec2d941af80fa01fc4c24145879602745b4408f807a0f1c31680f10d7e48a433786650dda1ba44018807042e06bc3e98865082a27149958145070219f43f587ed0fd21f840fc8855063e023c2e082568e27505c4ec47099e1210c47834705a23a4574379915a8ccf199c0e081bf1edd199e333911c8db707040de8f7e8dab1bd47f543439fb210341a146bf8af2194493392288d6f10c448e465f90ca2252001c00304950ea611e83a884f31cdc13c4615808a4aca2fac06723f106861eb88528323068446a415982b214e40c840ab821602aa114c22911190cde2a983368bab0c9448045ad898e1db20e3c1c7122115364a29236872301041c84517808e1ffa28ad19f0a2901a62d0806887370e6c35b44278a2e51fa054c42d0152109a284c4b70f91130610b82190436260a140c281103a207a1fec3fd21e2100c77e43fd8802103477a43a79196224c7b581bd1f810d0e75684071d450b1e4879038844721342338bb28293174495c861508b608340ff820708ae0fac1f785a10b5a210c2b1855d0aa60e9c4ab83fd042a363c4e18041008616842d683e30abe17fc3008b8904460c2416381490685088e24a848503ca139440d866904450ff62ae85530ac6255c2a68953089208540158043171219841fe901d21d2439c16290eb1cf620321fec6610d7e202c40287bb236e0ff48e390251206091a1fec40721ed0e9e95c861508ae0fac5644343938e2d144e08b6316ae4a64112874f068620a21bed0230802407a08cc0350cbe06f4004811885a347cc1be4271899e14220abc577231e1f0a009c271074e3fc40098eb102ae3d440168f970bea091c3dc87b50ef646dc67f80e5035a17b437388c31fad055e0ab8271074e3fc42e280131d6207ac7cb427184e23fbc0098eb105a23e841348f9684e3004c75882711f4209842028fde874f004c758861f081a3fba032c6011081004e0098fef074e01942008fde874f0e9c7ef895307f90e9e1d389531fb50e9e26083a71f2d13060098fef1f2e09ac1308fa087fb3f6c00983fd1fdd0b461308fdf0026100c7584157851a3ea2009cf97002632fc7d0401385a202245f381571386093494584bf09823f1c41b93a50612099c163801313450b464358fdb07f63f7a009c2d1002515c64f8898513ba172c4f5454b880e408a27ac51109950e5e2ea846308ce2dba10ec4f5128503fe961872901fd025e363849d0e6a1cb40588293051a1c3c24d80830a96025c10e9321059a2e0c3da91b7030a02242b88e751bc21a8c8e78e6e843b0edc1dc821d06a20e0c180839711d115c62b887b5236e102c6368c3b118a17a2363c1e7049a0ee468f849b08d6006a351d3691cdd197632e90e321ba1bc4870469189860d8c4d1468198922bc2332c03d182a047a0cec19d076e08540209268871f0a341c7410d8d5e0432162c85b10b906ce0d982c48caf)) (q (ReplayFast.packedGroup 6 0x2e008800a8593004434c429180220b22142c01112c109e600886b484b700442ec41098022042212cc0110ba9091e0088258848b00442d6423b80221e5210cc0110cb108560088766842700443c0420b80221ab2104c01108d9008e0088022800f0044003420380220eca100c01107cd07d600883b483cf00441a441e380220c3a0f0c01106190766008830a83a7004414841cd8022096a0a6c011048904e6008823a825b004410a41298022082a091c0110405045e008814c81fb004407e409b8022026a02dc01100b5013e008804e81df00443aa86d70415029e4d484631619024600880a70515023600885ff0bf617dc3008005051e0a4c30f86190c42078409180ef03ca24343b8916502520b343e28319025a02444f4841908ba0fbc1f5917107661c8426c800f011a24941f083750712071c00d82f906e2045c34d942f0d9a0ac412593290f66153c9ba40918ee2243428a822d009a024419d85a900e104b6008800501de186431081290f8a0c6414987710bfe180413085ab08ba0cec11689e882530a4c07787710246078431086190c3e17ec2fb8601025211740e7412980221dc40f2800504c204a41f08515001a003c4f485230e421062094c01103ca13b43b8890d000a006c19a837306d21eac0d9822d28761b3435e86730fed03be008812303c2188430c861f05260a3c2ff85fb0bee180400291e3025a04e41af83e7039e106422e917104c2006c09e83690252073426180ee839b00440fe9173064605843c484d907be4872077c01123c6006c22e800506be07643d580ef235a0fac3e4869b28761b3424e8b4105620bc499485490d2218aca258f2e8273478c0e78011000a106422e826100360dcc1b882f702721d8c1ef87ab0ec219ac0368425124904b63008005250e27a407080df0275048e14985f70c0208ac0e681cf000a048c0f1871a82470044091812d03a61a820f1c77122e210620f0c089052617dc30081830e361dc48b88419039f4a1c4f441cd8526078c5bf8601040e17dc8b8841913d105a617b810304f2188c008861b105a080a099c0110c361efa097c8f3177903fe16b91c881bb18444ad40558022001405b8fd5028a3f247c581691fa6162402a812f0b4604cc06e92071fa23a8492b856d01fe130c2db85370de209cc00986bb1f6d04ce0b48fd3028a3f244078054825f05a47e981451f9201544078fcd028a3f240b48fd30b12015406e8fd1016e3f544358ea11f1600c4099857d048e1ed48db91670de205aa02ac1691fa605147e48f4700aa21ac750405582d23f4c05b8fd51f16073435582731f6e05147e480550d9e3f2a02ac0e51f1602dc7ea81cd0d5609cc7db8073026600dc0a28fc902d23f4c2c480551f4604bc2b58fcc825f168c0e78f9c80ab01541e480e5016e3f547c581cd0d5609cc7db9271059a01cc09980370b8a48ac09783750efe3eb20e7c01126ce0e4c36e8202839b02dc7ea87b5236e05147e4849309323f441548012830301bc946416982d210347504169828a05a47e4416b8932004a0b4cd8f02d105160a284091d4232fc7c58f9b08123a842038fd301120fec7e58be70b424a2c25f84eb1f6e19541848267134505a62008fca816f187c0b4870705260a3c05b41698c3e3f4c7c5857705263d1c01b828f1f4605a47e4804529023f2c0b582470f66463c48993891f9905ae0b48fc91f16187c7e9827504d63edc50c8f9a82d3187c0a2c4071fa5050617182cf05ca3e1a082c61100d22262078c5b50c51025e10c81cd0f421e8c3cb878303ea05aa025c04b008e1132041c1bf05ea1e443be87bb02d2046c03c863080b305cc3a14011850a0044041849909360c2402c80830936126400887350e5a080410481e10e221cf202cc01102824c74041401185fa004402c928b18e501660a0840d1ce9004602c81450022050404b80f106a2319c01881051cde1a8c12387b5236e05140a0828523a6397a082c14101060a3c71d81051b06073c65741058282020c71d80e5195d03c60a0808303ce08dc044818102c633cca40888110e6387c0328e4d0f660f242cd86a326a21ebc3168da2812f4a2c0f3805904d6004404b840d18420e6461482f50c621ee43bd810501e231b2082c0370106163414783e1187610f499c81bf18c103c601b83b70bca0bec082936718a9025e02c8145010638ec04b81e70b2e08dc249821301e233b47328c611c66317c1e585c30f660b443d7862b1c8d03c6109809726ba020c71d80f1185231b462a82f5270103c610980831c76025c16880f11ca633e471e862b18be4d54658421381061cd410480a50a8e10d42aa884e81e31bc404b81e70b2e0b440788e2d06f2337a078c1e7046e1544378809719ca0bd461b4059a51630c40a08058802305040418045002230c402cc40d1a690046041800f02821cfc3968625002210cc99f82508023020c022804b00b21cb40a0873f0c4a0a3c1098419002101660a08cf3081a30a2008c145010601141a8802b03ce08dc008805905ba03c412487bb0772165c2068c7318aa30ec31683cb0b9e1eb21dcc083008a01240a081e7195e319c71c838380a60f520a2c1410aee4d5a02cc141187e10346d1401181060114008800d0282079c1db83b926a20b0c1658145059a157c02c83f500a60e0c71c84051c250e0e0a083d501e6) (q (ReplayFast.packedGroup 6 0x20e041840d1fd9020e31580f301061c720cdd16510723e5482b8643206502660df80e880a7120c16f84991efa413c8af91510c56126c1a38feb22b60bd40798053095211cc41087bb23d6066c79c928b21f5014e07983cd209e00dc11a80f906f2428ca278f3900a618c43d9881708521d7c8d290bd012a1334686914a80a3014404c83be886f225443887bb242e21cc755440787f2453c7f291531e5e451488b82770076170c379887a87f30fe400991492236100e01d82ef26fd0fe6378840307f23c9ca1a8ea887f3100c378803107f230dc8a343f9880647ac3da91b707f1100e17a82f11f9d0fe613b80310de209243db88650ca2153c8e783f91f9d027e9948163013d0fee4f5846717c50e9e30a84bb06f34d3c2a98d4685bf124c2f2834706f209846c789991356118c16f949b162d0de61a3849309320de44f9846308ce2f7ca4d8bee868f16242d089a50b7a003425c8aec867f1264370849302bf120c24d815f081a456c8aa916105da3fb20afcf331d5e3d041768f3881ff1dcc1a380fe805f00bc038c80f0c22226403484b901ed00be0028061005e38ec2c4919f101e039c311853709864ab407b85bd24ae120c0fe81ff025201c40af4339a0660bb488c426980aa1bcc36a416b88ae12e4034416794d22f2460185cb17ed00be24d886b005e38ec2c4919f101e039c0248715018200140b380f70b7a22643ea8827060e05ac95689bb03fe0adc21b416b8b1203dc92b886b0b6e05ac37986f5227a100c79c416b96be1bc496841678d8a1f52017c49b0612059c017816b101e100c36280f7208a0ce489b416782d6100c362858924ae03dc84a8269208900be71d802f220605ac20186cf228500be71d90570936004c0b5802f059a059c19f811d01e6120c8ac433f84e600bc3c68b8682d738ec24d886b1e82203c79680e71e76004c1668ecb007630dc37b8f0e81ff26cc4f2833f13a1036e39489d8813f036c239400187f63ee40008f45013e03fc4078fbc81ff0fec7dc862707f63ee40b580ff1f820fec7dc809f0b1200047a2862b269238ec7e285c30af21bc41d385e70b7a217c34d8d9c874f027c0008f4507f63ee42c985a30a2a08dc7cc40ff87f6124c7dc409f87f6148c7dc4001813e3f0c0008e9f07f63ee46c784011f75027e0008e9f07f621ac7dc4001880e3f147c485431f7a0fec7dc840d1f86162407280b1000a3edc14a85e1013e1ee43bd800109260e9a04fc57d005a027c8e180ff1f32004c7d585a3139d150e2038fc51f120394016857d11c5101e206861f1f850fee7c483fb0caa110a1fdc4071f860fec0508fba8a473f0c20684011d3e363c7dd4515887e10d47e085511f79027e2be809e869f122c24b834e89d314cc24d801a806700e4019803f1d0512fe25f887512d912fe75c8f311d2d0dfe3a887490e99079e2c489e28267186c00285750c46079c4a4813286b7001430f87c681d3145454080e9157e19ec4cb80f1156107c62ff837881d303a45618467132d03a628a8ab10e9e13a4552869702c21a6c25f8a1504420d6c1e287f90fea1e5c3e087e70eba265c03d92e108c607c455e861100b61b2454085b504f609343b0881905462aa4074837e89d3148c50a84e9132d148e28a85230e9e2ac2291c515132e21642da8a808a2b265c23385148a2f0ddc0f145158d262b12274c4bf08ce2b0a260c74f055912c63408ae688db36949b042a58de20a92163c79b058a09d41fd82c680070bc42c0862b08de133c4348871102e1eec001847488d700841b9445f84be15343fd442d8b8a20d2213c5951e3d10560ec830682bf0a3406387150182068c0148191243905361fa93f502be05321fcc57d0c621bc493c4175808e05d44bd43e5806250e2176c03b05d9087610e868e85ff3d6c7a78f8522ca0bb47bc421d843a28242788a0c85db18c43dc878f0f66205c17a8637234a13cc8d542cb932e23d44f74291937a119c176405d8d724e942c3805d0cea126494589f5090a13ac25d8187265a0f942cf860f1386127424a82ff05964c2430f862305220b744a5812c861f4874091405d89324a2c2c386b913ea061c275859f0c1e00143aa830f01de0174094807513861d6c0d5812d00824af21f3c1ab02590f7e2bf91c087ab46e448242c989620b220fac68d03e90c5624c801a832b001418a408f832a023a1e4c19523890f1e0ca87868773090447643b78412099218cc84106310ed6190887e836706cc245414d83b6341205ac587029a0aaa050c5a109d5027e01880b48023027c0508010876704a42de417d85de20ca0bac0cb02ea05f40e64399837e21cc17a864685231f3c320805a82db05b4148437990f247620eec28d118e077218cc31905890da602081d50259095e4ca8257137d03c611280f086bf001c72c43518c0a1aec2c480050c36525c2de814b0896167c02e89088693126421342639096098a0a4c1491a8e226219dc4c513d10c6604483d72516101c1fd82c7097619e46a385a50aba16a40a48453043218840f942c792d6424a162c85d058a0b1a137c26f04ce09d4852426fa0a609bc802401180221e92187c0110be505de0088176829700440a5430d80221c0a0d9c01103650c2e00888ea85fb004435942dd8022177a16bc0111169041e008810685a3004428b42cf80220fe20edc01103b5) (ReplayFast.packedGroup 6 0x6ee43e89d88117022c4f441b99382119c5b3401180224ed20a2c2e905c605120dac5850c5d00ce0198b411d7a00b47ab40ad88f600a4056845a8367163c31c8194806b247c7ab80351f1906c600d8ef304c223420d7d28d288a18920d1d30b015b02b4027419b8d1a0c720c0c89913d1059637780610e2d019613085a708b9018694585d1257202242a2877500ca124c24c871500c220c494885b70cba03fe3ef846701fd057e21a843a82af4a2c437412f8936015208fc0550df20ba41699010823716849d640fb914609cc19a889d01f606043a140fb8236047c149849301f5047e08d811d8926126c07a411b89323c3c175811b1d1200bc21a8441087e267c783856d1e1a3c243788b73089e42e4782411b8236187c786411b8b0249c43db87b510ca46dc1528f0908620bec78340fb9e1a3c2419a84991e1e1c5417586f10faa2daa07ac1e5249e03a2079c229117e2ada075c2e705ca004a06fc7472335032e2c4925680d701ac946403d807e1f2a01dc03d0076497205bc1af124e28a2059d21d025102be4c0949c813b022c4f484b7098a130c04cc57108c624f2045c4930936120c24c800f00121844809845d040e07fc07081df01324c24294808b23e6139c397872508a202748d4884104461bea04ec20709ce1cbc045800f03fe077c106800500124c4c4d2928d06364f742748335013a23f4165812f10360fec04fc67b01e102764da892d00fa206a04cc0090c22117444c872b0aba15542ee809903c616f204cc49900122264308845d0e5615549a783e10926120c0078207093607fc0ef901302fe17748ec8669136a157406f820d100220c43ac93dd0bea14cca2583351035024e7418e8d1d2a0bb4740408389ca14c4271405389c644e40c7400f80a64a2c007405380a6012424c849b09260c2432a800f16fe37541cb40538092032c008800e80a30b340d98654801f002424d8493233e120c2aa800f00a2119489c87310955014624d8493001e1b448cf855523ea002422c8b7f13d1003e0c7800f233e15bc2418e3b0926126c24c93490012014402980832092101481f4083a33e15bc2418493093612649a4840680a73cbc1fc8ec280a30a34028805301063b147638ecb1d823ad475f85950471020e0418f3b1e5a3cfc774809d099e055c20b4083807618ac17a80831e6e3ca421383d281070bd43158897185621c2029c0131d2e3aac7538ead13263a92028c28d0df60a04452803100a218ac321843680a3004c02a82690c56014421b879280a301442028fa704e23f8a028cfdd00063e3a007ce3b2692204c004c49905be120c24d8347001201242498e3b233e15bc2ad800f00a20e9c04c81ad031e014c8af8013224a0704041405380a6024c057809f1f2a070482740af9d5e070479c409f80a60bc43158715006202bc13186370f6609a440b80f3013e2572057d00304ee01bc8ad81a30cd10266041809300a740cc8918f0d04ee014a049c09305e20bcc7ca409381263fb47ca8eaf04d200c405740938126413c3428ec8812703cc01d8bfb0c86456c13b8f3881073d0482b91610026449413b80f309a5014e88f833900a9014600484b705be0de471d834701f208d2007c0091c76124c1a3848305be1264825800f096e03e41bc900302bd003e241849905be002471d915909363f9c82582f5068e45548cf855b0ade01241d38f3318be09dc3dc819b0f1e184440a91a90eb2032c0d68bfb023603ac0b183ed00510026249808300a616341f0800f093621048b2834709060b7c24c800900a2024c04c858105e211bc37a864310e218dc3dd84f71d0209dc7a6409980261b6c07982ef023e1e343db809901660eac0be84cd04a24532059ce9504ee3e0a04cc2ef261d024e24c849b068e014c420808305be120c004805103ca02dc04980991ee1024e1a382ed113a50cc8bf80f9113612ec25c837280a30794028834b01d101460df8f43038603a2004c1e50b1a0f8400789b500123d648178f91037a03a2004c009107e0bbc1788012801345941f18009016e21b4890911d01e618c431b862b0b021ecc3db932f102e21948d284731c0a1b2c256869f23ce2092004c009002645747bf80f3105d00268b283e30b02002407980511ace1e347bd87b723d500262c0862b22ca3d2c7f482770c3a115434f869d000200241478f4b1f4a024c07280b2801318dc3758f4b09ee1ecc40b918d19d616040dd81b5073a1f647d880fb001203d41478fa5051248bc2e483c9240a0a5c7b040fb9e961604315847508e61334254825101f23f841c18f6080a318ac1e680f3235635d40d8811d0cce06e4653890b02ca47ac3d988172652469423984cd095a09444158f7300a20f1a041c0530b1a0f8442083470936120c24c808322a6411c8a789b51fca15cc88b8f751ace002407280fa8107014c42083470906020c7bb840d1d1906fe0e080e88107126c04180e9037e070c02a408389360792029c3470936120c16f849900a6020c8ac915503f2363c79941f9a09609dc82585811ef200dc7f381bf05ea18c45fd87b9001207e2041c08306f20d1c07c82df046b400c19f419b87e627a2041c3470936014c24182df0932363c0cd80831f023a4c13b82fe8107126416f8053093612a46c783470336020c7578f4105ea03cc315863b0841020e041840d22c1))))) (q (q (q (ReplayFast.packedGroup 6 0x48da005c00b0b46187c00a9237004e26b476a40278016168c30f80150c361d540469237251a057400c88df00ea074c04b8027065d025e193837300b6062436b8278811b002c91b800503e90056002801524721834068400b82164a2c19a861b000a145ca4b87550b6201d400586450932161c0a580a107661d0c36c81c9004219c446e822908ce095c05183308017002c30d80050a2e0a3430f807502164a2c19a808d01621d5437388df0e2a009c27680e703ee373c24b81ed0bfa144c074892d02e606f405b809721623c3c781892b1e1907b620a836a8217002c30f810b00364d2424c899e821701d43aa875b1386022402e8041030e237c0f683e6816b12ec23f400b801602d407ec05d06290346002837701f902d630f847106b6187c01387150eaa1c3c00584930036270c0448d1f25221b4c075830715d22d144e089c716ae022e33e80f0801702d430f810b2516002c3a180b50c3e22a4068947b02e5002e05a861f11521d540f68243011651ec00581098a8208c2005c61f0c36001408480b504861d540f688a9011651ec08d85a12516187c24b804d000a0dcc1b88307056e002ca3282948117062425d85a10a42022c57642599c461cac0f04243816a187c38a40b581a2186c0028109292e02343aa814b0b0e02d407785a1015219c430d9497000a02d42d0820b913211ac4f440d181a20d440fbc61f08e1034630f92c6802b005491c408d8abe15942ab820b2749022e00c82ce804b034401240098c3e0234031860103ee1864147808b0012090ca1d40098c0207dc3ae849b0932002418382591375090e0b989bb0a7e1da2045c063011609fc0fb423b8ec60b743d541f78c02180c30f928b0bfe0234108828f03ee098478842118c020272085c4930e29026e10381fb0136042c1834201a4ae48dc3ac82b9032a0842045c61f011505fe26285248117180419d8601098a1844310828f0bfe02340c28603048617bca19856d07260984033820102fe0d9426c84df0476022a121c60306c2019c0fbd4330446171c292897e80cf0974033806483bb0414a4d4183826200142ac86d10332083a0bcc43508ad04b63ac81f6819f3c44945940300c6033c308949b1c1e03fc067861108ba081c788806313b2526c44c88310112060c0c3928b25220b5c2ae812d26ce077412185610bdd04b67888063058e0a52067cf110112061c067812d27ee0862067cf1101120b2c06784c913d1033e1658f1100c60224945940302f22e2414186250eba033a165cf1100c620c49459403058e1d6c22484db0c1a096c707875d043714dc10d89fa858f3c4494594030082022490382c7053d0abe13080dc854b00143588574853f131414bcdd50a6d0a4e16688d6851314342244281809a0442075c0eb05a909ee39d841284e3141c60d42698526032409e8269026222b426583b10d8609be8d489e884db51d41b64269890e02fc0028131097204f41688c8306dd098e96e9290810f021c41182e30039086e1ac86de83f3001410d41f38e5e07e2075c0eb05b5068612d81f2806b068401a4255807e0f9206ac34901a909462af8336848b1cdc122423d840e09b211cc73705f908d613789028297161c0a541f98e4e0c320ddc1550d2906e616688cc82ef011c0bb413b856a0caa031c0890316018c0c186010caa131418481b880c7022426286010112062c02e813b0112131c04483a9097603e426284950306062c9968499240e018c147823d04ba07942c581bb25c60c14111824283bf0d7446c41bb8aca18e43de413b8632180a045c08b094d02b60fc853913d213b405686d70c2249d409d8423000a25e407785ff037504ee3aa85ff0e1902b623381f90a720b2c00289e90a7613b44f989dd02760fec11a80ad022604f409889c1077a06f2056c09d000a04ec0ef80ad0471077e30886d108b902b6056819f0b421214273808d10f102b604e80050276067c30884a708fa077c07c8239003616842d483ef11b615c4115927702f2010405641df8c2211740ff80e103be0e4400d831f1e2108e66a380f9003504ee0cf8611038a11dc97c84e50e5e1c94212845102760fac1bd8be1001217e211ac53907f614f429d8539059607e44ee8335078a1fe43cb89ab13ae11a40de41f98a7207e423386a483f3119c29c89e913da13c4074875500ea17fc8d441c183822a2c0fc92871661070658e8b13046a2cd41d181c0846b2c4c0fc8b31163a4c145838395038307e40e0421ba82e196c46741c19662144426284b7145e022459381470f624b2c54589b308c608cc59283352316404c59680f90382006c1a48b3483f3119c4d941c1a5121ff43f983a3043613cc12a92831092179420780b10a22112a0dfc4a1091506f60df809d037906fe0e084c3037d070652e8467130906fe526907d037e26141128a5f0fba1ff43c287f90f8228a42d8875d011202dca4b93a504f628cc12680d1049e0abc52080b1130a29341128a5f20fa1f74514846314ae184406887f50f9a16c404e8629003619dc38f867b06e6016c14f8a590fa209f437285ff052906fe4c2822514be1f743fc88770f8228a42d8875d016e118c13d8a57049a184428280e90c5202e433b867b1482016c8f28a590ec21b5c52482a3107629820dec0891e220984514898508ce29742318a57293602342ff89a72865) (ReplayFast.packedGroup 6 0x1e2a137c00508bd099e00287aa834b00140d2410d800a0432131c0050cd50446002811084af001441e4251800a11ea125c005069909260028316842f00143ce41f5800a220a0b4c0050ae9054e00285cc82a300141bd4135800a04d2097c00502a50476002815080530014014410b800a0aaa07dc009006209dc01640e780121034018408d87ba2242040c0e7165e1a0c5954077a03a0bd487640379d66016401b8f0102163b2a01bd081011900562318bc68027005410b40099d7600dc0098f03007e002478680771de2016478780fb1e120f7c378880703ea219476e86091dda05a402a82f5112e153c04040fb806e004c78180591e1e4eec24b805480ef00dc12480fb0026181c781400980263c0c01b80091de203ec02c86071e1d004e01b80771e1a002477880fb00b2004a03bc03700b23c3c0978077023904be03b857d0936015443982f50f7239ec125870880ef38ec786803700b23c3c007857d087e10d47848f070de204bc8b340378062098ca1d828f1e1a0a34744809d006e50cc1308f0508da3c1c2188f0904ae49c43da91b7055201da01bc28f1e1a3a2401b80310aee094473d8f0708623c2424c83451e1d098ea1d826301fa3c32131cedd04c6127412b842d00a9098e0188edd1e1e15dc2e285eb025f218c3dd8873025d095e030807705ea04ba128c5771b0a4e1c744424b8c7a3a22124c0591e1d07ae00581ea846f10fc00740db8a3a036a0f5c0db0a2607ac06d82370a3a341211bc0db0eaa03f411b843f041621e410a80ce846f1d540e941eb8a42036e06d80fd0e29036e02c80da83d3525c06e842e828b055408f833c81cb11144a7844c812b005c47c402d893601540168f55001e10d4815843f205e110481980611d76126481a8579012a00c42c48483205a05142de80cb0b2626447fc402d805a00c404ac061081a3aea016c09d0162039402c9035093602c40308ebb206600b421884ff205e07941a587150de22682016c059206a40cc2bc849b00aa16240308ebb005a40ac24183cb012a170c81681450b7a032c07b85931ff23ff411b8a46828b016481a869b0d8a0eb480d40e5851e064a018c03100c2442c81880e525160512072c061049100c6a1d903101fa448c2be88791e1600c40f481eb01fa448c1468f6f01ca238c88a93670d6e246c9cf8c17223a22dca4d821c83d707a407e912320623c2c01890b31372126c3bb41e981fa448c43c8f0b206207a47b7828d2166171401889b903d60b3444e9433243e1d641da41e9a06203f4891857d10f23c2c01880b101ca0a54471911526ce14bc12590df03d250cc1da83210eb21a1c0f0837083d302c481891230afa07a2125c0fd224640c42be8f0b0062238c88a80b101f607a604e824b03d210c497b4145a1be0514221424b9ede40c4891849b0702442a124cb7b019d07d61ea83d8833b07bc02c88de823f0224115813103ea270c08f819d0586022409881551386047c12481f51dce460c1318775094d047e2e8811f011207d40dd84108493047c0fa85d10a3e23ba08fc11f0a3e047c3998088823f09244e18089045604c493481f52572079427687f70cae047a124d2b9048707dc4f441f5811204c41848059092a1ce40fa9420847b01649d28bb4842303f4418420b81fa46a20fbc0411ba907d604e81b483a703f413741c986c20f420dac04129020b1a06dc0fd01b5064e07e829480eb470c03a87b70a9e197a0c1c3db032905761308b92812f0014308933308ba038404b414b81f2037207ec61f0296180407e415b916644bc20588848297018c13080090422006a0a0c01909720fda093d1b10f7a132a08fc11f0282000417782d9201d0496300844c80eb1bcc03a410b84ce3b6207ec09d019d03be056924881a70b3479e8e911e56034c76340e7899a50b434184f11519034616e8306816710d400740a98192003a047c2e1011d024e0048759054a46a2009c09d087a10cc22080090126126c25f91650152004c2c082490f721604059924f070d02ce794863d1d4d004e04e843d08663cec0098f2d024e120c79a40a9813a126c00484bf012610f42198ec11d2e3b1409384831d85024e24d809d088210f474784830125028612a824a811b51344a64083a78a110c76540758afa064a02ec9cd08ce2e5201dc03b1f19016602e85870d721264317805900ea1254004893080eb126402e86b900ea00240da40758016121424e8499092a017402c86b90b0e0284275862f24ae159c03a84c5255a07f43194075889a11140528075018a4b6c0c1815a80eb525c3a1859f089a1114052812304a210bc984822280b3016427586b9292e125424e81e501060234215848508ca02a403a87568153161c275856301421ae4a4b8495093a257c24284b50ce202a494384ca8153167c188830e81071254041408d89d6158c2af84950142161c48a8083893a1b4202cc4eb0b3a1ae4a4b859f01421264054805d0c4602342b38083113208f448e838900b1020e35c861f292e020c080842b0529020e02e849d092a028404180f50302131405b408381520234311828d13d21ae42758757090a125429f8083016502a633886b909d6158ca4b855f092a02842c3862301de0234054820a812f0494299408d89d6168c07e40278af63bec75c8491100a46dc77886f70bd20a3476d40158d1a)) (q (ReplayFast.packedGroup 6 0x16dc24c865c80ef0cf405f80c30239018e4558198808b1fc4233814e808328f44e4807915e9009e07793b117d9004600180270056010407e80111ece016487690eb203a018c03b80448023016404490d9017a047c07e801108e217ba031d2710f6a46dc8de90d8808b347c0004041a572000a015c003004e00aa01cc689019d00ae044816321d2407495c8037058a0a5c0158043008220340008f670f721e3c3bd811902c900de13080ce804f000c0138037007221ac0229023013a10d42188f6d21f20e6424d8000808b00e44358d8f01121dd44a98187022e057c04e840106fa10c483c826b06fa3da430590ee80731264022886b22021004a4090f4806f124c24c886b00c64ae404481f10976052432e85b6804f000c031886b008a02243ba8235053d000e0be8f01004e3bcc07e8eff00723bdc01b8efb00123ae420180010006123c77c417d81fa3bfc01c8ef7006e3bec004817d0002100c75c417d804e1294779403980720004013849b1de500e601b8efb004e3bcc07e8eff00121bdc01c8efd00b23c0438a82f302fa10d40178b6a82fb002478082f301fa3bfc01b87151df6044c0f283090c7d00e600480371df6009c77980fd1dfe027421a8e870532218c3dd817d1d7100de0138ef3093e009c77984a100023c040138ef301fa3bfc01b8e8709123be46618008806f009c11b8ef2804f009c07e8efe804f0f5c0138eb9007200dc0e18442804f009c24b81c6806f3a1c75c80370701071e1eb8eb91de6000422182ef0011070e178800880733a1c7798eb90072098400481c7237a070a0e8c0590039071e43187bb2386070e00e80591e0104d61858134836f184c2f1419f836e06f4262819e836f06dc5df84c3033d06de4ee81b71772118c5db8b0b033e16d438587470242002c5e041b7896e067a0d8c09d0035067e4ee8467177901ee15989bf033228dc03d846316ae2d64965804723162a545b08b5b011213cc261876b06e6144477d4199898a0aca0c8c66301fa505c141829a82af055ca19417581fa1ea20b7c0fd100100b633f802c81271844049412d81fa04b2084c1890211057e0af818e82db03f4389414d81fa24a20a2c0fd004904fe07e81f8827b03f4707413584d205d2095c0fd116d049e07e8624824303f4a4d40f381fa21e2072c5a304dd023e2bc808e81ab0b2402d40b1829a0fc2032c72f0471015e2638057098a019404689e90162075406181e104a20354146819081ab023403284c50c06015c05881d504560d844f4836903c2084c0f5833501aa525c23484bb0e56041206ac4ed286624d4233892c816304c438d84c501fa08ac934808d13d2263c14a408d8a3e015a032c0570a3e0192041c39713f61b7c4fb86fd0b6d01960bd80830186019426289e90106015c0ed84530ada0754115808d03e607ac0e6800700520dac301852d057e12ec142839b286502362628242810704c43b8871b098a27a402b80831c461062041c131121a1dc403284c504561594a4b816d03a612ec07c850e80cb0194249805680cb0dac26289e90c2204c4032877108b9019602b815504560da426289e903b603842348527113209642ae94970a55015e09884c50456020c0f285590da2019402b8365011a211406189e90c22066407e883104ae1064130895122e102360cf81e503d6257c3688059292e4e94372816d0246122c34b8397020a21148b8406580ca1b143ac8131098a21140e9406586d6020c2ac8199026207940f586d1098a03f442289e903ee180c032823d289e26640568bee810704c411592d280df04fc046403d917e08a401e80f2805b00b4814406b9daa48da02bc3610289011e0f580d4806703f44188611102a0124014812f056e09841994025808e126c68f8025006601bc02c87a707620b3417b8497090e04f422680b701d20024428817303860dd47428e830fb23a32012c04700ae125c134806f090e07ac05886c5292e0cd468f849b022601641d88371054e0b3417b8761026a07ec0fe81c704ce01ac00484d110ce213446c816f09821e6442880830f061bd40128b3a80d712bc204910d220e443c223910880af011c36292570b46125c134806f090e07ac68f849b00b2097c157826123f222c4641801700ae3414a0e82cd03d24c2403584af0e8101ae428808300121bd4426846302cd011e0378d1f0936006c2d181210d5e16ec093804700d6125c2618013055e372c4f4820102a20392035c0470b46075c0e8806b076e073410483b8824f048468f849b0036125c26186e3089a03744f441219a3e126c0378059092e048422680b720fa00cc77f8f011de6049c77d41219a3e126c00d806f024204ac02b928c8257347c24d801b0242168c9d2949700de01640d884cb046204ac00b81cd02c20992095c301099604ac0238497044e09044b48445038a22c421784fd12c906c668f849b0036168c09081eb00de016425b80f904be25cc3a184af03be06c209ac4cb092e4ab2037cd1f0936061400d82af00de126c09a41778892068c26d4135892e131422689e880df04dc26393a5026205dc0608d1f0936061400d8059090e125c2628135088a01bc0f480dd26120a4c1cb403d844a267201dc03d04aa00ea093c6f1036d00160028126825b0014096423b800a08ea140c0050501083e002820e8507001428b427f800a) (ReplayFast.packedGroup 6 0xb604292b913d21844a40805f08b900a600381928047022402b811e800f001c95c8023005a00a44fd81eb0b6e001c36f802f01da44ec1cb402f800e01cc0168029043600441eb8059036900b62e88006805307dc0034023800e062c0448006804301040404007807e001c02c85b1066a07ac362802100e200bc1b98057098a16dc4fd86df007a0e5c2f787470d4e0f02010c021000e00fc362814500b2008c4f48029098a0dcc1b88307056a05cc01640298042073c011c0c90042001c01f86c5292e051402c80fd00460624084837306e2111418380a5085e0c942fc81228047008c0108007028a00fc362805901fa00a41b98371060e0c8c15a82b7064a073402781ab024613742708444805300fc0bd81cd03c2001c30d862300b2014436293a5018e13141cb830706c2026c035864101aa083a011c007007e1b140a281eb03fe008c95684c5292e4e9402c837306e20c1c15a832502461b94280802d0a0a05ca011c207000e00840ff835f0c46186c0a2803f0d8a01640f589e90b6e27ec01184cb01fa0dcc1b88307056a1a5c64181c9048e1112011c7470b620cd402b803d0dbe0f1405187f90c9221dc1cb80b906c25054230805c8043008401f80290312001c02486230c36051402c841922fa12ec01188b8804300fc014818902f6001c02b8021009207ac103828d01c2031c0298743044617bc325838880a7081c25d828480530084024803f000e03f436281eb04e200a421c856d08322264106806509f2048c160921a8053008401f80070d8a132c0e280490c3620540a28059094e50ac06380288043001c311804900a603f401084bb08720772029c0492316001c0a2803f00b2065c18385090a22129a024c049000e00fc3629497028a01640f5837306e21b0418393d9056e0c94091874b005a05cc282834104fd0126003803f03d6015c6e78d05051a015c02483a50e8612ec576404980ae1b149d2814500b20c1c1b0856902fe02d4253403b802a01f42318bc302ce037c5274015802a2792019ca6708c6262a007c07f00fa262a003c007001e033a016c0b70011003e130803f001e084401681eb0066074c30189e90eb250cc1b88373099612cc19987d1038a0adc13f8222806703cc3ae8121042a080c68280b116fd003e01f80f30422001c016800f0eba0484093860f006600ec1fa800d002e01b402484bd0271012607e837106e60c4c13182f90b22065201dc007019d00ce0078121000e42e4067400f801e001c01b40198eb20d8c43f400f807e03cc01680fd001e14dc308813d06e20dcc26593c702c2194c189810b083a0a340db400f807e00b40f5800f0c22205409e837106e6132c0e287610fa250cc15b8223018a00a2007c1eb0b6e03f4801800713321b7c146823f092e50cc01d83a113721b32003c0a90936126401f800f005a0064003875d024e012403b80c1025e1b0434581828033130c003c00f018201dc024828d01e610fc0c7803f005a07ac0198019010e02840038053091e02f41b180d92306123407d848b0be102f624686c10a6e02ce1119432800f0064118812f01e6084413c81ab000e16bc059868b07b605d2059c36301b203ec04088bc8143012403b800f018204bc14680f3042200fc01682bd07160c8440c81830279021e12884188067003c03b802d007e021c3088179027a00cc1b94087801e03cc03b8049051a030401481cb03d614dc11180fa80ef003c079843f007e00b40f580fd06e21d64105887f098614dc4cc85b6805b00b400780fd007e021c330802d00ae01dc09a8361059a07ac36680a10f6a46dc059819f01d20e8c3808b1f22fe400a059c19f01d20e8c2f64077807e00b4043836100ae341403b825d286501de0168603007e021c1b089ba805b131401f81eb00ae00b407388c308ce234a016c02d03d600fc02b8223010e0d9c03b81a90166087427784a308ce03c425d867b043d02ce0f5803f00ae088c03b808701e60a341c582f90546031c0d28207007a0d841b38335016627ec308806708b610e4a2740b383d64f042da80b3017a1f743fc887701721aa4a0a81c5173102f60f580fd178a2f4c308845b08721c12059c46728de31244db88471396093c1dd402d805a002413b8030810f00fc02b81eb01ce13142f7407781e60e3a01fc03f010e01640a286af016601dc18481690b761d640724077810e00fc03b86af028a016400d8071005e0e5c09980ea8167186c043c12d007d01de261803e808301f410e403f807e012403b80410926003c10880c1010e1d7401088870ed6226c18e4087807e003c21a80c100ee08440248041043615b418e80fe807f006c130807701fa0a3437f87011046021c2e29365008201dc07e801b04c2208c0438701051a1bfc13982751e2a00fc4dc40778082016403b801b04c248dc196874305c60514035876b00c608bc4d1407780b2010414680fd0b1200bc3b5841100ee063c10b80cb2521010602080b3092e0a3400180bd0036098407e80bf01861e9c32e85ed10c2218c40487bb0c2e43b490b901c8187127405940bf81fa0ffa05ec0fd21b2438445d90ac8167010400d826103a200ec00180fd0caa0ffc9d3840921da01d486c4041816602f400181eb01fa124c24d84990caa19741848040817b01240f580fd001e1314060843f023a06340ff841900f3))) (q (q (ReplayFast.packedGroup 6 0x1b7c2db86490742259a00bc027000e03f4124845d0836083411d8294802700349d28001001e009c00380fd001649bc30d8623089a13b41e88013072e117410392b50bde1d0c29389631592018c4724013804e03f40038449052a4d9c007800d000211341e8801308ba081c95a85ef0e86149c28c8ac90ca9004e4fd86df0b6e460449f913a8007009c00393d2800300341b5800f004e001c07e8001000601cc3ad8023002614dc148829500564c641eb886f0892113428187e50bdd000e00b8001001a0dac00780270006019c2d3853703de22742db83a10dbd000e00b8001001a0dac007801b0522000c0b2840d204612644474017800200341b5800f072e019c0098eb31345004e006836b001e000401382910c2207bc01185ef02c90006006836b001e009c00380fd292e4e9402c81b9072e18440338295052201ec311827d075e004c039875b0046270ca4180110516142c021819d000217bc8708f6521c6023c85f40138c22003400d800301ee02bc274845c801b003409e8017001e14dc009800f001a07d4307860d03220d54398801902a6005c07e90030b6e055c37984130c6a09ea009c017001e1b7c1cb8731001a1d64009813f0b6e0e84012838d005a02243ad80e3043100b600785370e6222741da9432804b005c00786df072e04fc2db83a10a6e0034013800701fa0a549b3940108921d6c07d40138322131c0448205002e183401380fd000e07ec0bb800f072e1b7c29b800d0b6e0e8407d400d8c36005c14186af03c605a4006800f0d8a001c2e8801b0b76126c2dc81510d5e01643ac802701fa004c3a5825b11e1004e1818024801b078c2dd85b9002e1d64009800701fa06bc326800d0e45004e2dc85bb03c6054435781690d8a0a0c016874b002500b63578759004e001c07e825b089100960758396802f1d6410586c5000e1d64013820b0ba216ec2dc861101fa0a0c0f1810d02a2005c224801b083a0374033874b0236043a00bc4830eb2009c1058059000e17442dd85b90c2203f4141802503c604340a884c711e20f7425c841d083e052c3a5819b022211740a081d9060603ac0d380af0005003e261800e802b10c444c400f804e001c00784830299003e262875d004e003c1059497002e03dc00a84f52025005e01380070299005630880cb01ee00bc228400f898a022400b84c3004e4b2c0238007029a144400a84b7019613ec956802d02ce167c0fe8463001e279c2e58a04805f1a5c125837103cd005601392cb054e022400b85b10986011c00380fd029a144447884b7019613ec956859f03fa003c3a3802f002a029c01d898313be1c644f0402f866a510200ac7dd0ff221dc354867b005e00545318463130d00be4d784631641005603f800305824d9c014400f838200cc007801506ae000c1608aad0011005e26180270eba001c07e80f3024e131425b814d0a2223c4044813909060f6c956802f032a07f400b81af0d160c4c44383fc805f009c079875d086205bc9eb92ac805b29a4231898c804f009c01684c9009200b6016802f004e067c19a805701d2131425d8040805b009c262802f004e015c0178027033e0cd40168361006e02b46244037833e27bc58d8bed01162e42016c02d00aa00bc0c28026805b03a4017819f066a05cc1d2839f01ae215a013c03f004e03a401b80b70a3608b43ae81bd005a00bc19a800701fa067c1108287078a0ab43fc81130f2e49a40b88143024e176c14a403f898600de05b802d005e00dc01f8372806f00dc0cf8089004e03a401680f3125e4fa4026893300110136016892f005e00dc1b18089033e06f419a800706fe312415684ed022603d201bc02f033e056401380e9037a0cd40038371032200dc3a88c49055a13b408981e4806f2e444578bee804f009c017803706c626ec024c02d007f1d640e94037816e00bc19a819f035a009c01b83cf0ff21e5c0de8233028e045425c8b62806f06441d24027816e00dc01783732516118c0168027000e03f401f89aa806f06b40178373059a4a2c05b8049006e00bc1b8802d0242132c30883732516009c2b6829b0fa202ca024c02d162e0484301403f81a616d44f84037805a009c00380fd17ba16d479e8e911e560bec763402d805a131401684b7006e009c0828098806f1b14017402d828a0274016861b005e009c003804d030227a40348419010e081c25d816b08f20dc429a8372805f009c01680490ada00fc01380490ada0cea013c02d004e06c4130803701ba00ba01bc09d004e00b401b801a804f013c01780270c2204f2027c09d005e009c090802d033e013c02b80e9066a061425d80410685009e017800701fa009c0498908804f0274311802f00a6014402b803d033e525c02c85b1066a184407e814500ba016c33b8aff00be009c1b083a480b7016c0d081e10bf21caa02fc1450b3e091202ec02f274a525c01680071c4609640f084d909ae0a040918129064a094a029c4c500a31b14027c373005e001c07e829526ce343404984d506e1012601681b0807f02dc0cf81bd00060d5c58b8463135500be0808028805b4a2c2e892b9004600b4021803f1712067c477804901de00ba024c56102e500fe01f802301d24a2c2e892b9005a010c000819f008301045f68b1b13de027c5f14041854203ba01fc4bb011100be5f683591635) (ReplayFast.packedGroup 5 0xad4111400b89de0d642514009804e00340048371011a002c000800f000e03f414a8019003e24bc111806101cd007e006800906e20004a4b8059026e188c30d828b003e07b200cc0190002001c07e8295001a00241b8800b030a0c1c1c282bb09260024003800101fa0a54006837102f6062408380ab2516002c013844b07d24604037825080331264005401781b6009a005c027000e03f447b800d0012002c1b84013804e001c07e825f04ba019c2ae809480170004009800b125d004e01380fd000e1124226801300120004166800d026e4a2c25d817b031212040d18017292e4e943e7842f0c22188c0688294802f001c01a816301fa0d0c36682b1110250ec22180752259004e24a800280130004013800701fa002415a801307b60f7401493670e45004e013800701fa2424224400980020d84006800f09961d84130800f001a00041b084cb02c2009c00380fd0392222c226400580e600441eb8003804e001c0924001801a003c0008009000a08443f192910316002401380130c2207bc007800d000200143f180030bde039a009c005001200340078537002602241b98eb2802700240798211000a0004013800701fa05541998295002607bc0b6812b03660a22009c00701fa0a54001800f0a6e001400480270bde50cc030875b1275000e0988002800b0024000800d001e009c00380fd0422004c00b816d000a113400c85ef03ca04c48b9946a80331dd40734005802e004c0078027000a10c42b681bf072d0016013800701fa1124002891b0529001607e80090b22009c003844900020034007841d000a00e41b9401780260024000800d002e1d5c2fa80190c22117407c91b1097609b200cc00d0012005c0078027000e03f44fd83970a6e0d4c2db86df0742006422688f709da020a00cc77501f5005e0118026802700240068027002618e400b8019004704fc0f74019804e001c07e87570cea1f5c8fc858f0129005e0068027000e03f430881ef0cea163c444401384c2005c0048027001e0e5c105807b0e8a15b420e8611001a271c0b680010652093400380fd08ba03340ff829500260244934827d007a17bc1e180310fea1f3414e85b515bd005e004816d00020c84006800f0caa098400989fb0dbe44ec2db401381fa040c013861104ae125c02540098026098401380fd000e003400980f70b4248e422684ed0892188c30d8001001e0a549b3819d002e006c19a8373127e015c2f7800900320c941a784b100fa248a00cc2dd0a59005e00985a1011212ec6a34013804e03f402c84710c460164006801309f6183c2c480cb10d64e94a4b8001001e005c4fd83970a6e)) (q (ReplayFast.packedGroup 3 0x5407c813b00310056001800907f9002e00180090926002c00d80f90039002e001800f001a00242658001059a01cc408802b08861d4a001c0170006009c46080008007002c011800d0006003c01380cf002a086a005c00300161204641400b80120572001c0010016022499b8009138606ec15a80030eea006610885fc80170024006800f00160064040802502c22e4c130815b0976222a012c00d0002002400780270046132c04b853680470034004800f01f2084494880448033002c007801f0a6d002e006800f0032002c00f800d001e086a00fc0272542082a00cc0bb04c20024000800f02b6126c24c8303113e) (q (ReplayFast.packedGroup 2 0x1c01580270002239c0028021081a43e2005c003001200041668013003601cc00380110886152a003c00d001e03fa002c8c1004d000e0048003000a12ec0448b9302c20034007826111160072002c0030012002c002800b004e001c07e80150906113200ac00d001e00242658001286204dc0aa93370a6a) (ReplayFast.packedGroup 1 0x600240a2805906120002001c00b00060024000800f004e03f400388e7001a001400f8078801b124c0054005801e002400583d70006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30760 : (runProg 6 (evenMask 217) (s30760,get4 s30760 0) p30760).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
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
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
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
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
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
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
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
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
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
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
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
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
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
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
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
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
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
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h38 h40 h82 h84 h86 h88 h94 h100 h106 h108 h120
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u120 (R u88 (R u86 Z1212 86) 88) 120)
  have u96 := (R u120 (R u88 (R u86 Z1223 86) 88) 120)
  have u72 := (R u120 (R u88 (R u86 Z1224 86) 88) 120)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30760 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3620,(R Z7184 u82 82),(R u1 Z4 1)⟩,⟨(R u79 Z745 79),(R Z4890 u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u40 (R u36 Z1824 36) 40),Z5834,(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,⟨(R u120 (R u86 Z2795 86) 120),Z6558,(R u120 (R u86 Z2795 86) 120),(R u120 (R u86 Z2795 86) 120)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3868,Z7342,(R (R Z188 u72 72) u84 84)⟩,⟨Z1038,(R (R Z5064 u38 38) u84 84),Z1038,Z1038⟩,⟨(R u108 (R u106 Z2163 106) 108),(R Z6036 u82 82),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u63 Z3035 63),Z6713,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4250 u84 84),Z7686,(R u65 Z437 65)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5246 u84 84),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2376,Z6167,Z2376,Z2376⟩,⟨Z3203,Z6828,Z3203,Z3203⟩⟩,⟨⟨Z605,(R Z4737 u72 72),Z605,Z605⟩,⟨Z1471,(R Z5587 u96 96),Z1471,Z1471⟩,⟨(R u49 Z2550 49),Z6336,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3393,Z7034,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3706,(R Z7234 u82 82),(R u65 Z29 65)⟩,⟨(R u15 Z764 15),(R Z4923 u84 84),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1905,Z5954,Z1905,Z1905⟩,⟨(R u120 (R u88 Z2900 88) 120),Z6591,(R u120 (R u88 Z2900 88) 120),(R u120 (R u88 Z2900 88) 120)⟩⟩,⟨⟨(R u65 Z225 65),(R Z3939 u38 38),Z7392,(R u65 Z225 65)⟩,⟨(R Z1154 u24 24),Z5115,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2180 106),Z6078,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3086,(R Z6737 u94 94),Z3086,Z3086⟩⟩,⟨⟨(R Z485 u42 42),Z4422,(R Z7729 u94 94),(R Z485 u42 42)⟩,⟨Z1369,(R Z5286 u84 84),Z1369,Z1369⟩,⟨(R u106 Z2393 106),(R Z6199 u82 82),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3242 63),Z6853,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4767 u72 72),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1513,(R Z5655 u96 96),Z1513,Z1513⟩,⟨(R u113 Z2623 113),Z6436,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3454,Z7067,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,(R Z7261 u82 82),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4982 u38 38),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1969,Z5980,Z1969,Z1969⟩,⟨(R u113 Z2956 113),Z6624,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u86 Z283 86),(R Z4062 u87 87),Z7577,(R u86 Z283 86)⟩,⟨Z1274,(R Z5160 u38 38),Z1274,Z1274⟩,⟨(R u108 Z2278 108),(R Z6104 u82 82),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3115,(R Z6756 u82 82),Z3115,Z3115⟩⟩,⟨⟨Z506,(R Z4522 u96 96),Z7795,Z506⟩,⟨Z1400,Z5509,Z1400,Z1400⟩,⟨(R u108 Z2493 108),(R Z6231 u82 82),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 Z3262 127),Z6883,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z690,(R (R Z4817 u38 38) u72 72),Z690,Z690⟩,⟨Z1629,(R (R Z5724 u38 38) u96 96),Z1629,Z1629⟩,⟨(R u49 Z2701 49),Z6472,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3510,Z7114,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3816,Z7303,(R u65 Z116 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5028 u38 38),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u40 (R u36 Z2035 36) 40),Z6014,(R u40 (R u36 Z2035 36) 40),(R u40 (R u36 Z2035 36) 40)⟩,⟨Z3002,Z6691,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z344 79),(R Z4154 u38 38),(R Z7641 u94 94),(R u79 Z344 79)⟩,⟨Z1298,(R (R (R Z5211 u84 84) u87 87) u96 96),Z1298,Z1298⟩,⟨Z2341,Z6139,Z2341,Z2341⟩,⟨(R u127 Z3165 127),Z6784,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4614 u38 38),Z7852,(R u79 Z557 79)⟩,⟨Z1423,(R Z5541 u96 96),Z1423,Z1423⟩,⟨(R u113 Z2532 113),Z6272,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3318,Z6928,Z3318,Z3318⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z4853 u72 72) u96 96),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1761 u100 100),(R Z5802 u38 38),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2745 113),(R Z6522 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3575,Z7148,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3639,(R Z7190 u82 82),(R u1 Z12 1)⟩,⟨(R u79 Z749 79),(R Z4897 u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u40 (R u36 Z1831 36) 40),Z5856,(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,⟨(R u63 Z2824 63),Z6563,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u84 84) u100 100),Z3876,(R Z7350 u94 94),(R (R (R Z192 u72 72) u84 84) u100 100)⟩,⟨(R Z1048 u22 22),(R Z5069 u84 84),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u106 Z2167 106),Z6050,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u127 Z3049 127),(R Z6720 u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4326 u87 87) u96 96),(R Z7693 u94 94),(R u65 Z447 65)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z5257 u84 84),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u106 Z2380 106),(R Z6174 u82 82),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3215,(R Z6835 u94 94),Z3215,Z3215⟩⟩,⟨⟨(R u108 Z610 108),(R Z4747 u72 72),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1494 u94 94),(R (R Z5599 u38 38) u96 96),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2570 113),Z6343,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3412,(R Z7041 u82 82),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3722,(R (R Z7238 u82 82) u94 94),(R u65 Z34 65)⟩,⟨(R u15 Z768 15),(R (R Z4928 u38 38) u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1919,Z5958,Z1919,Z1919⟩,⟨(R u49 Z2917 49),Z6599,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z3982 u72 72) u84 84),(R Z7412 u94 94),(R u65 Z233 65)⟩,⟨Z1247,(R Z5129 u38 38),Z1247,Z1247⟩,⟨Z2189,Z6086,Z2189,Z2189⟩,⟨(R Z3096 u44 44),Z6742,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u106 Z492 106),Z4454,Z7738,(R u106 Z492 106)⟩,⟨Z1381,(R Z5302 u84 84),Z1381,Z1381⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6210 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3250 127),Z6859,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4773 u72 72) u84 84) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1522 u22 22),(R Z5676 u38 38),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u113 Z2634 113),Z6444,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3460,Z7081,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3762,(R Z7280 u82 82),(R u65 Z68 65)⟩,⟨Z888,(R Z4993 u38 38),Z888,Z888⟩,⟨(R Z1973 u104 104),(R Z5988 u94 94),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2978,Z6659,Z2978,Z2978⟩⟩,⟨⟨(R u86 Z293 86),(R Z4086 u38 38),(R Z7587 u94 94),(R u86 Z293 86)⟩,⟨Z1286,Z5167,Z1286,Z1286⟩,⟨(R u108 Z2287 108),Z6118,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3124,(R Z6762 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z524 15),(R Z4534 u96 96),Z7807,(R u15 Z524 15)⟩,⟨Z1404,Z5519,Z1404,Z1404⟩,⟨(R u49 Z2511 49),Z6244,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3267 63),Z6891,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z694,(R Z4825 u72 72),Z694,Z694⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5731 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2713 49),Z6484,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3524,(R Z7118 u94 94),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3842,(R Z7321 u94 94),(R u65 Z127 65)⟩,⟨Z973,Z5035,Z973,Z973⟩,⟨(R (R u40 (R Z2054 u38 38) 40) u56 56),Z6019,(R (R u40 (R Z2054 u38 38) 40) u56 56),(R (R u40 (R Z2054 u38 38) 40) u56 56)⟩,⟨Z3006,Z6696,Z3006,Z3006⟩⟩,⟨⟨(R Z374 u24 24),Z4170,Z7649,(R Z374 u24 24)⟩,⟨Z1302,(R (R Z5226 u38 38) u84 84),Z1302,Z1302⟩,⟨Z2345,Z6148,Z2345,Z2345⟩,⟨Z3182,Z6792,Z3182,Z3182⟩⟩,⟨⟨Z586,Z4646,Z586,Z586⟩,⟨(R (R Z1441 u84 84) u96 96),(R Z5557 u38 38),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨(R u113 Z2538 113),Z6284,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3324,Z6973,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4868 u38 38) u72 72),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1785,(R Z5807 u38 38),Z1785,Z1785⟩,⟨(R (R Z2775 u22 22) u56 56),Z6534,(R (R Z2775 u22 22) u56 56),(R (R Z2775 u22 22) u56 56)⟩,⟨Z3591,Z7167,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3666,(R (R Z7216 u82 82) u94 94),(R u65 Z21 65)⟩,⟨(R u79 Z753 79),Z4909,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1892 u38 38),Z5868,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 (R u120 Z2840 120) 127),Z6568,(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩⟩,⟨⟨(R u1 Z199 1),Z3882,Z7360,(R u1 Z199 1)⟩,⟨(R u86 Z1112 86),Z5102,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u106 Z2172 106),(R Z6058 u94 94),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3057 127),Z6728,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z455,(R Z4350 u87 87),(R Z7701 u94 94),Z455⟩,⟨Z1349,(R (R Z5264 u84 84) u96 96),Z1349,Z1349⟩,⟨(R u106 Z2385 106),(R Z6186 u82 82),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R Z3226 u94 94),Z6839,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4754 u72 72),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1499,(R Z5621 u38 38),Z1499,Z1499⟩,⟨(R Z2593 u82 82),Z6404,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3420,(R Z7049 u82 82),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3737,(R (R Z7245 u82 82) u94 94),(R u1 Z38 1)⟩,⟨(R (R Z810 u72 72) u96 96),(R Z4936 u84 84),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z1955,(R Z5962 u82 82),Z1955,Z1955⟩,⟨(R u49 Z2932 49),Z6608,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z247,(R (R Z4006 u72 72) u96 96),(R Z7434 u94 94),Z247⟩,⟨Z1259,(R (R Z5139 u38 38) u96 96),Z1259,Z1259⟩,⟨(R u108 Z2223 108),Z6092,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3106,Z6747,Z3106,Z3106⟩⟩,⟨⟨(R u106 Z498 106),(R Z4478 u38 38),Z7766,(R u106 Z498 106)⟩,⟨Z1392,(R Z5308 u84 84),Z1392,Z1392⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6219 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3254 127),Z6871,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z677,(R (R Z4780 u72 72) u84 84),Z677,Z677⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5698,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2647,(R Z6452 u94 94),Z2647,Z2647⟩,⟨Z3467,Z7103,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3769,(R Z7289 u82 82),(R u1 Z89 1)⟩,⟨Z934,(R Z5008 u96 96),Z934,Z934⟩,⟨Z2015,Z5994,Z2015,Z2015⟩,⟨(R Z2990 u42 42),Z6664,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u15 Z308 15),Z4108,Z7622,(R u15 Z308 15)⟩,⟨Z1290,Z5179,Z1290,Z1290⟩,⟨Z2313,(R Z6126 u94 94),Z2313,Z2313⟩,⟨(R u63 Z3140 63),(R Z6768 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4546 u96 96),Z7838,(R u79 Z539 79)⟩,⟨Z1408,Z5528,Z1408,Z1408⟩,⟨(R u49 Z2524 49),(R Z6252 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3274 63),Z6900,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z702,(R Z4836 u72 72),Z702,Z702⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5748 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2727 113),Z6492,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3542,(R Z7124 u94 94),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z139,Z3849,Z7330,Z139⟩,⟨Z980,Z5049,Z980,Z980⟩,⟨(R Z2105 u42 42),Z6024,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u106 Z3010 106),Z6703,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4194 u84 84) u87 87),Z7657,(R u1 Z414 1)⟩,⟨Z1306,(R Z5231 u84 84),Z1306,Z1306⟩,⟨Z2352,Z6156,Z2352,Z2352⟩,⟨Z3194,(R Z6818 u94 94),Z3194,Z3194⟩⟩,⟨⟨(R Z590 u44 44),Z4694,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R Z1445 u84 84) u96 96),Z5564,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u49 Z2542 49),Z6292,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3342,(R Z6991 u94 94),Z3342,Z3342⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4874 u38 38) u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1812 u100 100),(R Z5816 u38 38),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),Z6539,(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,⟨Z3602,Z7172,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3699,(R Z7226 u82 82),(R u65 Z25 65)⟩,⟨(R u15 Z760 15),Z4916,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1897,Z5915,Z1897,Z1897⟩,⟨(R u120 (R u88 Z2889 88) 120),Z6580,(R u120 (R u88 Z2889 88) 120),(R u120 (R u88 Z2889 88) 120)⟩⟩,⟨⟨(R u1 Z207 1),Z3886,Z7373,(R u1 Z207 1)⟩,⟨Z1142,Z5110,Z1142,Z1142⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6064,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z3068,Z6732,Z3068,Z3068⟩⟩,⟨⟨(R Z481 u42 42),(R Z4378 u96 96),(R Z7721 u94 94),(R Z481 u42 42)⟩,⟨Z1357,(R (R Z5279 u38 38) u84 84),Z1357,Z1357⟩,⟨Z2389,(R Z6194 u82 82),Z2389,Z2389⟩,⟨(R u63 Z3233 63),Z6847,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4760 u72 72),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1506,Z5639,Z1506,Z1506⟩,⟨(R u49 Z2608 49),Z6416,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3436,Z7056,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3745,(R Z7254 u82 82),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4975,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1959,Z5968,Z1959,Z1959⟩,⟨(R u113 Z2947 113),Z6618,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4046 u72 72),Z7450,(R (R Z271 u22 22) u38 38)⟩,⟨Z1265,(R Z5146 u96 96),Z1265,Z1265⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6099,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u108 Z3111 108),(R Z6752 u82 82),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z502,Z4506,Z7784,Z502⟩,⟨Z1396,(R Z5430 u87 87),Z1396,Z1396⟩,⟨Z2454,(R Z6226 u82 82),Z2454,Z2454⟩,⟨(R u127 Z3258 127),Z6879,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z683,(R (R Z4805 u72 72) u87 87),Z683,Z683⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5719 u38 38) u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u120 Z2678 120),Z6458,(R u120 Z2678 120),(R u120 Z2678 120)⟩,⟨Z3495,Z7108,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3800,Z7295,(R u1 Z101 1)⟩,⟨Z940,(R Z5023 u38 38),Z940,Z940⟩,⟨(R Z2025 u104 104),Z6006,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2995,Z6670,Z2995,Z2995⟩⟩,⟨⟨(R u15 Z317 15),Z4138,(R Z7633 u94 94),(R u15 Z317 15)⟩,⟨Z1294,Z5188,Z1294,Z1294⟩,⟨Z2329,Z6132,Z2329,Z2329⟩,⟨(R u127 Z3154 127),Z6778,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4598 u38 38),Z7842,(R u79 Z550 79)⟩,⟨Z1412,(R Z5534 u96 96),Z1412,Z1412⟩,⟨(R u113 Z2528 113),Z6260,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 (R u120 Z3295 120) 127),(R Z6913 u82 82),(R u127 (R u120 Z3295 120) 127),(R u127 (R u120 Z3295 120) 127)⟩⟩,⟨⟨Z710,(R Z4847 u72 72),Z710,Z710⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5791 u38 38),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2738 113),(R Z6500 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3559,Z7134,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z158,Z3861,Z7334,Z158⟩,⟨Z990,(R Z5059 u84 84),Z990,Z990⟩,⟨(R u106 Z2113 106),Z6030,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3023 63),Z6708,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4218 u38 38) u84 84),Z7682,(R u1 Z424 1)⟩,⟨Z1318,(R (R Z5236 u84 84) u96 96),Z1318,Z1318⟩,⟨(R (R Z2370 u38 38) u42 42),Z6162,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3198,Z6823,Z3198,Z3198⟩⟩,⟨⟨(R u108 Z600 108),Z4718,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1464,Z5579,Z1464,Z1464⟩,⟨(R u49 Z2546 49),Z6310,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3376,Z7025,Z3376,Z3376⟩⟩,⟨⟨(R u15 Z741 15),(R Z4879 u72 72),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1817,Z5828,Z1817,Z1817⟩,⟨(R u86 Z2788 86),Z6548,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3616,(R (R Z7177 u82 82) u94 94),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3632,(R Z7185 u82 82),(R u1 Z5 1)⟩,⟨(R u79 Z746 79),(R Z4892 u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u40 (R u36 Z1825 36) 40),Z5837,(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨(R u86 Z2797 86),Z6559,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),Z3873,(R Z7343 u94 94),(R (R Z189 u72 72) u100 100)⟩,⟨(R Z1044 u22 22),(R Z5065 u84 84),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6038,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u63 Z3036 63),(R Z6714 u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4314 u87 87),Z7687,(R u65 Z440 65)⟩,⟨(R Z1337 u94 94),(R (R Z5247 u84 84) u96 96),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2377,Z6168,Z2377,Z2377⟩,⟨Z3208,(R Z6829 u94 94),Z3208,Z3208⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4740 u72 72) u96 96),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1490,(R Z5589 u38 38),Z1490,Z1490⟩,⟨(R u49 Z2551 49),Z6338,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3395,Z7035,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3716,(R Z7235 u82 82),(R u65 Z30 65)⟩,⟨(R u15 Z765 15),(R Z4924 u84 84),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1911,Z5955,Z1911,Z1911⟩,⟨(R u120 (R u88 Z2903 88) 120),Z6592,(R u120 (R u88 Z2903 88) 120),(R u120 (R u88 Z2903 88) 120)⟩⟩,⟨⟨(R u65 Z226 65),Z3959,Z7393,(R u65 Z226 65)⟩,⟨Z1235,(R Z5116 u96 96),Z1235,Z1235⟩,⟨(R u106 Z2181 106),Z6079,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3093,Z6738,Z3093,Z3093⟩⟩,⟨⟨Z486,(R Z4426 u96 96),(R Z7730 u94 94),Z486⟩,⟨Z1370,(R Z5288 u84 84),Z1370,Z1370⟩,⟨Z2394,(R Z6200 u82 82),Z2394,Z2394⟩,⟨(R u63 Z3247 63),Z6854,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4770 u72 72) u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1516,(R Z5659 u96 96),Z1516,Z1516⟩,⟨(R u113 Z2624 113),Z6438,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3455,(R Z7071 u94 94),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3758,(R Z7262 u82 82),(R u65 Z63 65)⟩,⟨(R Z885 u22 22),Z4989,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1970,Z5982,Z1970,Z1970⟩,⟨(R u113 Z2958 113),Z6627,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u86 Z290 86),Z4074,(R Z7584 u94 94),(R u86 Z290 86)⟩,⟨Z1282,(R Z5161 u38 38),Z1282,Z1282⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6106,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u108 Z3116 108),(R Z6758 u82 82),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z512,(R Z4524 u96 96),Z7796,Z512⟩,⟨Z1401,(R Z5510 u96 96),Z1401,Z1401⟩,⟨(R Z2504 u104 104),(R Z6232 u82 82),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3263 127),(R Z6884 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z691,(R Z4818 u72 72),Z691,Z691⟩,⟨(R Z1630 u24 24),(R Z5726 u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2706 49),Z6479,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3517,Z7115,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3817,Z7304,(R u65 Z117 65)⟩,⟨(R Z967 u84 84),Z5030,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u40 (R u36 Z2037 36) 40),Z6015,(R u40 (R u36 Z2037 36) 40),(R u40 (R u36 Z2037 36) 40)⟩,⟨(R u106 Z3003 106),Z6692,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4158,(R Z7642 u94 94),(R (R Z349 u72 72) u87 87)⟩,⟨Z1299,(R Z5222 u84 84),Z1299,Z1299⟩,⟨Z2342,Z6140,Z2342,Z2342⟩,⟨(R u127 Z3166 127),Z6789,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z565,(R Z4618 u38 38),Z565,Z565⟩,⟨Z1424,(R Z5553 u38 38),Z1424,Z1424⟩,⟨(R u113 Z2533 113),Z6278,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3321,Z6970,Z3321,Z3321⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z4855 u72 72) u96 96),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1765,(R Z5803 u38 38),Z1765,Z1765⟩,⟨Z2750,(R Z6524 u94 94),Z2750,Z2750⟩,⟨Z3578,Z7149,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3641,(R (R Z7191 u82 82) u94 94),(R u1 Z18 1)⟩,⟨(R u79 Z750 79),(R Z4899 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u36 Z1834 36),Z5859,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u63 Z2826 63),Z6564,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u84 84) u100 100),Z3878,(R Z7351 u94 94),(R (R (R Z193 u72 72) u84 84) u100 100)⟩,⟨(R Z1075 u87 87),(R Z5071 u84 84),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u106 Z2168 106),Z6052,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3050 127),Z6721,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4328 u87 87) u96 96),(R Z7694 u94 94),(R u65 Z449 65)⟩,⟨Z1341,(R (R (R Z5259 u38 38) u84 84) u96 96),Z1341,Z1341⟩,⟨(R u106 Z2381 106),(R Z6176 u82 82),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3220,(R Z6836 u94 94),Z3220,Z3220⟩⟩,⟨⟨(R u108 Z611 108),(R Z4749 u72 72),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1495 u94 94),(R Z5604 u96 96),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2572 113),Z6346,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3415,(R (R Z7042 u82 82) u94 94),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z35,Z3724,(R (R Z7240 u82 82) u94 94),Z35⟩,⟨(R u79 Z785 79),(R Z4932 u84 84),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1920,Z5959,Z1920,Z1920⟩,⟨(R u49 Z2920 49),Z6600,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z3984 u72 72) u84 84),Z7422,(R u65 Z237 65)⟩,⟨Z1248,Z5134,Z1248,Z1248⟩,⟨(R Z2212 u44 44),Z6087,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3097 u44 44),Z6744,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u106 Z495 106),Z4466,Z7739,(R u106 Z495 106)⟩,⟨Z1388,(R Z5303 u84 84),Z1388,Z1388⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6211 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3251 127),Z6860,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z669,(R (R (R Z4775 u38 38) u72 72) u84 84),Z669,Z669⟩,⟨(R Z1525 u22 22),(R Z5678 u38 38),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2635 113),Z6446,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3463,Z7095,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,(R Z7281 u82 82),(R u65 Z70 65)⟩,⟨(R Z889 u22 22),Z5001,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R Z1974 u104 104),Z5990,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2986 u42 42),Z6660,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4088 u38 38),Z7596,(R Z295 u72 72)⟩,⟨Z1287,Z5168,Z1287,Z1287⟩,⟨(R u108 (R Z2293 u100 100) 108),Z6120,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u63 Z3127 63),(R Z6763 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4536 u96 96),Z7813,(R u15 Z525 15)⟩,⟨Z1405,Z5520,Z1405,Z1405⟩,⟨(R u49 Z2512 49),Z6246,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u63 Z3268 63),Z6897,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z695,(R (R Z4827 u72 72) u96 96),Z695,Z695⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5738 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2717 49),Z6486,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3525,(R Z7119 u94 94),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3845,Z7322,(R u65 Z128 65)⟩,⟨Z974,Z5042,Z974,Z974⟩,⟨Z2083,Z6020,Z2083,Z2083⟩,⟨(R u106 Z3007 106),Z6699,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z406,Z4174,Z7650,Z406⟩,⟨Z1303,(R Z5227 u84 84),Z1303,Z1303⟩,⟨Z2347,Z6153,Z2347,Z2347⟩,⟨Z3184,Z6806,Z3184,Z3184⟩⟩,⟨⟨(R Z587 u44 44),Z4678,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5558 u38 38),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u113 Z2539 113),Z6286,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3325,Z6978,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4870 u38 38) u72 72),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1808,(R Z5810 u38 38),Z1808,Z1808⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),Z6535,(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,⟨Z3593,Z7168,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3668,(R Z7217 u82 82),(R u65 Z22 65)⟩,⟨(R u79 Z754 79),(R Z4910 u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1893 u38 38),Z5871,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2846 127),Z6570,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3883,Z7367,(R u1 Z200 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z5103,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u108 (R u106 Z2173 106) 108),(R Z6059 u94 94),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u127 Z3061 127),Z6729,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z459,(R Z4354 u87 87),(R Z7702 u94 94),Z459⟩,⟨Z1350,(R (R Z5266 u84 84) u96 96),Z1350,Z1350⟩,⟨(R u106 Z2386 106),(R Z6188 u82 82),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R Z3227 u94 94),Z6844,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4756 u72 72),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1501,(R Z5623 u38 38),Z1501,Z1501⟩,⟨Z2594,(R Z6406 u94 94),Z2594,Z2594⟩,⟨Z3432,(R Z7050 u82 82),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3739,(R (R Z7246 u82 82) u94 94),(R u1 Z39 1)⟩,⟨Z811,(R (R Z4957 u38 38) u87 87),Z811,Z811⟩,⟨Z1956,(R Z5963 u82 82),Z1956,Z1956⟩,⟨(R u113 Z2940 113),Z6614,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4008 u72 72) u96 96),(R Z7441 u94 94),(R Z268 u22 22)⟩,⟨Z1260,(R Z5140 u96 96),Z1260,Z1260⟩,⟨(R u108 Z2224 108),Z6094,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 Z3107 108),(R Z6748 u82 82),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z499,Z4482,Z7767,Z499⟩,⟨Z1393,(R Z5309 u84 84),Z1393,Z1393⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6220 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3255 127),Z6872,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z678,(R (R Z4782 u72 72) u84 84),Z678,Z678⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5704,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u36 Z2657 36),Z6454,(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3488,Z7104,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3771,(R Z7290 u82 82),(R u1 Z91 1)⟩,⟨Z935,(R Z5010 u96 96),Z935,Z935⟩,⟨Z2016,Z5996,Z2016,Z2016⟩,⟨(R Z2991 u42 42),Z6666,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u15 Z309 15),Z4118,Z7629,(R u15 Z309 15)⟩,⟨Z1291,Z5182,Z1291,Z1291⟩,⟨Z2318,(R Z6128 u94 94),Z2318,Z2318⟩,⟨(R u127 Z3151 127),Z6775,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4548 u96 96),Z7839,(R u79 Z543 79)⟩,⟨Z1409,Z5530,Z1409,Z1409⟩,⟨(R u113 Z2525 113),Z6254,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3291 127),(R Z6905 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z704,(R (R Z4838 u72 72) u96 96),Z704,Z704⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5749 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2731 113),(R Z6494 u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3553,(R Z7125 u94 94),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z141,Z3854,Z7331,Z141⟩,⟨Z984,Z5050,Z984,Z984⟩,⟨(R Z2107 u42 42),Z6026,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u106 Z3011 106),Z6704,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4204 u84 84),Z7658,(R u1 Z415 1)⟩,⟨Z1307,(R Z5233 u84 84),Z1307,Z1307⟩,⟨Z2358,Z6158,Z2358,Z2358⟩,⟨Z3195,Z6819,Z3195,Z3195⟩⟩,⟨⟨(R Z591 u44 44),Z4696,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R (R Z1446 u84 84) u96 96),Z5565,(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,⟨(R u49 Z2543 49),Z6300,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3345,Z7012,Z3345,Z3345⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4875 u38 38) u72 72),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1813 u100 100),Z5824,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u120 Z2781 120),Z6540,(R u120 Z2781 120),(R u120 Z2781 120)⟩,⟨Z3613,(R Z7173 u82 82),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3701,(R (R Z7227 u82 82) u94 94),(R u65 Z26 65)⟩,⟨(R u15 Z761 15),Z4917,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1899,Z5931,Z1899,Z1899⟩,⟨(R u120 (R u88 Z2892 88) 120),Z6587,(R u120 (R u88 Z2892 88) 120),(R u120 (R u88 Z2892 88) 120)⟩⟩,⟨⟨(R u1 Z211 1),(R Z3895 u72 72),Z7375,(R u1 Z211 1)⟩,⟨Z1145,Z5111,Z1145,Z1145⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6068,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3071,Z6733,Z3071,Z3071⟩⟩,⟨⟨(R Z482 u42 42),(R Z4386 u38 38),(R Z7722 u94 94),(R Z482 u42 42)⟩,⟨Z1363,(R (R Z5281 u38 38) u84 84),Z1363,Z1363⟩,⟨Z2390,(R Z6195 u82 82),Z2390,Z2390⟩,⟨(R u63 Z3234 63),Z6848,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4763 u72 72),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1507,Z5643,Z1507,Z1507⟩,⟨(R u49 Z2610 49),Z6420,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3437,(R Z7057 u94 94),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3746,(R Z7255 u82 82),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4977,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1960,Z5970,Z1960,Z1960⟩,⟨(R u113 Z2952 113),Z6620,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4050,Z7458,(R (R Z272 u22 22) u38 38)⟩,⟨Z1267,(R Z5147 u96 96),Z1267,Z1267⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6100,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3112,(R (R Z6753 u82 82) u94 94),Z3112,Z3112⟩⟩,⟨⟨(R u106 Z503 106),Z4510,Z7791,(R u106 Z503 106)⟩,⟨Z1397,(R (R Z5463 u87 87) u96 96),Z1397,Z1397⟩,⟨(R u40 Z2468 40),(R Z6227 u82 82),(R u40 Z2468 40),(R u40 Z2468 40)⟩,⟨(R u127 Z3259 127),Z6880,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z685,(R (R Z4809 u72 72) u87 87),Z685,Z685⟩,⟨Z1619,(R (R Z5720 u38 38) u96 96),Z1619,Z1619⟩,⟨(R u120 Z2684 120),Z6460,(R u120 Z2684 120),(R u120 Z2684 120)⟩,⟨Z3496,Z7109,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3810,(R Z7296 u94 94),(R u1 Z104 1)⟩,⟨Z941,(R Z5024 u38 38),Z941,Z941⟩,⟨(R Z2027 u104 104),Z6007,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u106 Z2997 106),Z6671,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u15 Z318 15),Z4142,(R Z7634 u94 94),(R u15 Z318 15)⟩,⟨Z1295,Z5189,Z1295,Z1295⟩,⟨Z2330,Z6135,Z2330,Z2330⟩,⟨(R u127 Z3162 127),Z6781,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4602 u38 38),Z7849,(R u79 Z551 79)⟩,⟨Z1413,(R Z5537 u96 96),Z1413,Z1413⟩,⟨(R u113 Z2529 113),Z6262,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3296 127),(R Z6915 u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z712,(R Z4848 u72 72),Z712,Z712⟩,⟨(R u106 Z1755 106),(R Z5792 u38 38),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2739 113),(R Z6504 u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3560,Z7136,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3863,Z7339,(R u36 Z159 36)⟩,⟨(R Z995 u24 24),(R Z5060 u84 84),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u106 Z2115 106),Z6031,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3024 63),Z6710,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4224 u84 84),Z7683,(R u1 Z426 1)⟩,⟨Z1324,(R (R Z5238 u38 38) u84 84),Z1324,Z1324⟩,⟨(R (R Z2373 u38 38) u42 42),Z6163,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3199,Z6825,Z3199,Z3199⟩⟩,⟨⟨(R u108 Z601 108),Z4730,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1465,Z5582,Z1465,Z1465⟩,⟨(R u49 Z2547 49),Z6312,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3378,Z7031,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z742 79),(R Z4881 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u40 (R u36 Z1819 36) 40),Z5830,(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,⟨(R u120 (R u86 Z2792 86) 120),Z6554,(R u120 (R u86 Z2792 86) 120),(R u120 (R u86 Z2792 86) 120)⟩,⟨Z3617,(R Z7178 u82 82),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3635,(R Z7186 u82 82),(R u1 Z7 1)⟩,⟨(R u79 Z747 79),(R Z4893 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u36 Z1828 36),Z5853,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u86 Z2799 86),Z6560,(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z3874,(R Z7345 u94 94),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R Z1045 u22 22),(R Z5067 u84 84),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u108 (R u106 Z2165 106) 108),Z6040,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u63 Z3037 63),Z6718,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4318 u87 87),(R Z7688 u94 94),(R u65 Z441 65)⟩,⟨(R Z1338 u82 82),(R (R Z5249 u38 38) u84 84),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2378,(R Z6170 u82 82),Z2378,Z2378⟩,⟨Z3209,(R Z6830 u94 94),Z3209,Z3209⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z4742 u38 38) u72 72),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1491,Z5596,Z1491,Z1491⟩,⟨(R u113 Z2568 113),Z6340,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3397,Z7036,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3718,(R Z7236 u82 82),(R u65 Z31 65)⟩,⟨(R u15 Z766 15),(R Z4925 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1912,Z5956,Z1912,Z1912⟩,⟨(R u120 (R Z2906 u104 104) 120),Z6595,(R u120 (R Z2906 u104 104) 120),(R u120 (R Z2906 u104 104) 120)⟩⟩,⟨⟨(R u65 Z227 65),(R Z3976 u72 72),Z7395,(R u65 Z227 65)⟩,⟨Z1236,(R Z5118 u38 38),Z1236,Z1236⟩,⟨(R u106 Z2182 106),Z6080,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z3094 u44 44),Z6739,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z488,(R Z4428 u96 96),(R Z7732 u94 94),Z488⟩,⟨Z1371,(R Z5290 u84 84),Z1371,Z1371⟩,⟨Z2398,(R Z6202 u82 82),Z2398,Z2398⟩,⟨(R u127 Z3248 127),Z6855,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4771 u72 72) u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1519,(R Z5661 u96 96),Z1519,Z1519⟩,⟨(R u113 Z2632 113),Z6440,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3456,Z7078,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,(R Z7264 u82 82),(R u65 Z65 65)⟩,⟨(R Z886 u22 22),Z4990,(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R Z1971 u104 104),Z5984,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2965,Z6628,Z2965,Z2965⟩⟩,⟨⟨Z291,(R Z4078 u96 96),(R Z7585 u94 94),Z291⟩,⟨Z1283,(R Z5163 u38 38),Z1283,Z1283⟩,⟨(R u108 (R u106 Z2281 106) 108),Z6108,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u108 Z3117 108),(R Z6760 u82 82),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4530 u96 96),Z7804,(R u15 Z518 15)⟩,⟨Z1402,(R Z5512 u38 38),Z1402,Z1402⟩,⟨(R u49 Z2509 49),Z6234,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3264,Z6889,Z3264,Z3264⟩⟩,⟨⟨Z692,(R Z4822 u72 72),Z692,Z692⟩,⟨(R Z1631 u24 24),(R Z5728 u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2707 49),Z6482,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3521,Z7116,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3823,Z7305,(R u65 Z118 65)⟩,⟨(R Z969 u87 87),Z5032,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u40 Z2039 40),Z6016,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z3004,Z6694,Z3004,Z3004⟩⟩,⟨⟨(R u40 Z366 40),Z4166,Z7643,(R u40 Z366 40)⟩,⟨Z1300,(R Z5223 u84 84),Z1300,Z1300⟩,⟨Z2343,Z6146,Z2343,Z2343⟩,⟨Z3175,Z6790,Z3175,Z3175⟩⟩,⟨⟨Z567,Z4634,Z567,Z567⟩,⟨Z1430,(R Z5554 u38 38),Z1430,Z1430⟩,⟨(R u113 Z2534 113),Z6280,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3322,(R Z6971 u94 94),Z3322,Z3322⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z4857 u72 72) u96 96),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u36 Z1770 36),(R Z5805 u38 38),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2753,(R Z6528 u94 94),Z2753,Z2753⟩,⟨Z3585,Z7159,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3661,(R Z7199 u82 82),(R u65 Z19 65)⟩,⟨(R u79 Z751 79),(R Z4900 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u40 (R u36 Z1837 36) 40),Z5864,(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,⟨(R u127 (R u120 Z2834 120) 127),Z6566,(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩⟩,⟨⟨Z194,Z3880,(R Z7352 u94 94),Z194⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z5072 u84 84),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u106 Z2170 106),Z6054,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3051 127),Z6725,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4334 u38 38) u87 87),(R Z7695 u94 94),(R u65 Z450 65)⟩,⟨Z1343,(R (R Z5260 u84 84) u96 96),Z1343,Z1343⟩,⟨Z2382,(R Z6182 u82 82),Z2382,Z2382⟩,⟨Z3224,(R Z6837 u94 94),Z3224,Z3224⟩⟩,⟨⟨Z612,(R Z4750 u72 72),Z612,Z612⟩,⟨(R Z1496 u94 94),(R Z5606 u96 96),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2573 113),Z6348,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3417,(R Z7043 u82 82),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3733,(R (R Z7242 u82 82) u94 94),(R u1 Z36 1)⟩,⟨(R u79 Z788 79),(R Z4933 u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1922,Z5960,Z1922,Z1922⟩,⟨(R u49 Z2921 49),Z6606,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z3990 u72 72) u87 87),(R Z7423 u94 94),(R u65 Z238 65)⟩,⟨Z1256,Z5136,Z1256,Z1256⟩,⟨(R Z2214 u44 44),Z6088,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3099,Z6745,Z3099,Z3099⟩⟩,⟨⟨Z496,(R Z4470 u96 96),Z7757,Z496⟩,⟨Z1389,(R Z5305 u84 84),Z1389,Z1389⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6212 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3252 127),Z6862,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z671,(R (R Z4776 u72 72) u84 84),Z671,Z671⟩,⟨Z1553,(R Z5679 u38 38),Z1553,Z1553⟩,⟨(R u113 Z2636 113),Z6448,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3464,(R Z7096 u94 94),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3764,(R Z7287 u82 82),(R Z87 u82 82)⟩,⟨Z917,(R (R Z5003 u38 38) u96 96),Z917,Z917⟩,⟨(R Z1976 u104 104),Z5991,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2987,Z6662,Z2987,Z2987⟩⟩,⟨⟨Z300,Z4092,Z7604,Z300⟩,⟨Z1288,Z5171,Z1288,Z1288⟩,⟨Z2295,Z6122,Z2295,Z2295⟩,⟨(R u63 Z3128 63),Z6764,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4538 u96 96),Z7816,(R u15 Z530 15)⟩,⟨Z1406,(R Z5521 u96 96),Z1406,Z1406⟩,⟨(R u49 Z2515 49),Z6248,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3270 63),Z6898,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z696,(R Z4830 u72 72),Z696,Z696⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5743 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2718 49),Z6488,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3536,(R Z7120 u94 94),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3847,Z7324,(R u65 Z129 65)⟩,⟨Z978,Z5046,Z978,Z978⟩,⟨Z2096,Z6022,Z2096,Z2096⟩,⟨(R u106 Z3008 106),Z6700,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u1 Z408 1),Z4182,Z7651,(R u1 Z408 1)⟩,⟨Z1304,(R Z5229 u84 84),Z1304,Z1304⟩,⟨Z2348,Z6154,Z2348,Z2348⟩,⟨Z3188,(R Z6807 u94 94),Z3188,Z3188⟩⟩,⟨⟨(R Z588 u44 44),Z4680,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1443 u96 96),Z5560,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u113 Z2540 113),Z6288,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3326,Z6979,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4871 u38 38) u72 72),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1809,(R Z5812 u38 38),Z1809,Z1809⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),Z6536,(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,⟨Z3595,Z7170,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3690,(R Z7223 u82 82),(R u65 Z23 65)⟩,⟨(R u79 Z757 79),(R Z4912 u38 38),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1894 u38 38),Z5879,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2849 127),Z6572,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3884,Z7369,(R u1 Z201 1)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R Z5104 u96 96),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨(R u108 (R u106 Z2174 106) 108),Z6062,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u127 Z3062 127),Z6730,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z471,(R Z4366 u87 87),(R Z7709 u94 94),Z471⟩,⟨Z1355,(R (R Z5267 u84 84) u96 96),Z1355,Z1355⟩,⟨(R u106 Z2387 106),(R (R Z6190 u82 82) u94 94),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R Z3228 u94 94),Z6845,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4757 u72 72) u96 96),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1503,Z5628,Z1503,Z1503⟩,⟨(R u49 Z2597 49),Z6410,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3433,(R Z7051 u82 82),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3741,(R (R Z7247 u82 82) u94 94),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4966,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1957,(R Z5964 u82 82),Z1957,Z1957⟩,⟨(R u113 Z2943 113),Z6615,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4014 u38 38) u72 72),(R Z7442 u94 94),(R Z269 u38 38)⟩,⟨Z1262,(R Z5143 u96 96),Z1262,Z1262⟩,⟨Z2241,Z6095,Z2241,Z2241⟩,⟨Z3108,(R Z6749 u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u106 Z500 106),Z4494,Z7768,(R u106 Z500 106)⟩,⟨Z1394,(R Z5312 u84 84),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6222 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3256 127),Z6873,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z679,(R (R Z4783 u72 72) u84 84),Z679,Z679⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5707,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u36 Z2667 36),Z6455,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3491,Z7106,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3773,(R Z7291 u82 82),(R u1 Z92 1)⟩,⟨Z936,(R Z5011 u96 96),Z936,Z936⟩,⟨Z2019,Z5998,Z2019,Z2019⟩,⟨Z2992,Z6667,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z314 15),(R Z4122 u84 84),Z7631,(R u15 Z314 15)⟩,⟨Z1292,Z5183,Z1292,Z1292⟩,⟨Z2319,Z6130,Z2319,Z2319⟩,⟨(R u127 Z3152 127),Z6776,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4550 u96 96),Z7840,(R u79 Z544 79)⟩,⟨Z1410,Z5531,Z1410,Z1410⟩,⟨(R u113 Z2526 113),Z6255,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 (R u120 Z3292 120) 127),(R (R Z6906 u82 82) u94 94),(R u127 (R u120 Z3292 120) 127),(R u127 (R u120 Z3292 120) 127)⟩⟩,⟨⟨Z706,(R (R Z4840 u38 38) u72 72),Z706,Z706⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5752 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2732 113),(R Z6495 u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3555,(R Z7126 u94 94),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z147,Z3858,(R Z7332 u94 94),Z147⟩,⟨Z985,Z5052,Z985,Z985⟩,⟨(R Z2108 u42 42),Z6027,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3013,Z6706,Z3013,Z3013⟩⟩,⟨⟨(R u1 Z421 1),(R Z4206 u84 84),Z7659,(R u1 Z421 1)⟩,⟨Z1308,(R Z5234 u84 84),Z1308,Z1308⟩,⟨Z2364,Z6159,Z2364,Z2364⟩,⟨Z3196,Z6820,Z3196,Z3196⟩⟩,⟨⟨Z594,Z4706,Z594,Z594⟩,⟨Z1447,Z5573,Z1447,Z1447⟩,⟨(R u49 Z2544 49),Z6302,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3372,Z7023,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z735 15),(R Z4877 u72 72),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1814 u100 100),Z5826,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u120 Z2782 120),Z6546,(R u120 Z2782 120),(R u120 Z2782 120)⟩,⟨Z3614,(R Z7175 u82 82),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3703,(R Z7228 u82 82),(R u65 Z27 65)⟩,⟨(R u15 Z762 15),Z4919,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1900,Z5938,Z1900,Z1900⟩,⟨(R u120 Z2896 120),Z6588,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u1 Z213 1),Z3903,Z7376,(R u1 Z213 1)⟩,⟨(R Z1150 u24 24),Z5113,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6070,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3073,Z6735,Z3073,Z3073⟩⟩,⟨⟨(R Z483 u42 42),Z4406,(R Z7727 u94 94),(R Z483 u42 42)⟩,⟨Z1364,(R (R Z5283 u38 38) u84 84),Z1364,Z1364⟩,⟨(R u106 Z2391 106),(R Z6196 u82 82),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u63 Z3235 63),Z6850,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4764 u72 72),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1510,Z5648,Z1510,Z1510⟩,⟨(R u113 Z2621 113),Z6426,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3451,Z7064,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3747,(R Z7256 u82 82),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4978,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1967,Z5972,Z1967,Z1967⟩,⟨(R u113 Z2953 113),Z6622,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4054 u84 84),Z7484,(R (R Z273 u22 22) u38 38)⟩,⟨Z1268,(R Z5157 u38 38),Z1268,Z1268⟩,⟨(R u108 Z2274 108),(R Z6102 u82 82),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u108 Z3113 108),(R Z6754 u82 82),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z4518 u38 38) u96 96),Z7792,(R u106 Z504 106)⟩,⟨Z1398,(R (R Z5477 u38 38) u87 87),Z1398,Z1398⟩,⟨(R u40 Z2469 40),(R Z6228 u82 82),(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨(R u127 Z3260 127),Z6881,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z688,(R Z4813 u72 72),Z688,Z688⟩,⟨(R Z1627 u24 24),(R (R Z5721 u38 38) u96 96),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6464,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3498,Z7110,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z113,Z3813,Z7297,Z113⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5025 u38 38),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R Z2028 u104 104),Z6008,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2998,Z6672,Z2998,Z2998⟩⟩,⟨⟨(R u15 Z320 15),(R Z4146 u96 96),(R Z7639 u94 94),(R u15 Z320 15)⟩,⟨Z1296,Z5192,Z1296,Z1296⟩,⟨Z2331,Z6136,Z2331,Z2331⟩,⟨(R u127 Z3163 127),(R Z6782 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4606 u38 38),Z7850,(R u79 Z555 79)⟩,⟨Z1414,(R Z5538 u96 96),Z1414,Z1414⟩,⟨(R u113 Z2530 113),Z6264,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 (R u120 Z3298 120) 127),Z6920,(R u127 (R u120 Z3298 120) 127),(R u127 (R u120 Z3298 120) 127)⟩⟩,⟨⟨(R Z718 u94 94),(R (R (R Z4850 u38 38) u72 72) u96 96),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u106 Z1756 106),(R Z5794 u38 38),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2743 113),(R Z6512 u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3561,Z7137,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3864,Z7340,(R u36 Z160 36)⟩,⟨Z1023,(R Z5061 u84 84),Z1023,Z1023⟩,⟨(R u106 Z2116 106),Z6032,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3025 63),Z6711,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z429,(R Z4234 u84 84),Z7684,Z429⟩,⟨Z1330,(R Z5243 u84 84),Z1330,Z1330⟩,⟨(R (R Z2374 u38 38) u42 42),Z6164,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3200,Z6826,Z3200,Z3200⟩⟩,⟨⟨Z603,(R Z4733 u72 72),Z603,Z603⟩,⟨Z1467,Z5583,Z1467,Z1467⟩,⟨(R u49 Z2548 49),Z6316,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3380,Z7032,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z743 79),(R Z4882 u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u36 Z1821 36),Z5831,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u120 Z2793 120),Z6555,(R u120 Z2793 120),(R u120 Z2793 120)⟩,⟨Z3618,(R Z7179 u82 82),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3637,(R Z7187 u82 82),(R u1 Z9 1)⟩,⟨(R u79 Z748 79),(R Z4894 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u40 (R u36 Z1830 36) 40),Z5855,(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,⟨Z2806,Z6562,Z2806,Z2806⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3875,(R Z7349 u94 94),(R (R Z191 u84 84) u100 100)⟩,⟨(R Z1046 u22 22),(R Z5068 u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6042,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u127 Z3045 127),Z6719,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4322 u87 87),(R Z7691 u94 94),(R u65 Z446 65)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z5256 u84 84),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u106 Z2379 106),(R Z6172 u82 82),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3214,(R Z6831 u94 94),Z3214,Z3214⟩⟩,⟨⟨(R u108 Z609 108),(R Z4745 u72 72),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1492,Z5597,Z1492,Z1492⟩,⟨(R u113 Z2569 113),Z6342,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3405,(R Z7040 u82 82),Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3719,(R Z7237 u82 82),(R u65 Z32 65)⟩,⟨(R u15 Z767 15),(R (R Z4926 u84 84) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1918,Z5957,Z1918,Z1918⟩,⟨Z2912,Z6596,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z232 65),(R Z3978 u72 72),Z7396,(R u65 Z232 65)⟩,⟨Z1241,(R Z5127 u96 96),Z1241,Z1241⟩,⟨(R u106 Z2187 106),Z6085,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R Z3095 u44 44),Z6740,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u106 Z489 106),Z4450,Z7737,(R u106 Z489 106)⟩,⟨Z1376,(R Z5301 u84 84),Z1376,Z1376⟩,⟨Z2401,(R Z6204 u82 82),Z2401,Z2401⟩,⟨(R u127 Z3249 127),Z6857,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4772 u72 72) u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1521 u22 22),(R Z5662 u96 96),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u113 Z2633 113),Z6442,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3458,Z7079,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3760,(R Z7279 u82 82),(R u65 Z66 65)⟩,⟨(R Z887 u22 22),(R Z4991 u96 96),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1972 u104 104),(R Z5986 u94 94),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2966,Z6658,Z2966,Z2966⟩⟩,⟨⟨(R u86 Z292 86),(R Z4080 u96 96),(R Z7586 u94 94),(R u86 Z292 86)⟩,⟨Z1285,(R Z5164 u38 38),Z1285,Z1285⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6112,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3119,(R Z6761 u82 82),Z3119,Z3119⟩⟩,⟨⟨(R u15 Z519 15),(R Z4532 u96 96),Z7805,(R u15 Z519 15)⟩,⟨Z1403,Z5517,Z1403,Z1403⟩,⟨(R u49 Z2510 49),Z6242,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3265 63),(R Z6890 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z693,(R Z4824 u72 72),Z693,Z693⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5730 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2712 49),Z6483,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3522,Z7117,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3830,Z7306,(R u65 Z126 65)⟩,⟨Z972,Z5034,Z972,Z972⟩,⟨(R u40 (R u36 Z2048 36) 40),Z6018,(R u40 (R u36 Z2048 36) 40),(R u40 (R u36 Z2048 36) 40)⟩,⟨(R u106 Z3005 106),Z6695,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u40 Z368 40),Z4169,Z7644,(R u40 Z368 40)⟩,⟨Z1301,(R (R Z5224 u84 84) u96 96),Z1301,Z1301⟩,⟨Z2344,Z6147,Z2344,Z2344⟩,⟨Z3177,Z6791,Z3177,Z3177⟩⟩,⟨⟨Z579,Z4636,Z579,Z579⟩,⟨Z1436,(R Z5555 u38 38),Z1436,Z1436⟩,⟨(R u113 Z2536 113),Z6282,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3323,Z6972,Z3323,Z3323⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z4858 u72 72) u96 96),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u36 Z1773 36),(R Z5806 u38 38),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z6532 u94 94),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,⟨Z3589,Z7161,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3665,(R Z7215 u82 82),(R u65 Z20 65)⟩,⟨(R u79 Z752 79),(R Z4904 u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1871,Z5865,Z1871,Z1871⟩,⟨(R u127 (R u120 Z2837 120) 127),Z6567,(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩⟩,⟨⟨(R u1 Z195 1),Z3881,Z7359,(R u1 Z195 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z5093 u38 38) u87 87),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u106 Z2171 106),Z6056,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3056 127),Z6727,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4338 u87 87),(R Z7696 u94 94),(R u65 Z452 65)⟩,⟨Z1344,(R (R Z5263 u84 84) u96 96),Z1344,Z1344⟩,⟨Z2384,(R Z6184 u82 82),Z2384,Z2384⟩,⟨(R Z3225 u94 94),(R Z6838 u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z618,(R (R Z4751 u72 72) u84 84),Z618,Z618⟩,⟨(R Z1497 u94 94),(R Z5607 u96 96),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2575 113),Z6402,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3418,(R Z7044 u82 82),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3735,(R (R Z7244 u82 82) u94 94),(R u1 Z37 1)⟩,⟨(R u79 Z791 79),(R Z4935 u84 84),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1923,(R Z5961 u82 82),Z1923,Z1923⟩,⟨(R u49 Z2930 49),Z6607,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4002 u72 72),Z7424,(R u65 Z239 65)⟩,⟨Z1257,Z5137,Z1257,Z1257⟩,⟨(R u108 Z2217 108),Z6090,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3105 108),Z6746,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z497,(R Z4472 u96 96),Z7763,Z497⟩,⟨Z1390,(R Z5306 u84 84),Z1390,Z1390⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6218 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3253 127),Z6870,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z676,(R (R Z4778 u72 72) u84 84),Z676,Z676⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5693,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2645,(R Z6450 u94 94),Z2645,Z2645⟩,⟨Z3465,Z7097,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z88,Z3765,(R Z7288 u82 82),Z88⟩,⟨Z922,(R Z5004 u96 96),Z922,Z922⟩,⟨(R u40 Z1978 40),Z5992,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R Z2989 u42 42),Z6663,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u15 Z305 15),Z4106,Z7611,(R u15 Z305 15)⟩,⟨Z1289,Z5178,Z1289,Z1289⟩,⟨Z2300,Z6124,Z2300,Z2300⟩,⟨(R u63 Z3137 63),Z6767,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4540 u96 96),Z7837,(R u15 Z531 15)⟩,⟨Z1407,(R Z5523 u38 38),Z1407,Z1407⟩,⟨(R u49 Z2518 49),(R Z6250 u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3271 63),Z6899,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z697,(R Z4834 u72 72),Z697,Z697⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5746 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2719 49),Z6490,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3540,(R Z7122 u94 94),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3848,Z7328,(R u65 Z130 65)⟩,⟨Z979,Z5047,Z979,Z979⟩,⟨(R Z2104 u42 42),Z6023,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3009,Z6702,Z3009,Z3009⟩⟩,⟨⟨(R u1 Z411 1),Z4186,Z7656,(R u1 Z411 1)⟩,⟨Z1305,(R Z5230 u84 84),Z1305,Z1305⟩,⟨Z2351,Z6155,Z2351,Z2351⟩,⟨Z3190,Z6817,Z3190,Z3190⟩⟩,⟨⟨(R Z589 u44 44),Z4690,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1444 u84 84),Z5562,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨Z2541,Z6290,Z2541,Z2541⟩,⟨Z3327,(R Z6989 u94 94),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4872 u38 38) u72 72),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1810,(R Z5813 u38 38),Z1810,Z1810⟩,⟨(R (R Z2778 u22 22) u38 38),Z6538,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3596,Z7171,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3697,(R Z7224 u82 82),(R u65 Z24 65)⟩,⟨(R u15 Z759 15),Z4913,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1896 u38 38),Z5883,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u120 Z2886 120),Z6579,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R u1 Z206 1),Z3885,Z7371,(R u1 Z206 1)⟩,⟨Z1141,(R Z5106 u38 38),Z1141,Z1141⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6063,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u127 Z3063 127),(R Z6731 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z480,Z4374,(R Z7719 u94 94),Z480⟩,⟨Z1356,(R (R Z5277 u38 38) u84 84),Z1356,Z1356⟩,⟨Z2388,(R (R Z6192 u82 82) u94 94),Z2388,Z2388⟩,⟨(R Z3229 u94 94),Z6846,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4759 u38 38) u72 72),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1504,Z5638,Z1504,Z1504⟩,⟨(R u49 Z2598 49),Z6412,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3434,(R Z7052 u82 82),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3742,(R Z7248 u82 82),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4968 u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1958,Z5966,Z1958,Z1958⟩,⟨(R u113 Z2946 113),Z6616,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4034 u72 72),Z7444,(R (R Z270 u22 22) u38 38)⟩,⟨Z1264,(R Z5144 u96 96),Z1264,Z1264⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6098,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u108 Z3109 108),(R Z6751 u82 82),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u106 Z501 106),Z4498,Z7775,(R u106 Z501 106)⟩,⟨Z1395,(R Z5419 u87 87),Z1395,Z1395⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6224 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3257 127),Z6878,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z682,(R (R (R Z4802 u72 72) u87 87) u96 96),Z682,Z682⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5717 u38 38) u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2669 u56 56),Z6456,(R Z2669 u56 56),(R Z2669 u56 56)⟩,⟨Z3493,(R Z7107 u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3774,(R Z7292 u82 82),(R u1 Z100 1)⟩,⟨Z937,(R Z5021 u38 38),Z937,Z937⟩,⟨(R Z2024 u104 104),Z6000,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u106 Z2994 106),Z6668,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4130 u87 87),Z7632,(R u15 Z315 15)⟩,⟨Z1293,Z5185,Z1293,Z1293⟩,⟨Z2326,Z6131,Z2326,Z2326⟩,⟨(R u127 Z3153 127),Z6777,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4552 u96 96),Z7841,(R u79 Z545 79)⟩,⟨Z1411,(R (R Z5533 u38 38) u96 96),Z1411,Z1411⟩,⟨(R u113 Z2527 113),Z6256,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3293 127),(R Z6907 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z708,(R Z4843 u72 72),Z708,Z708⟩,⟨Z1712,(R Z5790 u38 38),Z1712,Z1712⟩,⟨(R u113 Z2733 113),(R Z6496 u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3557,(R Z7127 u94 94),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z153,Z3860,Z7333,Z153⟩,⟨Z986,Z5053,Z986,Z986⟩,⟨(R u106 Z2110 106),Z6028,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3018,Z6707,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4210 u84 84) u96 96),Z7664,(R u1 Z423 1)⟩,⟨Z1317,(R Z5235 u84 84),Z1317,Z1317⟩,⟨(R (R Z2369 u38 38) u42 42),Z6160,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3197,Z6821,Z3197,Z3197⟩⟩,⟨⟨(R u108 Z595 108),Z4714,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1452,Z5577,Z1452,Z1452⟩,⟨(R u49 Z2545 49),Z6304,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3375,Z7024,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z737 15),(R Z4878 u72 72),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1815 u100 100),Z5827,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u120 (R u86 Z2783 86) 120),Z6547,(R u120 (R u86 Z2783 86) 120),(R u120 (R u86 Z2783 86) 120)⟩,⟨Z3615,(R Z7176 u82 82),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3704,(R Z7229 u82 82),(R u65 Z28 65)⟩,⟨(R u15 Z763 15),Z4920,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1901,Z5942,Z1901,Z1901⟩,⟨(R u120 (R u88 Z2898 88) 120),Z6590,(R u120 (R u88 Z2898 88) 120),(R u120 (R u88 Z2898 88) 120)⟩⟩,⟨⟨(R u65 Z221 65),(R Z3907 u84 84),Z7386,(R u65 Z221 65)⟩,⟨(R Z1153 u24 24),Z5114,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2179 106),Z6072,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3082,Z6736,Z3082,Z3082⟩⟩,⟨⟨(R Z484 u42 42),Z4418,(R Z7728 u94 94),(R Z484 u42 42)⟩,⟨Z1366,(R (R Z5284 u38 38) u84 84),Z1366,Z1366⟩,⟨(R u106 Z2392 106),(R Z6198 u82 82),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u63 Z3241 63),Z6852,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4766 u72 72),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1512,(R (R Z5654 u38 38) u96 96),Z1512,Z1512⟩,⟨(R u113 Z2622 113),Z6434,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3452,Z7066,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3749,(R Z7259 u82 82),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4980 u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1968,Z5978,Z1968,Z1968⟩,⟨(R u113 Z2955 113),Z6623,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4056 u84 84),(R Z7567 u94 94),(R u86 Z281 86)⟩,⟨Z1273,(R Z5159 u38 38),Z1273,Z1273⟩,⟨(R u108 Z2275 108),(R Z6103 u82 82),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u108 Z3114 108),(R Z6755 u82 82),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u106 Z505 106),(R (R Z4520 u38 38) u96 96),Z7794,(R u106 Z505 106)⟩,⟨Z1399,(R Z5484 u87 87),Z1399,Z1399⟩,⟨(R Z2477 u44 44),(R Z6230 u82 82),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3261 127),Z6882,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z689,(R (R Z4815 u72 72) u96 96),Z689,Z689⟩,⟨(R Z1628 u24 24),(R (R Z5723 u38 38) u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2700,Z6471,Z2700,Z2700⟩,⟨Z3500,Z7112,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3814,Z7299,(R u65 Z115 65)⟩,⟨(R (R Z965 u84 84) u87 87),(R Z5027 u38 38),(R (R Z965 u84 84) u87 87),(R (R Z965 u84 84) u87 87)⟩,⟨Z2029,Z6013,Z2029,Z2029⟩,⟨(R u106 Z3001 106),Z6690,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4148 u96 96),(R Z7640 u94 94),(R u79 Z341 79)⟩,⟨Z1297,(R (R Z5208 u84 84) u87 87),Z1297,Z1297⟩,⟨Z2338,Z6138,Z2338,Z2338⟩,⟨(R u127 Z3164 127),Z6783,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4608 u38 38),Z7851,(R u79 Z556 79)⟩,⟨Z1416,(R Z5540 u96 96),Z1416,Z1416⟩,⟨(R u113 Z2531 113),Z6270,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3317,(R Z6921 u94 94),Z3317,Z3317⟩⟩,⟨⟨Z719,(R (R Z4851 u72 72) u96 96),Z719,Z719⟩,⟨(R u106 Z1758 106),(R Z5795 u38 38),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2744 113),(R Z6520 u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3572,Z7144,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3866,Z7341,(R u36 Z161 36)⟩,⟨Z1037,(R (R Z5062 u84 84) u96 96),Z1037,Z1037⟩,⟨Z2135,(R Z6034 u82 82),Z2135,Z2135⟩,⟨(R u63 Z3031 63),Z6712,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4238 u84 84),Z7685,(R u65 Z434 65)⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z5245 u84 84),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R u106 Z2375 106),Z6166,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3201,Z6827,Z3201,Z3201⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z4734 u72 72) u84 84),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1470,Z5586,Z1470,Z1470⟩,⟨(R u49 Z2549 49),Z6328,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3392,Z7033,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z744 79),(R Z4889 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u36 Z1822 36),Z5833,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u120 (R u86 Z2794 86) 120),Z6556,(R u120 (R u86 Z2794 86) 120),(R u120 (R u86 Z2794 86) 120)⟩,⟨Z3619,(R Z7180 u82 82),Z3619,Z3619⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30760 ok30760)
