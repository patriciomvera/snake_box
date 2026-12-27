import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H4_R1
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
private def s19278 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 756683910288834576) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1071961176664227982) (lf 122604673597448) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 843811) (lf 101158828245028) (lf 843811) (lf 843811)) (lf 3342661)) (node (node (lf 1946296333) (lf 927837185984806936) (lf 1946296333) (lf 1946296333)) (node (lf 8120639513) (lf 1004403883113906214) (lf 8120639513) (lf 8120639513)) (node (lf 2072805) (lf 828760191729549360) (lf 2072805) (lf 2072805)) (lf 878294295977984016)) (node (node (lf 10330428900450345598984) (lf 9298023790048298139676) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1712327) (lf 9002677715489687502856) (lf 1712327) (lf 1712327)) (node (lf 8389615675) (lf 8560280153176907939914) (lf 8389615675) (lf 8389615675)) (lf 85768349704220)) (node (node (lf 12953329809) (lf 927837188803641390) (lf 12953329809) (lf 12953329809)) (node (lf 14698569875) (lf 127550328537100) (lf 14698569875) (lf 14698569875)) (lf 3227907) (lf 1080971125838446656))) (node (node (node (lf 872488965) (lf 8855274904083629555728) (lf 872488965) (lf 872488965)) (node (lf 3959873587) (lf 122608700391436) (lf 3959873587) (lf 3959873587)) (node (lf 8929278100447367282850) (lf 936849882931986468) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490139)) (node (node (lf 7600842263877932630150) (lf 102262634922008) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1126004372998078618) (lf 122609640030256) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16040714415) (lf 936857579513495600) (lf 16040714415) (lf 16040714415)) (lf 1080953530431176720)) (node (node (lf 1286173) (lf 9298239962830412316700) (lf 1286173) (lf 1286173)) (node (lf 1053962173398212802) (lf 936823494652854280) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 14020102025499227619420) (lf 107213658980392)) (node (node (lf 100616656707719) (lf 1080963973644025910) (lf 100616656707719) (lf 100616656707719)) (node (lf 65426781003847) (lf 1044949469739221004) (lf 65426781003847) (lf 65426781003847)) (lf 3244315) (lf 131954482479190))) (node (node (node (lf 4764803079) (lf 1134986279256768528) (lf 4764803079) (lf 4764803079)) (node (lf 7852204069) (lf 882810540257738772) (lf 7852204069) (lf 7852204069)) (node (lf 16040927463) (lf 1098992666072973348) (lf 16040927463) (lf 16040927463)) (lf 3457393)) (node (node (lf 936836693155233928) (lf 131949449314328) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1581247) (lf 1004417079266902084) (lf 1581247) (lf 1581247)) (node (lf 7852679219) (lf 9002947954557074407474) (lf 7852679219) (lf 7852679219)) (lf 105564055535640)) (node (node (lf 270351) (lf 864783493874843688) (lf 270351) (lf 270351)) (node (lf 1695823) (lf 8117504215927661133832) (lf 1695823) (lf 1695823)) (lf 115457138689183988937637950) (lf 878304194132918326)) (node (node (lf 57727649128487) (lf 9298086860234290741312) (lf 57727649128487) (lf 57727649128487)) (node (lf 9224371956382669815962) (lf 801722100888240148) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3211559) (lf 138551552344184))) (node (node (node (lf 9740061028098481635332) (lf 981870486713761816) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 9076653869361651925158) (lf 122607894986788) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16175145191) (lf 8560118003799113007142) (lf 16175145191) (lf 16175145191)) (lf 3441021)) (node (node (lf 10537312389) (lf 783712102841171996) (lf 10537312389) (lf 10537312389)) (node (lf 614467) (lf 1044957722653294666) (lf 614467) (lf 614467)) (node (lf 16980549875) (lf 9002947957855609290808) (lf 16980549875) (lf 16980549875)) (lf 756690501989851164)) (node (node (lf 1564815) (lf 7084369475098456277038) (lf 1564815) (lf 1564815)) (node (lf 62128917192783) (lf 114354578292748) (lf 62128917192783) (lf 62128917192783)) (lf 8658067569) (lf 107214866743354)) (node (node (lf 128104447402121) (lf 1080977168320561230) (lf 128104447402121) (lf 128104447402121)) (node (lf 138553297944732) (lf 9002902902068126203924) (lf 138553297944732) (lf 138553297944732)) (lf 3391803) (lf 6862891436130552741904)))) (node (node (node (node (lf 1335429) (lf 783705505771405328) (lf 1335429) (lf 1335429)) (node (lf 35737416622097) (lf 860288693024784392) (lf 35737416622097) (lf 35737416622097)) (node (lf 1990885) (lf 120952453464100) (lf 1990885) (lf 1990885)) (lf 3391821)) (node (node (lf 5301723147) (lf 95665565057048) (lf 5301723147) (lf 5301723147)) (node (lf 66524279021593) (lf 1004417077253636134) (lf 66524279021593) (lf 66524279021593)) (node (lf 7584211047) (lf 1098976173398310960) (lf 7584211047) (lf 7584211047)) (lf 837759150552727568)) (node (node (lf 6107144219) (lf 9298086840443081441308) (lf 6107144219) (lf 6107144219)) (node (lf 1712325) (lf 828737101985251336) (lf 1712325) (lf 1712325)) (lf 16980599027) (lf 1080953531236483100)) (node (node (lf 319523) (lf 1080959575597514798) (lf 319523) (lf 319523)) (node (lf 1728709) (lf 882806686598234124) (lf 1728709) (lf 1728709)) (lf 3293449) (lf 1135014321366990912))) (node (node (node (lf 1409392645) (lf 8043645186436697161744) (lf 1409392645) (lf 1409392645)) (node (lf 837769598262853778) (lf 122609505796108) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 7047258149) (lf 936856480001851428) (lf 7047258149) (lf 7047258149)) (lf 3440993)) (node (node (lf 26939175837705) (lf 105559559241752) (lf 26939175837705) (lf 26939175837705)) (node (lf 1532061) (lf 1004411580500721714) (lf 1532061) (lf 1532061)) (node (lf 62129454063665) (lf 1044949469739221040) (lf 62129454063665) (lf 62129454063665)) (lf 1134996725959720976)) (node (node (lf 10478164982626875818004) (lf 783718700582027304) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 8634058124478159274122) (lf 7231925392399170682888) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2072827) (lf 864786796906020910)) (node (node (lf 6715398561535624495238) (lf 9298239977124063477814) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 51133398278219) (lf 747678904554389524) (lf 51133398278219) (lf 51133398278219)) (lf 3490077) (lf 1080983768276009050))) (node (node (node (lf 11208302727) (lf 79172891050000) (lf 11208302727) (lf 11208302727)) (node (lf 1499191) (lf 1004417076045676564) (lf 1499191) (lf 1499191)) (node (lf 16040911015) (lf 828753594659766310) (lf 16040911015) (lf 16040911015)) (lf 3252619)) (node (node (lf 5570453523) (lf 6715371533333206204444) (lf 5570453523) (lf 5570453523)) (node (lf 1581121) (lf 1044957722250641476) (lf 1581121) (lf 1581121)) (node (lf 16846332147) (lf 7453367412465659838520) (lf 16846332147) (lf 16846332147)) (lf 10939449368)) (node (node (lf 778263) (lf 927833888658145320) (lf 778263) (lf 778263)) (node (lf 100949364644900102929432590) (lf 81367081844748) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 2105567) (lf 100066497577014)) (node (node (lf 31339370061861) (lf 981890278326222912) (lf 31339370061861) (lf 31339370061861)) (node (lf 53332555816989) (lf 936830091722620948) (lf 53332555816989) (lf 53332555816989)) (lf 3326251) (lf 819734300642705424))) (node (node (node (lf 9731907717) (lf 1134992876326060056) (lf 9731907717) (lf 9731907717)) (node (lf 1515577) (lf 122609103093796) (lf 1515577) (lf 1515577)) (node (lf 1925227) (lf 8560172046994641551398) (lf 1925227) (lf 1925227)) (lf 3383707)) (node (node (lf 3691192343) (lf 783712105122873372) (lf 3691192343) (lf 3691192343)) (node (lf 1663171) (lf 1099000919389798492) (lf 1663171) (lf 1663171)) (node (lf 8121147447) (lf 8117477227315245695044) (lf 8121147447) (lf 8121147447)) (lf 783715955829489692)) (node (node (lf 2214830105) (lf 819750797746552878) (lf 2214830105) (lf 2214830105)) (node (lf 6510223377) (lf 91262686642188) (lf 6510223377) (lf 6510223377)) (lf 8658034785) (lf 1135009371618508858)) (node (node (lf 127554691580040) (lf 1080983764853325914) (lf 127554691580040) (lf 127554691580040)) (node (lf 778327) (lf 9002947938064399990804) (lf 778327) (lf 778327)) (lf 3350935) (lf 702640713149677584)))) (node (node (node (node (lf 1335431) (lf 9297942718657935556624) (lf 1335431) (lf 1335431)) (node (lf 62126769446953) (lf 1004413776705437704) (lf 62126769446953) (lf 62126769446953)) (node (lf 1990887) (lf 882803388063301668) (lf 1990887) (lf 1990887)) (lf 3490127)) (node (node (lf 9731956871) (lf 100062001020952) (lf 9731956871) (lf 9731956871)) (node (lf 12886417590) (lf 1099000915765919782) (lf 12886417590) (lf 12886417590)) (node (lf 16175194347) (lf 1044936275599491120) (lf 16175194347) (lf 16175194347)) (lf 927831143100301328)) (node (node (lf 10537361555) (lf 981870487116922908) (lf 10537361555) (lf 10537361555)) (node (lf 1613961) (lf 1098953083654012936) (lf 1613961) (lf 1613961)) (lf 16846315707) (lf 1135014318951071772)) (node (node (lf 1466531) (lf 9298239972726016966702) (lf 1466531) (lf 1466531)) (node (lf 1810629) (lf 1044936275599491084) (lf 1810629) (lf 1810629)) (lf 3490065) (lf 1080977171206242382))) (node (node (node (lf 4630683653) (lf 9298023783451228373008) (lf 4630683653) (lf 4630683653)) (node (lf 8929061901273685835922) (lf 127558314950668) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1908965) (lf 936857579513495588) (lf 1908965) (lf 1908965)) (lf 3539297)) (node (node (lf 44533509398537) (lf 113256140750872) (lf 44533509398537) (lf 44533509398537)) (node (lf 2072769) (lf 882810542673657912) (lf 2072769) (lf 2072769)) (node (lf 16175194345) (lf 7674674294856513683506) (lf 16175194345) (lf 16175194345)) (lf 92369915805720)) (node (node (lf 10537361557) (lf 7084369471799921393704) (lf 10537361557) (lf 10537361557)) (node (lf 6241738821) (lf 7674674271766769500168) (lf 6241738821) (lf 6241738821)) (lf 16980549853) (lf 981880387217866798)) (node (node (lf 8486322024707295297670) (lf 102262635233338) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 138003542139083) (lf 882786895388770324) (lf 138003542139083) (lf 138003542139083)) (lf 3490079) (lf 10939727968))) (node (node (node (lf 11208417415) (lf 1134986279257047056) (lf 11208417415) (lf 11208417415)) (node (lf 101717107957927) (lf 105014500835364) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076870068535266164902) (lf 1044926379994775590) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3449251)) (node (node (lf 14161191059) (lf 8043537106642709839900) (lf 14161191059) (lf 14161191059)) (node (lf 11806492703664705503264) (lf 1004418178912763974) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 16846315731) (lf 9002893914660080746552) (lf 16846315731) (lf 16846315731)) (lf 13087014936)) (node (node (lf 1319055) (lf 981877084186689576) (lf 1319055) (lf 1319055)) (node (lf 8191291231262545068174) (lf 990873288056143884) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2056383) (lf 1080963977066709046)) (node (node (lf 57728185999397) (lf 105561170116672) (lf 57728185999397) (lf 57728185999397)) (node (lf 8389402717) (lf 7231925398996240449556) (lf 8389402717) (lf 8389402717)) (lf 3375413) (lf 981863889643962384))) (node (node (node (lf 1138699) (lf 864783491727163416) (lf 1138699) (lf 1138699)) (node (lf 8120639543) (lf 122610311200804) (lf 8120639543) (lf 8120639543)) (node (lf 2056427) (lf 8560226090190170095654) (lf 2056427) (lf 2056427)) (lf 89620667195420)) (node (node (lf 12282159239) (lf 9297978754052024352796) (lf 12282159239) (lf 12282159239)) (node (lf 1630279) (lf 828737101985054728) (lf 1630279) (lf 1630279)) (node (lf 135805928259766) (lf 8560280149878373056580) (lf 135805928259766) (lf 135805928259766)) (lf 864780749122306076)) (node (node (lf 2214797329) (lf 837765196256067630) (lf 2214797329) (lf 2214797329)) (node (lf 14027448465) (lf 1044926379994693644) (lf 14027448465) (lf 14027448465)) (lf 8657838145) (lf 105564055715904)) (node (node (lf 10994736874783047434250) (lf 1135039055815114848) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12987084341976450695248) (lf 882796790993436708) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3473729) (lf 6420223621556246741008)))) (node (node (node (node (lf 1335443) (lf 819734305072136208) (lf 1335443) (lf 1335443)) (node (lf 11216124826914795094032) (lf 14965571596) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1925315) (lf 1044932977064558628) (lf 1925315) (lf 1925315)) (lf 3539287)) (node (node (lf 13892706443) (lf 927843783054671896) (lf 13892706443) (lf 13892706443)) (node (lf 67623924883483) (lf 105015708942384) (lf 67623924883483) (lf 67623924883483)) (node (lf 16040943823) (lf 936856480001851440) (lf 16040943823) (lf 16040943823)) (lf 981874338628845584)) (node (node (lf 14698111123) (lf 1080949679992864796) (lf 14698111123) (lf 14698111123)) (node (lf 1044949476048404616) (lf 8560036922513145774088) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 9298289549712696230074) (lf 864783498371137576)) (node (node (lf 88859811084653856798556166) (lf 864791192066850870) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1613973) (lf 1098986069003108364) (lf 1613973) (lf 1613973)) (lf 3408153) (lf 119859854393430))) (node (node (node (lf 1105927) (lf 927820696129224720) (lf 1105927) (lf 1105927)) (node (lf 3422855189) (lf 1004393986301149204) (lf 3422855189) (lf 3422855189)) (node (lf 7986815079) (lf 1044946171204288548) (lf 7986815079) (lf 7986815079)) (lf 3342691)) (node (node (lf 87970662170760) (lf 1135026961187029016) (lf 87970662170760) (lf 87970662170760)) (node (lf 532543) (lf 1099000916973879352) (lf 532543) (lf 532543)) (node (lf 17248952529) (lf 8117459203021131530290) (lf 17248952529) (lf 17248952529)) (lf 100066497314840)) (node (node (lf 14832345237) (lf 837761896110571560) (lf 14832345237) (lf 14832345237)) (node (lf 5436383245) (lf 7453367386077380771848) (lf 5436383245) (lf 5436383245)) (lf 1007735) (lf 1080971124630487086)) (node (node (lf 22542605918217) (lf 1135009369001230394) (lf 22542605918217) (lf 22542605918217)) (node (lf 9224371956933029675210) (lf 1098959680723779604) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3227941) (lf 131952335061104))) (node (node (node (lf 13745036271621) (lf 837755296490422296) (lf 13745036271621) (lf 13745036271621)) (node (lf 135802102669479) (lf 14965669924) (lf 135802102669479) (lf 135802102669479)) (node (lf 66528037642341) (lf 9002812839971183280166) (lf 66528037642341) (lf 66528037642341)) (lf 3219847)) (node (node (lf 1946361877) (lf 9297915703657241051164) (lf 1946361877) (lf 1946361877)) (node (lf 1153027620231119008) (lf 1004417079669555274) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 2007157) (lf 7674755362948341383224) (lf 2007157) (lf 2007157)) (lf 138546786885656)) (node (node (lf 1269903) (lf 1134999473396383784) (lf 1269903) (lf 1269903)) (node (lf 1712209) (lf 97859890610188) (lf 1712209) (lf 1712209)) (lf 1827007) (lf 878307492936286266)) (node (node (lf 57727649128457) (lf 1135012667536113728) (lf 57727649128457) (lf 57727649128457)) (node (lf 16980353243) (lf 7674674278363839266836) (lf 16980353243) (lf 16980353243)) (lf 3424567) (lf 1134986279256260624))) (node (node (node (lf 5033517067) (lf 1134999473395925016) (lf 5033517067) (lf 5033517067)) (node (lf 4362543129) (lf 122606686912550) (lf 4362543129) (lf 4362543129)) (node (lf 1974507) (lf 882806686598234154) (lf 1974507) (lf 1974507)) (lf 107212047581200)) (node (node (lf 84626873552489231146975240) (lf 864776896133988380) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 13893165191) (lf 1098953083653816328) (lf 13893165191) (lf 13893165191)) (node (lf 13872528070710259417144) (lf 8117477228414757322822) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 89620667351068)) (node (node (lf 6509830161) (lf 8855301942174068244526) (lf 6509830161) (lf 6509830161)) (node (lf 1728595) (lf 107756703318028) (lf 1728595) (lf 1728595)) (lf 141304157569216) (lf 105564055797824)) (node (node (lf 104465350049934) (lf 122606687084582) (lf 104465350049934) (lf 104465350049934)) (node (lf 12987084341976450596896) (lf 1044926379994693668) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3178821) (lf 756683908007133200))))) (node (node (node (node (node (lf 1106053) (lf 9297915697060171284496) (lf 1106053) (lf 1106053)) (node (lf 35737416622121) (lf 1004393985495842824) (lf 35737416622121) (lf 35737416622121)) (node (lf 106994141370981130044981282) (lf 107756703318052) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162439)) (node (node (lf 1171471) (lf 981880382318559256) (lf 1171471) (lf 1171471)) (node (lf 35737953443865) (lf 1004410480183771174) (lf 35737953443865) (lf 35737953443865)) (node (lf 138554573144292) (lf 882803388063301680) (lf 138554573144292) (lf 138554573144292)) (lf 878297594512916496)) (node (node (lf 10330428900450345582600) (lf 927827290917290012) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 14027382921) (lf 747672307484622856) (lf 14027382921) (lf 14027382921)) (node (lf 8255332443) (lf 9003002014245277368400) (lf 8255332443) (lf 8255332443)) (lf 89620667432988)) (node (node (lf 105563922071696) (lf 95663954772014) (lf 105563922071696) (lf 105563922071696)) (node (lf 16309182611) (lf 134148203610124) (lf 16309182611) (lf 16309182611)) (lf 3293443) (lf 105564055994432))) (node (node (node (lf 1409359877) (lf 837748703581650960) (lf 1409359877) (lf 1409359877)) (node (lf 102816619585683) (lf 122608834625548) (lf 102816619585683) (lf 102816619585683)) (node (lf 1876069) (lf 1044936275599491108) (lf 1876069) (lf 1876069)) (lf 3318163)) (node (node (lf 1187857) (lf 1135009369000722456) (lf 1187857) (lf 1187857)) (node (lf 1581243) (lf 134155384815664) (lf 1581243) (lf 1581243)) (node (lf 8855513644349823500462) (lf 936859778536783920) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 1080971122617221136)) (node (node (lf 51129237020685) (lf 1134992876326813724) (lf 51129237020685) (lf 51129237020685)) (node (lf 981897982089117834) (lf 990866690986606600) (lf 981897982089117834) (lf 981897982089117834)) (lf 1711438235534573660) (lf 1134999476013858856)) (node (node (lf 127005875314855) (lf 100063611977782) (lf 127005875314855) (lf 127005875314855)) (node (lf 12618104422856248672278) (lf 1098992666072973324) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3375389) (lf 138551552344150))) (node (node (node (lf 4765048839) (lf 981863890047156240) (lf 4765048839) (lf 4765048839)) (node (lf 7852204053) (lf 1004410478975811604) (lf 7852204053) (lf 7852204053)) (node (lf 16577798375) (lf 990907372917112868) (lf 16577798375) (lf 16577798375)) (lf 3482023)) (node (node (lf 114359947894920) (lf 1135039055815114776) (lf 114359947894920) (lf 114359947894920)) (node (lf 1564859) (lf 945863686705791044) (lf 1564859) (lf 1564859)) (node (lf 8255332435) (lf 9003001997752602951730) (lf 8255332435) (lf 8255332435)) (lf 107215269134360)) (node (node (lf 221207) (lf 8855301938875533361192) (lf 221207) (lf 221207)) (node (lf 44535523139655) (lf 8560280116893024223240) (lf 44535523139655) (lf 44535523139655)) (lf 2105595) (lf 864791194952532022)) (node (node (lf 31338833174537) (lf 105559559422016) (lf 31338833174537) (lf 31338833174537)) (node (lf 1810525) (lf 828743699055116308) (lf 1810525) (lf 1810525)) (lf 3227943) (lf 702640708586242064))) (node (node (node (lf 9740061028098951421956) (lf 85768349646872) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 9076653869361651925142) (lf 107764957872164) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15638257833) (lf 9002839861568947552294) (lf 15638257833) (lf 15638257833)) (lf 3506557)) (node (node (lf 85771907383428) (lf 8043564128240474112028) (lf 85771907383428) (lf 85771907383428)) (node (lf 680003) (lf 990906280049344592) (lf 680003) (lf 680003)) (node (lf 16980549861) (lf 8560280143281303289912) (lf 16980549861) (lf 16980549861)) (lf 756694358065217564)) (node (node (lf 1826959) (lf 819750795464851502) (lf 1826959) (lf 1826959)) (node (lf 53331750412305) (lf 120952453365772) (lf 53331750412305) (lf 53331750412305)) (lf 8658067553) (lf 1080966176089964602)) (node (node (lf 128105521160329) (lf 1135020364117508174) (lf 128105521160329) (lf 128105521160329)) (node (lf 1826911) (lf 7674755343157132083220) (lf 1826911) (lf 1826911)) (lf 3440955) (lf 7084252365015470014480)))) (node (node (node (node (lf 1597573) (lf 783705506442493968) (lf 1597573) (lf 1597573)) (node (lf 62126769446959) (lf 882810539452432392) (lf 62126769446959) (lf 62126769446959)) (node (lf 1876163) (lf 127550328537124) (lf 1876163) (lf 1876163)) (lf 3359055)) (node (node (lf 5301723143) (lf 1135002771930857496) (lf 5301723143) (lf 5301723143)) (node (lf 106115288719529) (lf 1004418176765280294) (lf 106115288719529) (lf 106115288719529)) (node (lf 7584211023) (lf 882806686598234160) (lf 7584211023) (lf 7584211023)) (lf 878304191582781456)) (node (node (lf 6107127819) (lf 981870486714236956) (lf 6107127819) (lf 6107127819)) (node (lf 15638077637) (lf 936823494652755976) (lf 15638077637) (lf 15638077637)) (lf 16980599019) (lf 89620667629596)) (node (node (lf 352291) (lf 95665565466670) (lf 352291) (lf 352291)) (node (lf 2007251) (lf 909828284765110284) (lf 2007251) (lf 2007251)) (lf 3326217) (lf 113262784593998))) (node (node (node (lf 2483134469) (lf 864770299735310352) (lf 2483134469) (lf 2483134469)) (node (lf 1089973376620322978) (lf 122609640030220) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 7852564549) (lf 990899676335603748) (lf 7852564549) (lf 7852564549)) (lf 3473761)) (node (node (lf 44531361882121) (lf 1080969471201902616) (lf 44531361882121) (lf 44531361882121)) (node (lf 2072763) (lf 1044940128856637490) (lf 2072763) (lf 2072763)) (node (lf 13577380161132323209296) (lf 1098992666072973360) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 1135014318145765392)) (node (node (lf 10478164982626875817996) (lf 8855220874082240544808) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 5436432453) (lf 9002812823478508863496) (lf 5436432453) (lf 5436432453)) (lf 17249050869) (lf 878307492130979886)) (node (node (lf 8486322024707362447522) (lf 8855301948771138011194) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 51133398278171) (lf 81367081975828) (lf 51133398278171) (lf 51133398278171)) (lf 3522845) (lf 119859854639194))) (node (node (node (lf 13355786375) (lf 1134986279256850448) (lf 13355786375) (lf 13355786375)) (node (lf 93694038668630720082395158) (lf 1004418175557320724) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16577781959) (lf 882796790993518630) (lf 16577781959) (lf 16577781959)) (lf 3375481)) (node (node (lf 10134659219) (lf 7084306414808068325404) (lf 10134659219) (lf 10134659219)) (node (lf 11806208975238511067168) (lf 1098986074036666436) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 16443662515) (lf 7674728341350577111096) (lf 16443662515) (lf 16443662515)) (lf 13086933016)) (node (node (lf 86441664369572614215221262) (lf 8855364989270316662824) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 114912858300559) (lf 828743699054886924) (lf 114912858300559) (lf 114912858300559)) (lf 2105535) (lf 107214598225974)) (node (node (lf 26940786647049) (lf 981890279936835648) (lf 26940786647049) (lf 26940786647049)) (node (lf 8389369947) (lf 990873288056373268) (lf 8389369947) (lf 8389369947)) (lf 3359023) (lf 837748699420622864))) (node (node (node (lf 11342520453) (lf 783718697226534936) (lf 11342520453) (lf 11342520453)) (node (lf 4362543159) (lf 122609505796132) (lf 4362543159) (lf 4362543159)) (node (lf 8255266891) (lf 7674737338654227218470) (lf 8255266891) (lf 8255266891)) (lf 3408255)) (node (node (lf 5838675991) (lf 9297942725255005323292) (lf 5838675991) (lf 5838675991)) (node (lf 1728707) (lf 666607512983797768) (lf 1728707) (lf 1728707)) (node (lf 7986667575) (lf 8117504248913009967172) (lf 7986667575) (lf 7986667575)) (lf 878301993364799516)) (node (node (lf 2214830097) (lf 9297978763947629002798) (lf 2214830097) (lf 2214830097)) (node (lf 7583965201) (lf 828753594659684364) (lf 7583965201) (lf 7583965201)) (lf 8658034753) (lf 1135014320964337722)) (node (node (lf 1044936279962468488) (lf 119854821277786) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 778319) (lf 9003056024455457079316) (lf 778319) (lf 778319)) (lf 3375425) (lf 8855139796094808195088)))) (node (node (node (node (lf 1597575) (lf 7084369458605781860368) (lf 1597575) (lf 1597575)) (node (lf 62125695639569) (lf 1099000913752653832) (lf 62125695639569) (lf 62125695639569)) (node (lf 1892547) (lf 891810587452260388) (lf 1892547) (lf 1892547)) (lf 3162451)) (node (node (lf 11745239183) (lf 1080963973643681816) (lf 11745239183) (lf 11745239183)) (node (lf 12416630952) (lf 107764957872170) (lf 12416630952) (lf 12416630952)) (node (lf 16175194343) (lf 1098979471933243440) (lf 16175194343) (lf 16175194343)) (lf 927848735286345744)) (node (node (lf 10537361547) (lf 8855419025868775440412) (lf 10537361547) (lf 10537361547)) (node (lf 1908945) (lf 747672308155727880) (lf 1908945) (lf 1908945)) (lf 16846250203) (lf 783718705078321192)) (node (node (lf 10773348921001831055364) (lf 1135002771931463726) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 2007261) (lf 909834881834975244) (lf 2007261) (lf 2007261)) (lf 3522833) (lf 113260637388878))) (node (node (node (lf 4630814725) (lf 8043708236831480463376) (lf 4630814725) (lf 4630814725)) (node (lf 3825623077) (lf 105013292859412) (lf 3825623077) (lf 3825623077)) (node (lf 2007269) (lf 1098987168514752548) (lf 2007269) (lf 2007269)) (lf 3162467)) (node (node (lf 82209907356971112272592904) (lf 1080977167783411736) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 16980123805) (lf 1004411580903374904) (lf 16980123805) (lf 16980123805)) (node (lf 16175194321) (lf 7674728338052042227762) (lf 16175194321) (lf 16175194321)) (lf 107213658325016)) (node (node (lf 14832345243) (lf 819747497601056808) (lf 14832345243) (lf 14832345243)) (node (lf 5033730061) (lf 8117396129536604045320) (lf 5033730061) (lf 5033730061)) (lf 2072797) (lf 95668451147822)) (node (node (lf 1384489) (lf 1135009369001033786) (lf 1384489) (lf 1384489)) (node (lf 121510733373595) (lf 891794094777729044) (lf 121510733373595) (lf 121510733373595)) (lf 3522847) (lf 13087211616))) (node (node (node (lf 13356032135) (lf 756690501989793816) (lf 13356032135) (lf 13356032135)) (node (lf 101717107957911) (lf 122606686879780) (lf 101717107957911) (lf 101717107957911)) (node (lf 1908841) (lf 1098969576328527910) (lf 1908841) (lf 1908841)) (lf 3506553)) (node (node (lf 14161436819) (lf 756690505747988508) (lf 14161436819) (lf 14161436819)) (node (lf 96718788228421268019740704) (lf 1004423676470984774) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16846315699) (lf 8117459206319666413624) (lf 16846315699) (lf 16846315699)) (lf 131952334995480)) (node (node (lf 1564833) (lf 9298140890235679752232) (lf 1564833) (lf 1564833)) (node (lf 8781650092566125297806) (lf 1098959680723648524) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2023663) (lf 100066497855542)) (node (node (lf 57727112224777) (lf 1135012667535917120) (lf 57727112224777) (lf 57727112224777)) (node (lf 6510321693) (lf 7305712375291212873748) (lf 6510321693) (lf 6510321693)) (lf 3424565) (lf 79171279847440))) (node (node (node (lf 2885787659) (lf 92365419511832) (lf 2885787659) (lf 2885787659)) (node (lf 35737953558553) (lf 127556167467044) (lf 35737953558553) (lf 35737953558553)) (node (lf 1925323) (lf 828760191729549354) (lf 1925323) (lf 1925323)) (lf 13086933027)) (node (node (lf 100065692762246) (lf 8855274910680699322396) (lf 100065692762246) (lf 100065692762246)) (node (lf 12027736546106338197510) (lf 882780298318807048) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66528306077753) (lf 9003002007648207601732) (lf 66528306077753) (lf 66528306077753)) (lf 878307490923020316)) (node (node (lf 4362346521) (lf 9297996778346138517550) (lf 4362346521) (lf 4362346521)) (node (lf 132505178595473) (lf 101158828195852) (lf 132505178595473) (lf 132505178595473)) (lf 17249050865) (lf 981890282822516800)) (node (node (lf 1433647) (lf 138546787582048) (lf 1433647) (lf 1433647)) (node (lf 12986944728738600452128) (lf 909818389160312868) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3506497) (lf 6862945479326081286160)))) (node (node (node (node (lf 1597587) (lf 9297978747454954586128) (lf 1597587) (lf 1597587)) (node (lf 11216124835161333678096) (lf 122606686879756) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1925283) (lf 1098976173398310948) (lf 1925283) (lf 1925283)) (lf 3359067)) (node (node (lf 11745222791) (lf 981886979388424216) (lf 11745222791) (lf 11745222791)) (node (lf 11585104751532957909034) (lf 122607894986800) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16040943791) (lf 990899676335603760) (lf 16040943791) (lf 16040943791)) (lf 981891930814890000)) (node (node (lf 14698111115) (lf 85769960816668) (lf 14698111115) (lf 14698111115)) (node (lf 1663051) (lf 828737101985300488) (lf 1663051) (lf 1663051)) (lf 2072701) (lf 927848736896958504)) (node (node (lf 88859811120682653817520134) (lf 100062001283126) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 2007189) (lf 936859778536783884) (lf 2007189) (lf 2007189)) (lf 3424537) (lf 10939531350))) (node (node (node (lf 1006706695) (lf 9298086833846011674640) (lf 1006706695) (lf 1006706695)) (node (lf 7852154917) (lf 860285395295158292) (lf 7852154917) (lf 7852154917)) (node (lf 7047274567) (lf 945870276460675108) (lf 7047274567) (lf 7047274567)) (lf 3178857)) (node (node (lf 936836693155233928) (lf 131948912312344) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 516155) (lf 891820491177246788) (lf 516155) (lf 516155)) (node (lf 1153054011731804368) (lf 9002902918560800620594) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 107214597963800)) (node (node (lf 990879889489084564) (lf 8855274917277769089064) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 6241787917) (lf 8117450172732132589576) (lf 6241787917) (lf 6241787917)) (lf 1007727) (lf 95668451344430)) (node (node (lf 57727112241189) (lf 927847082797678656) (lf 57727112241189) (lf 57727112241189)) (node (lf 8191345281055680184474) (lf 7674593213570546450452) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3309861) (lf 131954482544752))) (node (node (node (lf 22541666230281) (lf 864776894657298456) (lf 22541666230281) (lf 22541666230281)) (node (lf 100617327796375) (lf 105015306240036) (lf 100617327796375) (lf 100617327796375)) (node (lf 66528037642281) (lf 7231952430489609371686) (lf 66528037642281) (lf 66528037642281)) (lf 3375485)) (node (node (lf 1677893637) (lf 6715398554930970476572) (lf 1677893637) (lf 1677893637)) (node (lf 1597507) (lf 990902981514461258) (lf 1597507) (lf 1597507)) (node (lf 8121131123) (lf 8117477220718175928376) (lf 8121131123) (lf 8121131123)) (lf 138549404860440)) (node (node (lf 1564827) (lf 1080956277599633448) (lf 1564827) (lf 1564827)) (node (lf 6510223439) (lf 101158828146700) (lf 6510223439) (lf 6510223439)) (lf 9445859000902036996286) (lf 107214866661434)) (node (node (lf 57728185999369) (lf 1080977167783559246) (lf 57728185999369) (lf 57728185999369)) (node (lf 14832853149) (lf 9002839851673342902292) (lf 14832853149) (lf 14832853149)) (lf 3506487) (lf 6198808649475800924176))) (node (node (node (lf 13624270987) (lf 819750793317302296) (lf 13624270987) (lf 13624270987)) (node (lf 8120705081) (lf 860285396503117862) (lf 8120705081) (lf 8120705081)) (node (lf 2072811) (lf 1044936275599491114) (lf 2072811) (lf 2072811)) (lf 734172510832263184)) (node (node (lf 10330320810210796666888) (lf 864776896805077020) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1035941177349128326) (lf 666607514057605128) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13872528070710125199416) (lf 8117504252211544850506) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 107212853395484)) (node (node (lf 6510092321) (lf 864786794020339758) (lf 6510092321) (lf 6510092321)) (node (lf 12470512451469747699730) (lf 111055640854540) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 3162371) (lf 105559559266368)) (node (node (lf 130854635823270) (lf 122608834625599) (lf 130854635823270) (lf 130854635823270)) (node (lf 843877) (lf 101158828195876) (lf 843877) (lf 843877)) (lf 3195205) (lf 8043537100045640073232))))) (node (node (node (node (node (lf 1138821) (lf 6715398548333900709904) (lf 1138821) (lf 1138821)) (node (lf 26941189333009) (lf 105012487651336) (lf 26941189333009) (lf 26941189333009)) (node (lf 1892581) (lf 108856349163556) (lf 1892581) (lf 1892581)) (lf 3293511)) (node (node (lf 3154255887) (lf 95663954444312) (lf 3154255887) (lf 3154255887)) (node (lf 66524816023593) (lf 1004411579695415334) (lf 66524816023593) (lf 66524816023593)) (node (lf 1957999) (lf 891810587452260400) (lf 1957999) (lf 1957999)) (lf 819744752043212816)) (node (node (lf 1269787) (lf 927827291588378652) (lf 1269787) (lf 1269787)) (node (lf 1908935) (lf 74770012209160) (lf 1908935) (lf 1908935)) (lf 8255266907) (lf 85768349966364)) (node (node (lf 1335331) (lf 1080959575597432878) (lf 1335331) (lf 1335331)) (node (lf 1089990970752647314) (lf 882803388063301644) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 3178761) (lf 107215269593152))) (node (node (node (lf 2483101701) (lf 7600923328666862616592) (lf 2483101701) (lf 2483101701)) (node (lf 133603213631667) (lf 122609103093772) (lf 133603213631667) (lf 133603213631667)) (node (lf 7852597349) (lf 1098979471933243428) (lf 7852597349) (lf 7852597349)) (lf 3375457)) (node (node (lf 26939175854093) (lf 927847081589604376) (lf 26939175854093) (lf 26939175854093)) (node (lf 12953542813) (lf 882810542271004722) (lf 12953542813) (lf 12953542813)) (node (lf 1974385) (lf 990902974870536240) (lf 1974385) (lf 1974385)) (lf 89619862323216)) (node (node (lf 10477894764999764770828) (lf 6862972514117985091624) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1053955576127045770) (lf 1044909887320358920) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 1711438235534524508) (lf 819750800632234030)) (node (node (lf 127005875364007) (lf 1135007169977778230) (lf 127005875364007) (lf 127005875364007)) (node (lf 12618104422856248573974) (lf 1044956066809085964) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3391773) (lf 119857706958938))) (node (node (node (lf 9597689991) (lf 9298140877041540218896) (lf 9597689991) (lf 9597689991)) (node (lf 7852040213) (lf 1004411578487455764) (lf 7852040213) (lf 7852040213)) (node (lf 15638257831) (lf 1099005860212703268) (lf 15638257831) (lf 15638257831)) (lf 3506545)) (node (node (lf 1812111379) (lf 138546787581976) (lf 1812111379) (lf 1812111379)) (node (lf 1564855) (lf 1004423676336767044) (lf 1564855) (lf 1564855)) (node (lf 7718199347) (lf 9003056040948131495986) (lf 7718199347) (lf 7718199347)) (lf 113260637044760)) (node (node (lf 778267) (lf 864783495485456424) (lf 778267) (lf 778267)) (node (lf 61028197556295) (lf 9003001974662858768392) (lf 61028197556295) (lf 61028197556295)) (lf 2105591) (lf 927841589735833654)) (node (node (lf 57728185999399) (lf 1080969471202082880) (lf 57728185999399) (lf 57728185999399)) (node (lf 6510321755) (lf 882786895388868628) (lf 6510321755) (lf 6510321755)) (lf 3309863) (lf 756683904919994384))) (node (node (node (lf 9731907719) (lf 1080949679992307736) (lf 9731907719) (lf 9731907719)) (node (lf 9076653869361651826838) (lf 122608700391460) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16175145129) (lf 7453367402570055188518) (lf 16175145129) (lf 16175145129)) (lf 3539325)) (node (node (lf 1237015) (lf 783712103512260636) (lf 1237015) (lf 1237015)) (node (lf 1614019) (lf 1044957723055947856) (lf 1614019) (lf 1614019)) (node (lf 138554908754148) (lf 7674737355146901635140) (lf 138554908754148) (lf 138554908754148)) (lf 756690503801831452)) (node (node (lf 8191210140627507527822) (lf 819750796135940142) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 62127843434513) (lf 127550328438796) (lf 62127843434513) (lf 62127843434513)) (lf 8658067521) (lf 102265521111098)) (node (node (lf 101166412513416) (lf 8053850198) (lf 101166412513416) (lf 101166412513416)) (node (lf 794719) (lf 8117504222524730900500) (lf 794719) (lf 794719)) (lf 3506491) (lf 7600761199080276983824)))) (node (node (node (node (lf 1138823) (lf 8855220860888101011472) (lf 1138823) (lf 1138823)) (node (lf 62125695688721) (lf 1004411577682149384) (lf 62125695688721) (lf 62125695688721)) (node (lf 1876131) (lf 134148203610148) (lf 1876131) (lf 1876131)) (lf 3408207)) (node (node (lf 5301985295) (lf 837769590141796376) (lf 5301985295) (lf 5301985295)) (node (lf 105565532897448) (lf 1004423674323501094) (lf 105565532897448) (lf 105565532897448)) (node (lf 7584210991) (lf 936849882931986480) (lf 7584210991) (lf 7584210991)) (lf 864780748316999696)) (node (node (lf 6107389979) (lf 85768350122012) (lf 6107389979) (lf 6107389979)) (node (lf 14027366537) (lf 990866690986508296) (lf 14027366537) (lf 14027366537)) (lf 16980599003) (lf 107212853674012)) (node (node (lf 417827) (lf 1135002771931267118) (lf 417827) (lf 417827)) (node (lf 1728661) (lf 936849882931986444) (lf 1728661) (lf 1728661)) (lf 3408145) (lf 113260637192270))) (node (node (node (lf 4630618117) (lf 8855301925681393827856) (lf 4630618117) (lf 4630618117)) (node (lf 1089971177395601554) (lf 120959097602060) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 7852564517) (lf 1044942872669356068) (lf 7852564517) (lf 7852564517)) (lf 3490145)) (node (node (lf 44533509398541) (lf 105561169854488) (lf 44533509398541) (lf 44533509398541)) (node (lf 16980074653) (lf 1098983324385181746) (lf 16980074653) (lf 16980074653)) (node (lf 13577380161132323012656) (lf 1044956066809086000) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 89620666875928)) (node (node (lf 10478164980977407000588) (lf 783718702192640040) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 6241787979) (lf 7231952413996934955016) (lf 6241787979) (lf 6241787979)) (lf 2105597) (lf 95668451065902)) (node (node (lf 8486285992611741450374) (lf 102261024538682) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 67626072694811) (lf 801722100888141844) (lf 67626072694811) (lf 67626072694811)) (lf 3359007) (lf 131952334995552))) (node (node (node (lf 11208351879) (lf 1080943083460100112) (lf 11208351879) (lf 11208351879)) (node (lf 93696104730989123407855638) (lf 1004423673115541524) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16577781927) (lf 936839987327270950) (lf 16577781927) (lf 16577781927)) (lf 3408249)) (node (node (lf 10403094675) (lf 7600815248872875294748) (lf 10403094675) (lf 10403094675)) (node (lf 11806492703664705568816) (lf 1099000917779185732) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 16577880275) (lf 8117450199120411656248) (lf 16577880275) (lf 16577880275)) (lf 119859854393368)) (node (node (lf 1319067) (lf 92365419888680) (lf 1319067) (lf 1319067)) (node (lf 131405532717199) (lf 882786895388639244) (lf 131405532717199) (lf 131405532717199)) (lf 2056439) (lf 100066497658934)) (node (node (lf 57727649128485) (lf 9298140903429819285568) (lf 57727649128485) (lf 57727649128485)) (node (lf 6241869853) (lf 1098959680723877908) (lf 6241869853) (lf 6241869853)) (lf 3178801) (lf 864770297587499024))) (node (node (node (lf 11342585993) (lf 819747494782369816) (lf 11342585993) (lf 11342585993)) (node (lf 3825655849) (lf 122609640030244) (lf 3825655849) (lf 3825655849)) (node (lf 7181262891) (lf 7674755353052736733222) (lf 7181262891) (lf 7181262891)) (lf 3441023)) (node (node (lf 5838921751) (lf 819740899860201500) (lf 5838921751) (lf 5838921751)) (node (lf 1459221259480481796) (lf 74769206706184) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16577880247) (lf 8560226106682844512324) (lf 16577880247) (lf 16577880247)) (lf 837759151358033948)) (node (node (lf 4362346525) (lf 7084387489496965791790) (lf 4362346525) (lf 4362346525)) (node (lf 62128917192721) (lf 882796790993436684) (lf 62128917192721) (lf 62128917192721)) (lf 8657969249) (lf 927847087293972544)) (node (node (lf 127555698237576) (lf 1135026961187078234) (lf 127555698237576) (lf 127555698237576)) (node (lf 1827035) (lf 91262686642212) (lf 1827035) (lf 1827035)) (lf 3408193) (lf 702640714760290320)))) (node (node (node (node (lf 1204363) (lf 819734303461523472) (lf 1204363) (lf 1204363)) (node (lf 62126769446929) (lf 122605478772748) (lf 62126769446929) (lf 62126769446929)) (node (lf 1892515) (lf 936846584397053988) (lf 1892515) (lf 1892515)) (lf 3359063)) (node (node (lf 13892722831) (lf 100063611633688) (lf 13892722831) (lf 13892722831)) (node (lf 12886417576) (lf 122608834625578) (lf 12886417576) (lf 12886417576)) (node (lf 16175194319) (lf 891820483057057840) (lf 16175194319) (lf 16175194319)) (lf 89619862044688)) (node (node (lf 14698127515) (lf 981870488727535644) (lf 14698127515) (lf 14698127515)) (node (lf 1712265) (lf 6789149491433807593480) (lf 1712265) (lf 1712265)) (lf 16846250171) (lf 837761900606865448)) (node (node (lf 1368103) (lf 837769592020877366) (lf 1368103) (lf 1368103)) (node (lf 1810581) (lf 936856480001851404) (lf 1810581) (lf 1810581)) (lf 3326229) (lf 113262784872526))) (node (node (node (lf 10000343173) (lf 927820694518611984) (lf 10000343173) (lf 10000343173)) (node (lf 3825623061) (lf 122605478903828) (lf 3825623061) (lf 3825623061)) (node (lf 1876165) (lf 936859778536783908) (lf 1876165) (lf 1876165)) (lf 3195235)) (node (node (lf 82209907429036952849072140) (lf 1135020364117164056) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 2072733) (lf 936853738202202168) (lf 2072733) (lf 2072733)) (node (lf 17248952553) (lf 8117450195821876772914) (lf 17248952553) (lf 17248952553)) (lf 95668450738200)) (node (node (lf 10805813397) (lf 819747499211669544) (lf 10805813397) (lf 10805813397)) (node (lf 6241738765) (lf 8560117987306438590472) (lf 6241738765) (lf 6241738765)) (lf 1056891) (lf 107214061436974)) (node (node (lf 26940786663461) (lf 1080966173204283450) (lf 26940786663461) (lf 26940786663461)) (node (lf 138003407855819) (lf 936830091722522644) (lf 138003407855819) (lf 138003407855819)) (lf 3178789) (lf 138549404860512))) (node (node (node (lf 1122313) (lf 783712100156669976) (lf 1122313) (lf 1122313)) (node (lf 135802102669491) (lf 14965620772) (lf 135802102669491) (lf 135802102669491)) (node (lf 66528037642343) (lf 6789203551122010554406) (lf 66528037642343) (lf 66528037642343)) (lf 3539321)) (node (node (lf 7748434236364146507923) (lf 8855193845887406506012) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526433) (lf 1099000917913403462) (lf 12953526433) (lf 12953526433)) (node (lf 16309182643) (lf 8560181064089500958776) (lf 16309182643) (lf 16309182643)) (lf 10939727896)) (node (node (lf 1826977) (lf 1080956277062631464) (lf 1826977) (lf 1826977)) (node (lf 8781650092566125265038) (lf 91262015537164) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1958111) (lf 107214598504502)) (node (node (lf 31339370061833) (lf 1080969471739166784) (lf 31339370061833) (lf 31339370061833)) (node (lf 68725987057693) (lf 7674647256766074994708) (lf 68725987057693) (lf 68725987057693)) (lf 3359031) (lf 1080943082922508304))) (node (node (node (lf 2885804043) (lf 1080956277062172696) (lf 2885804043) (lf 2885804043)) (node (lf 66524279136281) (lf 134153237332004) (lf 66524279136281) (lf 66524279136281)) (node (lf 16040943819) (lf 936846584397053994) (lf 16040943819) (lf 16040943819)) (lf 10939531331)) (node (node (lf 13745439023113) (lf 9297996768450533867548) (lf 13745439023113) (lf 13745439023113)) (node (lf 12027736550504384708614) (lf 909801896485683208) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13872528070710259515448) (lf 9003056050843736145988) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 927831143905607708)) (node (node (lf 6509830169) (lf 864786791738638382) (lf 6509830169) (lf 6509830169)) (node (lf 16174948497) (lf 97859890708492) (lf 16174948497) (lf 16174948497)) (lf 17249050817) (lf 981891934036115520)) (node (node (lf 26941189349415) (lf 1135039055815180400) (lf 26941189349415) (lf 26941189349415)) (node (lf 12987084341976450695200) (lf 936839987327189028) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3522881) (lf 7084306408210998558736)))) (node (node (node (node (lf 7158066364012550996100) (lf 7084387473004291375120) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11216124835161333628944) (lf 14965669900) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 1990851) (lf 882806686598234148) (lf 1990851) (lf 1990851)) (lf 3391835)) (node (node (lf 13892706439) (lf 102261024309272) (lf 13892706439) (lf 13892706439)) (node (lf 11585104751532957909018) (lf 111063492804656) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16040911055) (lf 1044942872669356080) (lf 16040911055) (lf 16040911055)) (lf 89619862126608)) (node (node (lf 14698373275) (lf 1134992876326617116) (lf 14698373275) (lf 14698373275)) (node (lf 6107553867) (lf 801715503818473480) (lf 6107553867) (lf 6107553867)) (lf 14020102025499227619420) (lf 107213658701864)) (node (node (lf 100617059377319) (lf 100063611895862) (lf 100617059377319) (lf 100617059377319)) (node (lf 14832672917) (lf 990902974870536204) (lf 14832672917) (lf 14832672917)) (lf 3473689) (lf 13087014998))) (node (node (node (lf 1543577607) (lf 79171280355344) (lf 1543577607) (lf 1543577607)) (node (lf 7852154901) (lf 1004400583371014164) (lf 7852154901) (lf 7852154901)) (node (lf 7047274535) (lf 990906273405468708) (lf 7047274535) (lf 7047274535)) (lf 3211625)) (node (node (lf 114358941237384) (lf 8053850136) (lf 114358941237384) (lf 114358941237384)) (node (lf 516151) (lf 1004411581708681284) (lf 516151) (lf 516151)) (node (lf 1990771) (lf 8117477217419641045042) (lf 1990771) (lf 1990771)) (lf 102265520603160)) (node (node (lf 270363) (lf 837761897721184296) (lf 270363) (lf 270363)) (node (lf 6241689613) (lf 9002893888271801679880) (lf 6241689613) (lf 6241689613)) (lf 1007711) (lf 107214061633582)) (node (node (lf 31339370061863) (lf 8855365002464456196160) (lf 31339370061863) (lf 31339370061863)) (node (lf 9224371956933029675162) (lf 9002758786880050085908) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3326245) (lf 1135039058432458864))) (node (node (node (lf 9739988966106397196292) (lf 927827290380009496) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 135801968418983) (lf 122607492284452) (lf 135801968418983) (lf 135801968418983)) (node (lf 13282160193960349040680) (lf 7305739406784581795878) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3391869)) (node (node (lf 10182728842672787832836) (lf 6862972507520915324956) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 565315) (lf 1004423676739420234) (lf 565315) (lf 565315)) (node (lf 8389599349) (lf 8117504242315940200504) (lf 8389599349) (lf 8389599349)) (lf 138546787147800)) (node (node (lf 1826971) (lf 9298239969427482083368) (lf 1826971) (lf 1826971)) (node (lf 7583965263) (lf 107756703219724) (lf 7583965263) (lf 7583965263)) (lf 2105473) (lf 981891933633462330)) (node (node (lf 101716168335497) (lf 113257751511118) (lf 101716168335497) (lf 101716168335497)) (node (lf 139103053766813) (lf 7674728321559367811092) (lf 139103053766813) (lf 139103053766813)) (lf 3522871) (lf 6420169578360718196752))) (node (node (node (lf 13624369291) (lf 837765192095219736) (lf 13624369291) (lf 13624369291)) (node (lf 3825541145) (lf 1004400584578973734) (lf 3825541145) (lf 3825541145)) (node (lf 1974501) (lf 1098979471933243434) (lf 1974501) (lf 1974501)) (lf 878287698908119056)) (node (node (lf 10330428900450345598996) (lf 8855301932278463594524) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 14027382981) (lf 6567707497755597504520) (lf 14027382981) (lf 14027382981)) (node (lf 2056315) (lf 8560226109981379395658) (lf 2056315) (lf 2056315)) (lf 981874339434151964)) (node (node (lf 10805813393) (lf 9298023799943902789678) (lf 10805813393) (lf 10805813393)) (node (lf 12470512453668770955282) (lf 114354578391052) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 3187075) (lf 107215269396544)) (node (node (lf 130854635823246) (lf 1004384089891045384) (lf 130854635823246) (lf 130854635823246)) (node (lf 942183) (lf 114354578341924) (lf 942183) (lf 942183)) (lf 3227973) (lf 756683908678221840))))) (node (node (node (node (node (lf 1204357) (lf 7084333429808762830864) (lf 1204357) (lf 1204357)) (node (lf 62125695688745) (lf 860285394489851912) (lf 62125695688745) (lf 62125695688745)) (node (lf 1925349) (lf 114354578391076) (lf 1925349) (lf 1925349)) (lf 3342663)) (node (node (lf 5301739535) (lf 1080959575597105176) (lf 5301739535) (lf 5301739535)) (node (lf 66524816023577) (lf 1004413778718703654) (lf 66524816023577) (lf 66524816023577)) (node (lf 7584211051) (lf 936846584397054000) (lf 7584211051) (lf 7584211051)) (lf 878301992559493136)) (node (node (lf 3959660571) (lf 927827293198991388) (lf 3959660571) (lf 3959660571)) (node (lf 1630345) (lf 801715503818375176) (lf 1630345) (lf 1630345)) (lf 8255135803) (lf 107212853477404)) (node (node (lf 303139) (lf 981880382721572910) (lf 303139) (lf 303139)) (node (lf 1810643) (lf 1098976173398310924) (lf 1810643) (lf 1810643)) (lf 3211529) (lf 1135012670153392192))) (node (node (node (lf 4630585349) (lf 864770299064221712) (lf 4630585349) (lf 4630585349)) (node (lf 133602945163411) (lf 114362027737100) (lf 133602945163411) (lf 133602945163411)) (node (lf 7047258181) (lf 909834881834975268) (lf 7047258181) (lf 7047258181)) (lf 3408225)) (node (node (lf 26939175854089) (lf 981890277923356696) (lf 26939175854089) (lf 26939175854089)) (node (lf 16980123835) (lf 1004410480989077554) (lf 16980123835) (lf 16980123835)) (node (lf 70926084153393) (lf 990906273405468720) (lf 70926084153393) (lf 70926084153393)) (lf 107212048367632)) (node (node (lf 85837127537679366701088780) (lf 7084333443002902364200) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1053962173196812426) (lf 1098953083654111240) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 16980599029) (lf 837765199141748782)) (node (node (lf 127005875298439) (lf 1080963974181027894) (lf 127005875298439) (lf 127005875298439)) (node (lf 1794139) (lf 1098999263142838284) (lf 1794139) (lf 1794139)) (lf 3440925) (lf 119859854442586))) (node (node (node (lf 10134560903) (lf 1080943082923098128) (lf 10134560903) (lf 10134560903)) (node (lf 1387172460663029780) (lf 1004413777510744084) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 16040911047) (lf 801731996492890150) (lf 16040911047) (lf 16040911047)) (lf 3539313)) (node (node (lf 5570207763) (lf 6420223628153316507676) (lf 5570207763) (lf 5570207763)) (node (lf 1564847) (lf 1044942878508122180) (lf 1564847) (lf 1564847)) (node (lf 16577896691) (lf 7305793459875714990136) (lf 16577896691) (lf 16577896691)) (lf 113262784528408)) (node (node (lf 188431) (lf 9298023796645367906344) (lf 188431) (lf 188431)) (node (lf 100949364644900102929465358) (lf 81366276538380) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2105583) (lf 927848737836482614)) (node (node (lf 57727112241161) (lf 1135012667535835200) (lf 57727112241161) (lf 57727112241161)) (node (lf 68725987057755) (lf 909808493555744788) (lf 68725987057755) (lf 68725987057755)) (lf 3195179) (lf 783705503086870544))) (node (node (node (lf 11342520455) (lf 85769960259608) (lf 11342520455) (lf 11342520455)) (node (lf 9076653868811560468630) (lf 122608834625572) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1080992019110461608) (lf 7674728331454972461094) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3359103)) (node (node (lf 1677910023) (lf 8855220867485170778140) (lf 1677910023) (lf 1677910023)) (node (lf 1630403) (lf 1099000918718709842) (lf 1630403) (lf 1630403)) (node (lf 8121147479) (lf 7674755369545411149892) (lf 8121147479) (lf 8121147479)) (lf 878294296783290396)) (node (node (lf 1318945) (lf 8855256906177794457646) (lf 1318945) (lf 1318945)) (node (lf 7584096337) (lf 134148203511820) (lf 7584096337) (lf 7584096337)) (lf 8658034801) (lf 107214866939962)) (node (node (lf 127555698237606) (lf 138546787385430) (lf 127555698237606) (lf 127555698237606)) (node (lf 778331) (lf 8560226080294565445652) (lf 778331) (lf 778331)) (lf 3522875) (lf 8043483056850111528976)))) (node (node (node (node (lf 1204359) (lf 783705508053106704) (lf 1204359) (lf 1204359)) (node (lf 35737416572945) (lf 909832137216704520) (lf 35737416572945) (lf 35737416572945)) (node (lf 1925351) (lf 828760191729549348) (lf 1925351) (lf 1925351)) (lf 3457359)) (node (node (lf 9731956875) (lf 864791188308672536) (lf 9731956875) (lf 9731956875)) (node (lf 105565532897448) (lf 1098983323579875366) (lf 105565532897448) (lf 105565532897448)) (node (lf 7449731119) (lf 990893079265738800) (lf 7449731119) (lf 7449731119)) (lf 878307490117713936)) (node (node (lf 85232590957988797898440714) (lf 85769960734748) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1908933) (lf 1044909887320260616) (lf 1908933) (lf 1908933)) (lf 16846315739) (lf 1134996726765027356)) (node (node (lf 1368227) (lf 1080959576134516782) (lf 1368227) (lf 1368227)) (node (lf 16443400341) (lf 990893079265738764) (lf 16443400341) (lf 16443400341)) (lf 3457297) (lf 113262784675918))) (node (node (node (lf 2483200005) (lf 864770301345923088) (lf 2483200005) (lf 2483200005)) (node (lf 1089973376418857106) (lf 122610311200780) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 6778560549) (lf 1098986069003108388) (lf 6778560549) (lf 6778560549)) (lf 3514795)) (node (node (lf 26940249612297) (lf 1135012667535654936) (lf 26940249612297) (lf 26940249612297)) (node (lf 1581213) (lf 1099000916571226162) (lf 1581213) (lf 1581213)) (node (lf 111225898279995991730552880) (lf 1098999263142838320) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 107212852920344)) (node (node (lf 10478164982626875768844) (lf 9297942731852075089960) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 5436432397) (lf 7305739390291907379208) (lf 5436432397) (lf 5436432397)) (lf 2072821) (lf 107214061355054)) (node (node (lf 8486322021408760414342) (lf 1080966172667281466) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 104576584825608357357895706) (lf 828743699055018004) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3440927) (lf 131954482479200))) (node (node (node (lf 13355835527) (lf 9298239956233342550032) (lf 13355835527) (lf 13355835527)) (node (lf 93696104730989123407757334) (lf 1099000914557960212) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15503777959) (lf 990883183661023270) (lf 15503777959) (lf 15503777959)) (lf 3424633)) (node (node (lf 12013707411) (lf 756690505076899868) (lf 12013707411) (lf 12013707411)) (node (lf 11806492703664705568800) (lf 1004413780866187334) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577880243) (lf 8560172056890246201400) (lf 16577880243) (lf 16577880243)) (lf 10939531288)) (node (node (lf 1319063) (lf 1134999473396301864) (lf 1319063) (lf 1319063)) (node (lf 8781650092566125297862) (lf 936830091722391564) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2056431) (lf 107214598307894)) (node (node (lf 31338833158153) (lf 1080969471202164800) (lf 31338833158153) (lf 31338833158153)) (node (lf 68725718605853) (lf 6789203541226405904404) (lf 68725718605853) (lf 68725718605853)) (lf 3244337) (lf 927820693310210064))) (node (node (node (lf 756683911430455428) (lf 837761893560287256) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3825655833) (lf 120959097602084) (lf 3825655833) (lf 3825655833)) (node (lf 1958123) (lf 8560199068592405823526) (lf 1958123) (lf 1958123)) (lf 3539327)) (node (node (lf 12282159251) (lf 8855256896282189807644) (lf 12282159251) (lf 12282159251)) (node (lf 1613957) (lf 801715503818178568) (lf 1613957) (lf 1613957)) (node (lf 16577781943) (lf 9002947964452679057476) (lf 16577781943) (lf 16577781943)) (lf 878304192388087836)) (node (node (lf 6509830173) (lf 837765194645454894) (lf 6509830173) (lf 6509830173)) (node (lf 16174948559) (lf 936839987327189004) (lf 16174948559) (lf 16174948559)) (lf 8657969217) (lf 927848738507571264)) (node (node (lf 58827026554891) (lf 131949449314400) (lf 58827026554891) (lf 58827026554891)) (node (lf 1827023) (lf 828753594659684388) (lf 1827023) (lf 1827023)) (lf 3440961) (lf 9297861653864642740240)))) (node (node (node (node (lf 1335435) (lf 8855256889685120040976) (lf 1335435) (lf 1335435)) (node (lf 11216124835161333678120) (lf 12818087948) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1990891) (lf 990889780730806308) (lf 1990891) (lf 1990891)) (lf 3424599)) (node (node (lf 11745222795) (lf 1135007169977434136) (lf 11745222795) (lf 11745222795)) (node (lf 1531963) (lf 122607492284464) (lf 1531963) (lf 1531963)) (node (lf 16175194287) (lf 909834881834975280) (lf 16175194287) (lf 16175194287)) (lf 107212048089104)) (node (node (lf 12550627475) (lf 9298140883638609985564) (lf 12550627475) (lf 12550627475)) (node (lf 1908873) (lf 8117315064743311228936) (lf 1908873) (lf 1908873)) (lf 16846119099) (lf 878304193193394216)) (node (node (lf 88859811120685952419553314) (lf 8855301946572114755638) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 2007237) (lf 990899676335603724) (lf 2007237) (lf 2007237)) (lf 3375385) (lf 1135020368882270286))) (node (node (node (lf 107762072748165) (lf 8855364976076177129488) (lf 107762072748165) (lf 107762072748165)) (node (lf 7852204083) (lf 860278798225293332) (lf 7852204083) (lf 7852204083)) (node (lf 1892455) (lf 990902974870536228) (lf 1892455) (lf 1892455)) (lf 3309923)) (node (node (lf 82209907429036952849072136) (lf 119853210615832) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 138551351525532) (lf 1044940129259290680) (lf 138551351525532) (lf 138551351525532)) (node (lf 16175145169) (lf 9002893911361545863218) (lf 16175145169) (lf 16175145169)) (lf 107214061027352)) (node (node (lf 14832378013) (lf 7084387486198430908456) (lf 14832378013) (lf 14832378013)) (node (lf 6241787973) (lf 9002839845076273135624) (lf 6241787973) (lf 6241787973)) (lf 1056887) (lf 1080959579020197934)) (node (node (lf 31338833174565) (lf 9298239979323086733370) (lf 31338833174565) (lf 31338833174565)) (node (lf 120410684874907) (lf 1044916484390027284) (lf 120410684874907) (lf 120410684874907)) (lf 3195173) (lf 138551552344160))) (node (node (node (lf 13745036271623) (lf 819740897712504856) (lf 13745036271623) (lf 13745036271623)) (node (lf 101717107859607) (lf 12818186276) (lf 101717107859607) (lf 101717107859607)) (node (lf 66527500754985) (lf 7674647266661679644710) (lf 66527500754985) (lf 66527500754985)) (lf 3187075)) (node (node (lf 1220629) (lf 756690507358601244) (lf 1220629) (lf 1220629)) (node (lf 17248559289) (lf 936859785985917002) (lf 17248559289) (lf 17248559289)) (node (lf 9224480056519836713138) (lf 9002902921859335503928) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 13087211544)) (node (node (lf 1269911) (lf 92367030583336) (lf 1269911) (lf 1269911)) (node (lf 8781650092016033906830) (lf 3221520396) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1958079) (lf 864793393975787578)) (node (node (lf 57728186064937) (lf 9298239982621621616704) (lf 57728186064937) (lf 57728186064937)) (node (lf 8389369885) (lf 8560090972305744085012) (lf 8389369885) (lf 8389369885)) (lf 3408183) (lf 79172890460176))) (node (node (node (lf 5033385995) (lf 92367030124568) (lf 5033385995) (lf 5033385995)) (node (lf 4362543145) (lf 134155384815652) (lf 4362543145) (lf 4362543145)) (node (lf 16846250187) (lf 1098976173398310954) (lf 16846250187) (lf 16846250187)) (lf 89619861536784)) (node (node (lf 18143619751945) (lf 7600923335263932383260) (lf 18143619751945) (lf 18143619751945)) (node (lf 15503843527) (lf 990866690986311688) (lf 15503843527) (lf 15503843527)) (node (lf 13872496543863466164280) (lf 7674755370644922777670) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 927848736091652124)) (node (node (lf 4362346513) (lf 864786792409727022) (lf 4362346513) (lf 4362346513)) (node (lf 131955422773392) (lf 101158828245004) (lf 131955422773392) (lf 131955422773392)) (lf 17248952513) (lf 105559559241763)) (node (node (lf 91277957943850287122137102) (lf 14965792804) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 106390194929471084095471648) (lf 990883183660941348) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3547567) (lf 7600815242275805528080)))) (node (node (node (node (lf 1089541) (lf 837748701971038224) (lf 1089541) (lf 1089541)) (node (lf 1466419) (lf 107764957872140) (lf 1466419) (lf 1466419)) (node (lf 1990819) (lf 891813885987192868) (lf 1990819) (lf 1990819)) (lf 3473755)) (node (node (lf 13892968591) (lf 1080966172666970136) (lf 13892968591) (lf 13892968591)) (node (lf 16845856947) (lf 122609103093808) (lf 16845856947) (lf 16845856947)) (node (lf 16040911023) (lf 1098986069003108400) (lf 16040911023) (lf 16040911023)) (lf 107212048171024)) (node (node (lf 8043618171440365453450) (lf 1080949680529866780) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 58829979639883) (lf 828737101985349640) (lf 58829979639883) (lf 58829979639883)) (lf 1711438235534573684) (lf 92369916461096)) (node (node (lf 127005338443943) (lf 1135007169977696310) (lf 127005338443943) (lf 127005338443943)) (node (lf 1098999269451923604) (lf 990906273405468684) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 3490073) (lf 131952334995542))) (node (node (node (lf 2617319431) (lf 1080943082923016208) (lf 2617319431) (lf 2617319431)) (node (lf 3825508373) (lf 1004403881905946644) (lf 3825508373) (lf 3825508373)) (node (lf 6912794663) (lf 1044949469739221028) (lf 6912794663) (lf 6912794663)) (lf 3309929)) (node (node (lf 114359947894926) (lf 138546787385368) (lf 114359947894926) (lf 114359947894926)) (node (lf 516143) (lf 1004413780731969604) (lf 516143) (lf 516143)) (node (lf 7852679251) (lf 9002920932959310135346) (lf 7852679251) (lf 7852679251)) (lf 107214866432024)) (node (node (lf 270359) (lf 7600923341861002149928) (lf 270359) (lf 270359)) (node (lf 1495245659191197708) (lf 8117477194329896861704) (lf 1495245659191197708) (lf 1495245659191197708)) (lf 974943) (lf 1135002774548742190)) (node (node (lf 26940786663433) (lf 927847084408291392) (lf 26940786663433) (lf 26940786663433)) (node (lf 9224371956933029609626) (lf 936830091722571796) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3162407) (lf 138549404860536))) (node (node (node (lf 9740061023700435124228) (lf 85767678558232) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7010591510958326464662) (lf 105015708942372) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 13282196222757368004648) (lf 7674674288259443916838) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3416479)) (node (node (lf 10537312403) (lf 7084333436405832597532) (lf 10537312403) (lf 10537312403)) (node (lf 581699) (lf 1044946177043005514) (lf 581699) (lf 581699)) (node (lf 8121131109) (lf 8560226100085774745656) (lf 8121131109) (lf 8121131109)) (lf 138551552344088)) (node (node (lf 1237135) (lf 1134999473396580392) (lf 1237135) (lf 1237135)) (node (lf 5436465169) (lf 111055640756236) (lf 5436465169) (lf 5436465169)) (lf 8658067577) (lf 102265520914490)) (node (node (lf 128105521160359) (lf 1135020364117311566) (lf 128105521160359) (lf 128105521160359)) (node (lf 16980353181) (lf 9002893894868871446548) (lf 16980353181) (lf 16980353181)) (lf 3359035) (lf 6715317483540607893520))) (node (node (node (lf 111061010333835) (lf 864786790262095896) (lf 111061010333835) (lf 111061010333835)) (node (lf 8120639529) (lf 860288695038050342) (lf 8120639529) (lf 8120639529)) (node (lf 2072817) (lf 936856480001851434) (lf 2072817) (lf 2072817)) (lf 756694357259911184)) (node (node (lf 10330428896601853558792) (lf 864776898415689756) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1630405) (lf 8117233999950018412552) (lf 1630405) (lf 1630405)) (node (lf 8389615707) (lf 9002947967751213940810) (lf 8389615707) (lf 8389615707)) (lf 981891931620196380)) (node (node (lf 12953329821) (lf 927837187193028654) (lf 12953329821) (lf 12953329821)) (node (lf 16309248211) (lf 120952453464076) (lf 16309248211) (lf 16309248211)) (lf 3219847) (lf 1080969474624847936)) (node (node (lf 1071961176664227982) (lf 105012487553032) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 843843) (lf 97859890708516) (lf 843843) (lf 843843)) (lf 3293509) (lf 8855193839290336739344))))))
set_option maxRecDepth 524288 in
private def p19278 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x145c1df4da782da36826d2cd9b1b4717cc31683f89b4315bc1684d9f8b2217ca6cec0930c09366e2b882d09b3315c41688d979a660fda6cac1070255364e64d833916fd36460958d3b07ed191e2fa86469b1f35641fc4d8d8b3e17ca6acc62d0c89355e0498d45892e181269fc4a10c0907de24781f69a6f0ccc6144d359b1634a62918d218c72189a2e4c1c7181516be2ff85ae8b6317242d840478c661892022c045008e059268cc43108cd164e05a84ad0b26191a686c49506a93416006806e8cdf0f546c5466d812e07e2335c49703f519a62ef829c8ccf034c26a822e8cbf18e429241fd831e07f232ec2c71ab1049e0b7812684030ba41004657804a34a21fac56907e90ae615c8d348ca3009c6ab4649842634fa321c2b91a89030e23680c287cf0f9c69b462f82a6346223bc2e908ed188e2148d2085a70ae416941f1831607c2310c1771a190fde1f283f685eb0b7c17a424f857a093a0cdc1890335065e0c48196833306240cc41f7857e07da125c2bd04950a6e15d829a8bef0ae468242cf85720b3a166c2b905990b2e15c82ca86f70b8c1bd42f385be0bca1d7c3e7075d0d1e1f583468b5b17dc2d645f58bee17d22f3c5f70bcd17762fb85dc8b2717dc2c9414b8c5e052a2d4c62f0b51184631786108bd318bc31045918c5e16422cfc62f0b3d16f62f485bc8b1717a42c540018c460002320c6430c81183e321860e8ba719442e946178ca2185a31cc65f0cb9187632f861c8c13197c30445e18cbe1782319c6690c65160e33485828c3719a430d46158cd21852305c6690c15177e33485de8bab19a42ea410f8c92043a2e7c6490b9d16ce32b85b28af7195c2bd46138cae184a2a0c66f0a8118de33585408c6b19b42a046338cce1502201c635080516ce31984028b6318e420145af8c6e100a0a5c5b1029516b62d9814a8b4316bc0a545838b5a052a087c5a1021d00062c180008b031604000457b8af600022d2c16f07ca0fdc313865f0b4a041c094865d0a02148431286690bbe08f414ec2bb05390e8e1f483a2874b0fa41d2434987d60d221bec2e306f9362e1f283f487e30f941f843f387ca0fca6bec3ed1af935de0bd8d769a2f0fb468b4d4382f2350a698c5711a6136260c08d469a7b135469e4d1d83223472697c2bb1a5d343e1ee8d0e83f70b1c0fd435787de0d5a1dcc3ed07710ca6174832886470ba4191432185d20c821a8c3ef06a10d3e1f7834e86ab0fbc1aa4261858a0982132c2c504c9099e162826685430b0c15041af831e06ba0d5c18f035506c60c781b084530644114422d832208b21c2c2eb070906a60c781a884bf0b1412f4263858a098a118c191046108ae0c8822a845f064411742fb85ce0bea192c2e906490c9e174832687830fb41e043bd87da0ef21ddc3ed07750efe1f683be9af70b9c6bd4d87861202f26c2c0fd1b0718a42cdc6510b3507f60d481af089207f204dc1f90136024c0374d8180620bb26bfc41109c9176632885d89afb046c68b4d7b80a6113c17d4d798136025c00e42ed85ba0bb2009c413002606b26bbc3e50ae20fd26bac16d1ae7041c0944d7182de18c409485ab8bee16aa1fcc3e507f135be2498491084135b6314864f8ca2193a6b5c44508cd1c8639086d700b61a9a2e4c5e90b9135a6005801300dd359e007806e9acb1134224855a9ac708344bd4d618c7e162631185889abf063c22281aa9abb157c26e85209ab705f405f41ff858e07fa6acc1fb0937127c24d84209aaf109c1764d5586760ce41978ce89aa7354c58f80ab16ed354e05680b115e1354616184c909960a822ffc6230bfd353e2198d4d8a5e13922cac5e90b29352e20784110a31352620384090a31351e04980be9a8b15941674d4387ca15b41b683f69a830b9c1f782fa8403080403d809f0649030e03c81f0817b030c0a880bc9a7f081c10888069a7b034c1c2424d857a09322c3c5870bf534c615c8d30809f0b9c027809f05f5172e33485ca824f0f941fb81271a77189c285c65f0b491426285850908412c866038c4d03722c820d6c18f035911de23b83250642005c287842085b30b0416c4d398302030a69bc109075d34d61f2817b1a620fdc699c5f30c5b18bc3164d3182f60b4a697c507021a0a7228ac2c30a2a12442ad4d2d812634ae0c080b89a5306e4693c1930cb3017c2db85878cb2161a692c6150cd2165a691c1d3032534860e681929a3f12d4258855a9a3b134c28b822e9a37167c31786529a3305440a781ff0aa6099268bc50d077918f607185c7819a032c0b245bf8b8e16fa302c2c703f90d4e1f783528c07188c302457d8afa180a2e3c6570c7515fe2bf863c83f30b1c0fc45c18b8219642e34d158cae16fa689c62b0b1f190c2c74d1181e203bc00e4d0f8a1a04541de4d0d810a082405b4d0b886212ea168c2b905a126664cc827b04d609dc49a49999a16266413689449a1709c413f8930911f342c686828104e2223a686cd0b133209bc4564d0b84f609ac13c889499b72e3c0548b328e731ce4666833319b51ce619a833d19911a8e12882908327061c0c946838d061e04347820d0e551a0e341873904121a8a684c27904f61b5a341c20b042a1a0a683c04d00a20592407c20b042a203a575cd0715d600840128b4695d7341c57d802b15d5341e0118029005e2bb2682c17b059d) (ReplayFast.packedGroup 6 0x63c0f3486986de0d52430c86110d2218a52fc0430331296e2f0829c94af295c11d823d15f5295e57e8245160d2906154822e947714341dc4a3788e60c92519cdd7032528b608a83c0944f10ec02082f2943f09440d74a178056009457945c3833208642e785c2941f282427a40c9819213141be4a0b841a0662504c5f50ca927fe02f8d6108b90c8e254845c83c310ec22e4073841a085443f4001946e01cc0008a0903c227fc191839b14e90c8e119832307362ab24ffca0913fe08fc1198323147527fe51982350646296a0f0ca0903c2090453141e1858a0b1c22281b10072357c0d981e1085627fc2c3824114ae02a450b49ff848227fa2c3c02705da161c02f4a09858a0b1c6af81df15620b141638d5f03be2a640f08a0914be00cc0d98445036200e421781930b76162402f80b106262ad2000c0730002282c214842714c5282e563842f14e500060398001146d281e2ec85a0940b103c241454b81d6390c1c7cd1b01f90a360208060830f120c0adc41709c9000653f832302b62aec5318aa50a960b7c0c3823904662b2c1468a4115622814505838f004a01045618a1f00022a4a0adc15b0646296c5038e1114bd281e16182c1046e08d453a8a330a5e0adc09c8a6f067a285a0adc033140e08cc146815a940b0774736428d836639b40d982c5058228141468ab6940b07340e98a04940f0c8c55582310366074c7368a068aa30b04147454b94c608ec552432385860b141638229845608a4208800f036108c6019815b9b86064a060cdd708b901ce51b80c100e60c245134073946e030453f855702c20c241c8815b06aa2b8c191833515ad000603980c9032600042dd40c186b208c4060832302b715440ad838907220ef2060c35904620e44516832d061e0c445078adf06b2155c0b0854b02a612ec0608a9d016212a441bc84706b620da53fc2c5058e29ee2278053036128b656d832f14590c8e16282c706420c8c207800d036108c62ab8161058a0b1c1aa82f705f206c2069c0d309aa08c2528c473090528de5288a3714f608cc53f8e11858a0b041484a8f8876010417a4a3785860b141158e11099628dc1228a8e9cdb0b1416381a9809206a2710c48d1c4134361b98d0c9cd70aec28086329cd317542f544d3831e07ea267c4d3099d399e280852299c32f646708245184104ae040816b0255126e27084e3093537660468dd89ccb139c07583a49cc70f1c27f856302de38346e94e6182f2021c70b83f88c2b139c075856902ea03f42cb859b0b3e18543148653074a0fe427c82f106b2397e22983189cbb047428b83bc9c1f158c7074e5b811e024400e4d9f9b3e0b4a72cc1070a020a7272bc4ef04cd39561e2831d06b633ea729c3d502550e8e07584e7074539462ec85e29c9f178431b4e4d839e302a690cd210a49392e7258e4d1846072c6484e4d83b2074c6004e4b963e2cd40e68b089c930fe412785dd0c61391e18981ec9c8309d4720424f84ea03a4274824e90d30f1c4344e4589fe34a2721c4e709e939060748e369c7f03ac71b4e3d87a20f4c1e289169c770f441e988689c7334b418a8d889c6f15a46e4c1751b9138d60b9856504f20b3a719ce3310920d6c41c4e3386d20d7c4ee4de7813a12546f34e31905e0d8c4df49e390a20d8c4f149e19c6227bc426836313c138c6718836d06ca2772718c84906c220e2701c4a1013e0d526cdc0ed1c05176e0bd8d9a8b4f169c42483671099169e1b4836b13dd13ae0b585610102164a07ccd130169029e07684eb0296176c12640a5820e0aec0b580a7024a029405485a10b3603e2053c5a70b46166c2c180a701f138be21984e49c5b00fc0cd4e0589423812715c1f91c53057c1334e2786020d5a712c129028603e2711c4ff0a45388610684ac9c3f08344744e1d8b3e176a70dc2211bfb1404083829d1bfa04a2593c23b164d38662b185a49c2f0d1c70ac60f0c55384e1108d2e9c1703b47054e11819e08a2707cd8b1c1b34842904e0b87d20aec2758221049a17742a04e09810e02144c04d298ac634a2703c2eb05d20eea702c09f03fd380e275824c9c03003c0714df585160b642a285471be937fe2d5812a9bfb16a42f24665820e1404332812a9bf7166c2d045a587aa16926fcc2bb0bbe160c14e80e51bef087c13144038afe100a6f9c19d03f607e42a98df29beb06740ff8df382be099269fc09f1a7d37c62bf85fa9bdf00d4022806e9bdb34846c54deb82b203026ccc17b1b3137a630b86289bcf0be41aa4de58c3a189a6f1c5a90be5370e6e182ec8227185431283f882230444089801c9bc318743064ddf87f2360c0814ddd96fe2de41988b7a9bb70c746ecc48f068d133e267855a9baf15fc2db4dd59baa0cf419a8c969bab326c1998ca48b27021424685929ba70f542b183f69b9f15946e74dd18aee12ea6e7c2d11b9b148c6e5c6390bd937261fc8d830201371e0838dc58256142c31383f29b8716f43004dc18a0e0c741d74dbf859e36340804dbd811a0d226ddc517078136e623284ba9b6f11f42104db5841202141688d9f0169369e246820b1b4e36ce32384ac8bd315841eb810909fe0c7429185e9075d36c62d3859b01f9199629185ab8b5619926d7c06d017936b602481ac9a5334a41fb4dab822a0efa331c48b068d17a62f486629b1f363c2564da9823a)) (q (ReplayFast.packedGroup 6 0x185253ec4e909f129e66b683f89493024c0fc44ab8c5619042554a47829a056405c4a21804e00fc5268a2100bd282e0be80b887d300fc2fc86010bf634542c5857f1415029e1f480a6947305d46ef4593841a164a515c3c71c89288e1b18e60943f05bc72944eb86d613aa50ec56f1b4d286e0bb8db484030b1c10043e382de0f8a07cc17901f128662138d80942f02346ed4a0d821a37021fac3e507e9280e2bb82d890d3125443449fb8066285a328c16f1ba50b7616e86508187062c06145f78ae217da4fcc0951a1927de1b78de68d970fb468746c9829a056405f4603887610f463545ad9c9607240eb8b0e85eb10ec17a45a18882110c2ad459589d209322acc115077914c62a9854f09ae35ba262c157029e04ea261c1d503b6393224cc17d012205920ccc43d0331117e22f8239048a330222fcbe904762f5222bc457047608e45f0445797a6091465d4439887233141228bd6887308ec11c8bea8803133c11743fb87de02540b243e38792362a1d9c6c90d9610821d6c221048d0e865f28c3d048a340a16fc499084103e6106808506da03e46a142b98ae20ae2116c08706ca122c1a4418d80fa0ecc193416382b218120aec16f025105562b48e42822715a40ba81130745048e122823d14b90376691839701ba10cc532852f04722a9c07ac4cb09c90376691815501ea115c213803b0062031c17686010bf616542bf823f08be048c14080dc82ab03d40e88457084e286405d8029018e0bb43008595024609f406e412387da0484298812281eb0ffc07a81b302ba08b41c9839b142a00c421382ed0bf2115c21c81b307fe00f416f803b02c605541f683ef1432297452c8a7103b206342628335140216cc5348049062a11a405f8329000a01ba091ca19024629c2116c4cb04a208b400783fa82bb298407a81cd153503d62008a1914c200f401d8427017600a417685fb0afe117c22e85670c02162c2fc86130afa115c06384d907fe0f8c4fb815d14020104513828d05ea161c24580f501ee0e8472180870c9619542d68633075a130c1be415d81ae05540ae83ef03ba0c541c98a6b14e204ec09188cd06c2234a22bc427071628ac05d802905da18042de8a6d13562a8221cc1cd04722a5a200c42704610ffe1ff80bb14350ffe1ff8a8d07262a441228a5287ff1004541833107fd10061848391151a2a2419683ff954a2a1a1fec04903ba0fee128855902c607f21d5c35d12910ea653b8239155d01d630185ba807b00f4031c3ef147100f601e8adf08a6091450e403d9a46018c11c803c80c7132c6a7404b804a292201dc437087a10ec01d8a030096018c50a8a4700ea00f411d83a880eb10dc21e843b0076280c0258063142a01d45408ab307530e6c56f407580962a2a031c43d087600ec5018437150a291c11c823f007a287c540403b887610f401d80bb144500ee21d843d00762aa456f403d87de29f201dc43b087a27ec55e802713f210e41fd83fd07fe10041f183ef07360ea41c9838b05da2b4c50685f9018e184c1bd837d075600f407b80f5074a18642d6803b0af601d453c403d887a10ec1c58a0d07262b4c1fe839b0752031c4fd8abd004e0fec17685f90c260df41d5837b0c02162c2ca89f908720f8c06e83c9007a115c45e403d80c601840b5803d007616841d24ab38482291a4fdc9fb087610f4554839715bd2aa61228a4693f70e6450a49f987de27ec6bd89f895172a1450fc1dd0092287a53ecaa91af629f2506c3ef151635ec5684a0387de28346bd8a0295030fbc5598d7b1501288e1f78a22944334542c24a1d942a02ec50e83991441291e1f78a469a470e6c50a4bc78b16181a583ca1d1441285605d8a14864710a40e6832295fb09e457dc0fd152b363416740bb954a02ea53cca951af629e2572c5f905d92b860fa85c295af00540714657807e195a2e9c2470ba6178a55dc0cf01c526ae015862286870d0c179496d935608344b648339be20bb205dc0bb072a20ca526c43d007e071c0cc4a498852348a523c43d087628e65298d7b14cd20ce05d8a4707220ccc52140bb95ae293452380bb157629321d4c3ef087a10ec51c8d7b148902ee1c48a4b07520c24524816302aa0fb41f782ff062229144fe80bb10652b5e56b8ae1066a0c2419d8ad895c32b5c19e8ae095c718441a34ae1866a2afa55ec3ef087a10ec5418d7b15792b7e1f78a911af62b5256bcadd07322b5a56dc0a3094a0dda569c3ef087a10ec5468d7b15a52b5e1998ac4959335642564abb867a290a55bc0cf045d0bce021843f05e528c655b8ac9154a2b841998a30956f2aec518832f156d2b2e6b684f88b43185c2d0404b80963502419c0ab068620ca459c4cb045d14c629883e081170d9c45940898112022c2bd4ac78c9e13e2561c6390a3d22de1f68a9290c3218456188b707aa22e2561c3c9079e22fa520c0cf14812aee1848ae4956f2a945704ab59ab212ba558c5071c9e384a556c56f05992aae6e58520943b28745184a9385d634f250eca931432073450e4a939556109c5568a9294171174505805e955b18042de81931431288e5118d7b14352aae0198a1895272a945498a2f072a0bb40188a14954b0fb41f78a9d88e60c82549c331144b0cf451245258ac6149253fcdd51bb929d65a48bc706662f12539c3d109ea29be6b68d8a94c7) (q (ReplayFast.packedGroup 6 0x3b1e2af89d28b87010c2e14de787aa379a125c0d90a02092a762c43309053b0e13181dd04cd3b062b582ce8883110425980bc888302f423783710946110422481e89d7f0f4c06c8e5285f7111c17d4ebd93da384c4d9438187020f0275ac3d31d693aee04a83509d6715a42b589ce954f15ac5534bd397a609ec7594d27808200946934eb9850239ba75bc17b02de05d442d4ea59d4a23ea6e2c3d31b893ad62b68e52951b053c5464eb384f23acc4604ea7880a3a9a759c8ad04162222758cd090f0a0a043614eaf8f0a13743c44ead82d23aae06c8dfc9d5322a40b488fa9bc703ac57d412f9cfe378c09745818b020d9c1ae89ba9d4b3a9448c4ea7880e128a752c20b11c904960b68e7f1bc60492751c47506491fde1b4835b0fed37ae0a68dea9d4303440714e9f9bea0e7a4cec0e913393a761c484d69d371df41ad876e9d330e4c1c385309d2f05d474ac2811ba93a4e06c8e789d2306443b9824f0ead3a3e2af83d11b153a3614383d315153a2e1ad83f29d13158c7294e75829e39d21c7c0d902d2157c26e838e9cf313fc1e781091cf1375626e85691ba92b463f087df0a0213a45684d1381d213a40ba84dd15be02c46894ad195a218d2743c5691c9d258e2a589629ac3157c6b04e8581d630ca712c3db1c493a0e128845e95a303a42748ad095970a6c2738aca9d030f0c1cf4e2b831e06447154e7f82da0b3a73ec18f03c90eb60bc836307f1092e07483ad0442092c2e84e7b862e02f2681c0d902d20b3c2f785f30b3616a46814e79825216ae2d58d5c871f03a4274838e9cef098c13080f1035939a62b180d91cd134ee0758d3a977b2ee40da8bbc9ceb057c05f4e738a9e154c738c2251cdb39b41334a0f850e38d426e8a0e9cdf157c0b78e4e9b07360c6c54e6d82ae0a8270ec0d9044203f470e85949ab305d4074856715be03642548d5901f9388e0848df11c4539a61ea8e529cc3063c0c882609ca705a46c586290c4e166c2858d039a0603f2727c3d509ba3752726c44108cd19660128659009539261458a829c8b09d456f42df893a0b7a712c37f0ab12bee0b980d915f504f6013813c9c2309ac5484df583220bac26a84208c5f0a2c6fa819d0c5d382e18981e88b3f167c062453784f62a2a27dc18f149113de27d853709ed16b627384f883ab16b40ea8e4a9bf7158c6fd4d9787a2365c3214dfb87a20fc26dac56909ba0fc431486270c9e18e46da4de1941a378450b48f192462b7c4784df18b5604a26f6c0eb1499379e6f68e669bbf193c31c8d608a4b13742924d6189ba3582126c5d90499376e26e8dda9bbb07340da8b1896872c340e68b429ba7157c71a84dd0cbd31c66e98c709bb7157c1e881751bab383c29c8a7298e330fc0da8c708a4b157c1e881750a49374e0e681c117e9370e0ec81bf03962fe26e0c35b104936ae2b8817307a2365c71a4403880607821eec3dd1b5536fe2b484dd07a236d627a85390a39369e3f4835b0fc90e3e1c784f49b4714046fc412787a6049a6c8c36906be25fa14dc56907f1092e2ea85df049607d414d4c6b81b205c463580fb815203ea093c0d9050215a40938a9a9b1b05c406c808118d503ee06c865107aa18a4313859b0a1603ec0a1815c9b0b0efc6c0c387078114966f685249a4315a426e8d209ae30f4c0408b9e9a430f5469086509adb05d41fc86270a16036454d8a39028602a40924ab1857a2ac260ccd7107ed30560ba81710ff92f1e2b4895a8b3f07640e5859e937b10e42cfc9bd1832311222fc45f18822ed411e8c14827b01045478bc700bd031609e80c48b3313742af85990b3e18e43298d618a3e14e427a4c19847a091460c4d598b3e194c53e4d259a4a0402550c287154113ce2798e36824f050c0934d4381d2165209fc571027d35062b481751c912ede2b683f8937b10e45db445788ae26f269ec3d31b2118ee31d81e0950b010454281e08b8f171c0794d3b9bf603f254ac17301b22a5407f465f8cbe17b268dcd1b0201348e012804b00821962689c5690202346c27a463b8c76345452b4d0f82d22a2606c8c6a94bf344c0594a57887e297a09fca8907ed04f652b8b0104722caa096c12d027a04ba081c02f032503fe081813f01fd34360b583d50ca231ac31486270152166c2858e249a07050c0944c6b87aa194469d812e809f35ec02781f8837b075c0de8bf8986715ac5264c1398260a0413887c89827206413787d697cb1ffc3fb8bd786c21ff25e9c8ab050227525d9c94b06b62552588cb11166a070458a4b1183b206fc6304b0b83aa06f45814a4d82e636fa4decc33176608f460945bf87aa2a2a2c0c9cf06b626f2127c11d0541014e02981ac821f2c0c0e08b0e81b710f452685bf08b9031652b8b1080ef15ac0b9824e80af13742af808707d605c427a86530c96167c308814b1cd618cc07e8101068e031403b84ff01b2036c02b810f0b012b7e0ba84e901d215a41fc862915a3166c2ec864f15a12b4e2808e0a95a3165407e823d09e916162c2805e958f157c26e84f4957b2d840548b0a956715a40ba83f8955f08dc60a4aa98082161a127c24f1cd20b3a553c2cf158e17ba550c173150d17f62e785fc953736141fc4a97854e08ba548c17b150d2a360af80b8951735dc544cd330bed2a1e2b88da30bed2a166b0805e9507060416c4a8181b2) (ReplayFast.packedGroup 6 0x19420a4c149049b1f8c4188e6f105d05262b882cf0be618b44508aa1107605246d3412793a608244c6407780ee0ad4093424b81d6346c7214127888201dc1578073024e1704407824b13222f4c6ed424b8ad205c4157821506da204c14d86290c9e0a0426e8e4312e9049e03b82b5088201dc15789610b82203c157851d00e501de220854f0a8e154c03b812705160b6415182b102ce05340a78263043e199c125824d110e3b3c2b485ab1db202b4432889f0b4a230a126c24d0a7a14fc106892111e6246426e85011c1e0f0c1e383bd122514fe47288eb050237541e183c7077a238a29ece1f123d093629e853f01b209344d789f11bfa39e41e183bd130d09361408569049914fe106828101b214fc4c6896f09ba174c72c453f8502159c1b68d6c8a7b295c06c853d136a14fc4fa453d841a15b41b689710b4a264a125c24b110e1f0c3e587d91d9e137428083d51c1d092e29e81450496213c75c88468a7b1fb43f787e9050237541e183c7077a1f9a125c1450ace0a0406c824b07860ef429e884b1cf2210a29ece6907922112125ce53109637f440f4145904621447648eaa824f051422080730496049c2e088df0502203c759824d86d235b2125c127088201cc2e08145050215ac10488e7152a02a443e4127888201cc0a2821511be03642e085670502203c1b68a390152049a0a4c55f0cdd051622081450fd611042e0807315a625844168de310110516220807312c2051406c8eb5101d051676987e280ef1104242807705460ac4125824d028a230415e84e904e214f4432889f11860884280855f029114f6138820d0cd105160a2853d11de26a475c89a08a7b05c42b3820d11b625ac06c828109ba258a0a2c485057a09d427485e30a7a2484479855f044214046a185d70bb2178431a8145053914f613a853d136e344c4d7453d81b203a413a853c8bc709d42428567041a23741068275071e03a413a897301b214f61108107014a350c29e8a5b0bad0936443824d12d2269a126c171049a083448f89b513ea0364110853f9d9637f2126c0e904de25c447489930442036472c80a50bc614fc126424b890a304c402824b0faa1f243e187cb0fb2159c15e84e9044214040a4ce590bc617842ec863702921652125c8051826092c40b87df1b2e2052125c805182620643f5880d1042092c4274819890a201460989c50ace0af41f281751ab22b42402c88710321fb4411885102d203641108ec91bf901de22085c100e6201440e887b055605c4074827500ee237c06c80fd0b2e17546a1822112d921ee40e844100e61704402817111c201dc409481d888201cc40285c1139a0aac43d80e904ea01dc3f18e1d103927364028ad3102213a413a8a0f071e1f8a470c55f09d209d4507838f11bd01de2748275154e114c0748275186601dc02a81951dcd20164708804915f222c10488ae930727044be835f139923f6104898d11fa260a76dc82b101620d44258e350be6184450b8edb10853b9e14881ea9d8f15ac763497f810e02144bf4ee5931e2122097c0d9025d3b8e06c854b138519962af8664941307b412b81e893b70d7c4ed48fd89ba157c0bb827b0c862824721487d850215ac47e487b82e605a43f1466990aa222c43e866910f53b863258ac69323204c10489909dbf11bc241483b86b620ea76ec17905353a3e14088ae9c9f09ec54349cd9382285c4e64e3782f60fe2414c807104a285c4144a8782f22a1a408c8111061368e2b483e5053628e471b862501b2051c0a187e11b461fba6cbc1750ad2393c6ac881a82570f4c09549858902108228ec1750ad2261441884dd1d1e0f4453986270a7218e428e49859bb62042093c175024d23f610a8209130a239a470c8fd042a23824e5c82f10a238cc0bd85711b2d228641788511d9205ec2b886430be618b471983f690cf0abc43385630b4a0a8c450497b82ea158c6d583d112f626fc1fb86250c16285c4e58edb822a297e1ed83be91ff23fc10488e8943f297c1fb49d9932608244ec45ab8ad23b64432889f1186041c1ea85010b56287a76cc20d06da215443e85a5111525a610689689daf152c41e4ed5850201ca565c5691595371e1e98dc69da7082c3ee49d7862e07924b0c961105e0a043e6496184f209ec3eb48fd92c2265a46fc8fd041a237a409c9d7041a25f2402c813100a205a4b0c20d12c132ce11c8cb29da305dc7604afb8d3a1a7c6b746c38d86082435b4ad195a21fba569c56b0ace20b24b3c6a104161a32470c20912cd201610588048cd313a456381070a020884334864a91bb236c46e88eb15a6238252bc98b041a27ba4e2c84b0fa620541c787e890232044105884e84971374125498581b22bec0a18124907f25d4404c83f1011203e4078a5692eb25d410682091389203e40782151da125d64ba82151309295e52b8846907f209c105883e9ac722a41048884931f262c10489d0911322b41048888901f273c10489888b83170440789d50412263a407c80f1ac517062e0884c9183224c106887a910f2304444820d0fad01ce44380730f9a082c3e34ed1841a25da443c8ab0faa08244434ecf910a22ec10687d294af202c105882a8b83203c41741f183e2170452b4ecd85b2053c1324ecb93de27d41ea891e9d93212442883d50fd9261e42189e9041a261a220c06d0881)))) (q (q (ReplayFast.packedGroup 6 0x264410a8812814b05e41a44077814a0abc03b8495092612442a7847f08fa136c07d88af1112052c361855f024e1b0443f88a9084205e41b483d107ee18943058a171c4a229a093c2af0296021c444855f0d86153c242820902ee1ad44428d9108420f441fb86250c160d1c18e8e25110503ee26d807708fe029415784950882121409780fb1dca049c4bb87770ef626ec15f835f0a3903ee09784db02e201dc23f80a5055e12541b480fb053618943058403050205c414d86270c7218a43278dbe825f136c03b847f014a0abc220812f1dca049c763846b09ed04be26d8077092a08246c8847f025e03ea26dc07708fa11fc05282af092a124c24884410a9e136c3ec87cd0fa619e43e387d70f9e19dc1e8855f02f60d6c21083f70c4a182c50b8e250fa1136e03b80a5055e1254220854f09b620ac4038825105e05d46e0829b0c4a182c4148dd9063628b41bc8113104d136e03b847d08fe029415784950882153c4b084db09be212c57d8dd30796389442144df89be110403b8495014a0abc23f896109b615ac0b9883b0c86137450785ed0a722b0a26fc44100ee125405282af08fe137a29fc35b0d2514f650b8e151d15147602b89c289ef13741048e3512de17b42808ac2880715a42a784851306270408a8a230636297a097c287150d03ee0b880a5055e01dc24a84410a9e1214772836901f604bc70484030ac60f4418d8e1707ed137e4b0854f090a2a44425880b106a3b6c71a808d06362b8c2f944db93963b92235c2a90149100e772836912f603ea052c0a508fe01da1a4c0811a79091e0408b4a843b0f5c32f414b9102082445241498442052c2f28e58828b2e340548b30825f20e44c08209137d03ee4ec8850814b01dc24a844101f604bc05288bd0fa6218c458888512fe05ac1f582bf054622fc431854f0a8e12142a9889d020e14040a2889105160b646fc814d029e196c1318d5d0cce0f0c1de8860828b14042af84e9044218dc2f08e58814b04bc07d8077092a05140a480a5048e0a0410e835f1209091e03b80fb025e051424a8149014a1214123890511ca1c1438082bf121a015e14084e701d6015a123c07701f604bc0a28149014a0a0410ec07701f604bc0a28149014a157c0b885470aa6036426e854b043a0a2c16c82a3029e098c10f82470ba2177c72c89ac843b01dc07d812f028a0524052855f02e2036426e854b071e266a052c1711236029406c854f0a8e154c134826f05b2268c151814d029e26c4131821f0cce37f41e183cf077a27aa052c49513ba0fac06c82a31362029407589e4829312544f9828113be0fac48e80d9054626cc05280eb13cd051609784411092212c3f4855f0502036426e81691dad04be07d8077025e05140a4821d06d2158c2a384950a9e12142a9834910ba13741d68a230806189c18d826904e218e416c8857054605340a7885904c61404333852107822182201c4dd0ac60eb4314864f02aa217a1a4c5630a8e153c24285530ca2189430584dd0b4a398c1a48087068e0c6c737826904e20b64151814d029e226c44682630cce0f021a4c2a3113108761b48866829305142a38077092a12942a784850aa6231444588b506d215a415f8085075a288c0a48625063609a413885df05b2087444b41498ad21b6436e85470366153c2428553075a288c312831b0bbe052444b828b05b20876151814d029e228c131821f0cce34bc1e088b8829315a41d686250c160d24314864f14460f942748a7d0c6613d421d846b09b6137c201414580ee125422087c30fae1f643e7856906b6169415187ca825f03ec097814502920da42b481750a8e01dc24a854f090a0a6c314864f1d720a0426e8d131c860874511831b09ee0a2c16c814d1baa0f0c1e383bf121513de0ba829b0ad218a4327828109ba390c476421d89ba390c4814149828a15a409781750a8e03ec03b84950a9e12142a983690536052431289090bbe288c140831b11e20a2c16c82a3029a053c47a8263043e199c69783c1122d05260a28569025e0a046b64145825e03ec03b84951c1205141b48c6b11d20afc24a8c6b120e158c2a7848514460c6c18e8915029203ac487414982ea158c1fc862507ca14f42c14145892a110449189e3054626e40ba80811b8d04be07d82c900ee12542528441036608742e6857d025e051475c87dd0fca023426e8da7050215a40ba84850aa60a6c56f86290c4a1f7c327860b0516390c27b8349151e0a8c6d14145892a1fbc06c883b050215a40ba8a9b01d62102097c1750a8e03ec22085530fda214476480d91d1209a460982d90546053c6fb814481f701dc24a8441029203ec6b1844100ee12540a480fb131e3b1c09388fd09ba05c41408ee311f503ee2208077092a052407d812f115e1474452885b06c634820cdc0430335147613d82091da2215444085f306c618b4328412f888201dc24a814901f615a4097851d0a7e23dc1d6828109ba18a43278e4311f114fe03b84950882052407d8281088201dc24a814901f63adc0978e870a3914f60828d848a3b15a475b8e8f138224041b180d9153603ac4e3412f86d2393a07dceb7111223fc4ec812f1c6203ec544412f87aa158c06c8279025e02b4686414992c2052441588490fa63b1c3f48de3107905264b08eb702921f343e187d90f9e190c2f9862d06b6) (ReplayFast.packedGroup 6 0x1a3c0bc835f010e1e141fb88bb0c490ab615686f28f0b15a43c248bb86ae1dbc18e860b0c360d1c506853b0eb20f9c15486f291730d5c3b786cb11720d5c3b784a503e60b9417484b714fe22ec3ba83c5063a2e746808217186d22ee70381591a8922e6347835f05d239543ba81151ae21bca45ac1150ee91b2e3c0868f06ae1dbc24583650efa0ddc2b688b5104a0d5c3b782eb0d960aac3ba8759078a043245ac56d0d1e05e42458365010e0b9417386f307a6020450f80551cbe12aa1abc4a106ad22c63ac84ff100e1dd21abc2e705d2027c1ab48af892a0d3a08ac1151c0d137e1b384de915730bc668823f17bd229e2b480a4914b24a41048940910305bc1e48c188ef70f540b78d28837b1dec0de88809147070444b8333101b228c0da880c91472dc40e68b548fcf0ed41cf44c78fce131a450c7fd041a24a2449c46f08e2156a2dfc5bf0fb51c4e38c867f04121c4a435c86b041a1f12426c405140908c621782308f872a2c3fe4439839a10e20adc40702b50b1e4a5836312a909ae449826f04d622aa107c7c3041e084c108882e841f213410789d4812f0b1c04b807d02c9227e496820d1001226e66580ad1711224e4498279132d22661c083e0838322645f881c1185922660e681b518d1225e44b81cd036a31ba44bcc3903822fca446c35f137520b620b865c901b07045b246498c922034102820310592036406820f12f1222e1af8948911302540478324910f337c19c8b9091072d6c19c8c2091031dec5f781c118451dee0e6877a90ff125c03b487d8a8a154c25d487b80a634fc6bd486781d6349473242fb892a0bea432c16f07920fda431c36b1c41187e64482391799131e2638c2e8c1f08847098e511b3518160d78d5f009a181213ac0e9140e09d22c9c16b0102164a283c1d31a450ebe21884b70905037606e81f682831024241410d863a141c0868a0d075e187c0a0860f068d022e04588bb06ba22c2045c35b0115217e1e2831d075f0fdc6f283ae90bb08f4606485b8aee2a0a42cc03f084e161a0dbc1b703722c7a0e7c1cf1891215e106848d0ada1f3c1b68ab490ab0a541324847908e34dc61a4847865e0ce4613483d8aa61124132407580ea0bca41dc473064d171e2e3816485370a6c5c48b8d06562e2a14dc29b19960cbc664429b86720a6a263c7e7098d20e62178429199d174621385d0905310c4241840f080e119a20ac415081a119a413c41b081a120a412c4190816120a060c17302ee1f4a05dc0bb14e1012e060804a817728bc4128ac501760e5c1228ae8904b28bc1998aa515b9190e2b2827b0c8617bc6ef85ec8bab21d406c88d4824f09c411084e90a023b842ea85df024d20861ea816f1c1d1f463e78d330fa120760a782d890332bbc57c823b15d9205e6b784ba8233046c08c45219bfe1482409c5211b963b02405c7fd06d6255208cc119003920266e682ce900f04746dd45138a1e144c2104805812a0d523f8c07d064d0e962be8a8e83172edc6f483a48187062c061413f82f604fa0c3c433030d1fae23c8db68fd3341c0d847e78fce091411d8bd08fcf2ec411e8c108fc7133c11544d18fc60c92266c4d1099a156a3f2ca370fc7025c3024217935607342dc85cf042d131e5ef8239196d07de26484c70ab5023604681f68fbb11ec4c247d582ee367c05b47d1842a14723e7c56d02f20db41fc47c7968e08f45ac466984f22a5232fc7c712561ffc1048942838b197c33481d1038a2fb2166c48b0599112e225855a8f8f1f1c10a820b0fe11f1e493820d0fe907fe269801d1af201240ff47c3928a200410a895a8ef706d40e48c608eef063c0ff45d782ee175a382c17705a1197e648865f18011c062b28aab1c69037606e8a30859b15bc6d982cc8dbb10d424145a593d227c41e789188b2b16942ca44eb841a13aa36cc5671d6509d613a8d428d87123c6de444f8a1e38921eec50d07b9014e22780528cdf157c539466998a206dc605465f8376312232dc33d066e2e32328c337065a325a23ac4750641178e63885e288930124224464786622e6a1dbc07d076e047a31bcb6106562d7a31acd470891179e5c081bb16d1179619d833d19310eae5d983670755178e6038ca9037631322f0c37501790a1614288bc8b63024c05c45ab81d203ac4cd45a58b4a080c1088988818711b42d880c289bf15b426f410f821e16aa2eec873152221c22cac595128112ae2b684ab07ed176658f8c91038e31222ebcda1095b191c25645d39afa28da2e6c1f50b99043e6e18ddd021d17462158c44839f073c58941db83b617445878b03038a2c222e8c5d103a206dc58c45d18ba22cd20edc5d303b6070c0e78bf88ba7174c5f781c71845174e0e981b918c1112622481ac8ba306ec58a45cd838e28822d5c5c9164a16ac58245c98b9a17245f645cd83a606e462845c3964a074458245ab83a606ec58945a5939e081c4bb459592aa082c494446b88d63adc754454182f605cc367415d82120f240ae451d8ade0b4a256c56f095913de2b68d8e89bf2b241f944db82f612462b88da488d73adc0b9816d10c511060838df10a450e0608c8380880710fc2e143499d4e3b7a10ec21d1cfd0a7621980f485370ccc66c414b8ad229e40aa4143820e02961b480a4825f0aec2748271044215042ee85e7024f16540a1829c81f7)) (q (ReplayFast.packedGroup 6 0x193c08281550aea187413886b30d7639240528678825b045400983c30da214dc1588104822b03ac14084e700260454082856b1bc605cc2b5828105ca0bac1678afd0bde17cc06b864f0c5a13d426c839f07860f7c6bb8706822b0ac4009c0130f6e107420584e500261f0408a814907861b7c14085e90ad205d46c586290b3603f406c812c8293006c172800b05d60e7c090c2af01c5045600987c10dbe0a042f4841d0816139417282eb020a15ac0b982cf15fa17cc06b862d073e0f0c6bb87b6802717dc0ae80130dae1b443178ac70ca618b4325855f057e0b9c17483e51cde1abc08a86cd09fe0f1c31983f1090a123c1ac85348027057420e840b09ca004c090810502920d140ba82af071d0aee15d82dc871f157c00d82e500160bac07185a3073e2b1c1e18a6e868b004c38383450243004c0ae841d081613942c186550e19004e0ae841d0816139400981050aca1982009c41d08161394005801b0242038c0ae8e690bee07cc1c780130f66002c00d812101c603640b4855f09ba2f342a58bbd0e390e3e17282eb073e0f0c73480d902d20e94145853f071e1d3a29fc7551c360a8c3b343a597b613743d9415d85d20bac758853f0dae0abc3d9870d0ac605d41ea80d91b16189c285815d1ae60e9229fc4dd05021b4415786af1042140427f853e8bef17dc684805b0d6e0a0439e45f7883a102c27285f70dae1cf402d85650d01195608a87ab0f660f1c54545f7883a102c272855f09ba19bc34184e71c86283c32a85f50bee1b42341c41d0816106420983b30b0713742af82e505d6283c33081730a72168c409811507860e7c06b83cb0b0519be26e805b0d6e1cd4397817509ce19ba340ce350be618b4330870d022a1ecc3d583c71aed198600d82e500160bac0908d0301c63a02317c41d0816106420984e70765187613e827f0dad04561ed81148a7f0ba4175853e8c1b0d3c1b787ba8bd303ac3d145a389ce1bea2c9c2871d81160e2a587988a6b0d3c36344ab86c2122c2554521900e0f821fbc36b0b250fd604080f8874b1d9c40387aa868b0abc08242bb874a17e2156c42f032507162158586837b0f0c1e883c50f82058c3d5419b887e066a05bc077016d04360de81c4820b0aec082809385ce0ba40494105821a1e240828e9b0ede1df4086878900b61cac1e2831d142e3784306860b0eb2187431282ad07ce14d443242bb8efa1a3c1a2817900b61cac15d8781091a1a0c27b42bb821a11fc3c4410d87ea043415d851b1d5d04363be810d0de60f0c1e388b487eb1df417382e906b20d143478ebb1d350d161ac836d06c61e041ec876e85771df42b182bb1c1a0d12153c49505d20b9c15343d985ce0ba445743459bf61df215dc2e905d61404458410d8a36209417382e9021a1254153c36f069d04363be816f0ac60f5c02d872b05d20bac3b78e9b07ee1894313860b0c72285c3ba88071cce1d62049c3711d75016e1ab805b0126043471c876f0de61e24153878105761d64280835d0ef61df215dc10d00b6024c71c8789054e1e041ab876f0de60ba417588070bd21dd2153cd5700b50436158877d06ae1dbc1ad80930de60f4c155875908fe1e04245856d021a04163ba80ed87b2058a049c05b0126282c18a8d5a80b71b2c076805b054e0d5c15786f70e0e0d8c3578e450e19016e07686cb020a016c15786ae825309640d7405b8252016c080c2b30e19016e09482a702e20f0c15d862f05661bec373828101d6016c080859b0c520fd438342bb85661baa094c2a302520abc377412982520526157870c825304a4096c2af0e2104a614083c30a02157c26e8d5d0cc2193c1578e430df503b63658105054e0f0c1ab816b068a0a8c076812d02921d1c3a083eb010e036415d81070252168c2c180eb0e95052620e816b06ae102c3178d6909ca052402d87210e361c5c38e828107d6021c15d810701b234ea0a4c00b0242006c071841d045e0312096c0ed054e03a40b583c301b209bc6d88081025903b6153835701da021c36340ed85460a9c1e180ed0d7618bc6b486bf020e1b7c280816b0242107400d840b001608bc07186d709ca157c26e80c50a4202a430f8c0c81db0d5c0a482a301da041c35f414987ca0fac3c740ed85460af40b586df0d7e052420e840b0832104c07683b28cfb154c0fd453f8d9a201c35f434585621b2a153c69f055e19f4153834505463864345434586ae14fa153c2b10d5504163658105055e1a9c15386790c5e1a0414486971ad21a7c1728a810cf90a9e34387610d4e13a434f856906ae1a4c1f5841d00360b9c17482b302c619f434d83c9152e0a9c3458221156232e41a28cbc8ec31aac35382a30d0e049c34541058d960abc082475d8eba1ecc2b687ba8ebb159c2b487ae8dff05e427b41058d960ac4082416385d20bac51d410586ae209415184970f2e04146a2871102b2381c37f410582d60d5c3cb81630ed61d8451588bb0eba0414703479786d20d7c3c7416386ae058c3c78e190f2d058e083808105d222ec3db83d7173a0c743d381631c0d22ee040816b1b8922e624584f68dff1c1c37f817914551e165d38b45015232ba365c77d0d1e0d5c3b7835f05d20bac0bc88b907861e143ba88070eb21b2c3c4856307ee189c28588bb01023652365c47f0d9522ee1ed86f28f0b0d5c3b788b90786) (q (ReplayFast.packedGroup 6 0x3720dbc1b5036d05ee0bd87d082c715ac14c4117822e058a156c03305590b4621785d0818305ec06042bd801607cc03c8d78843b159410e42bb82de3062153c5631bcd0a661438de284eb09e4681427383a61962130c3691b19029e15e80a6845b370c2e4404f9a7e013a111c0b717da30040e18b04844301e41108209041a1dfa110c96700f1085603c87b10d4a215c3dc42138ad61ec20f8c21307aa07c2109c6fd078e1c0a0f8c3cf0f4905b627e84ff0a023a420aac5db0e0a1a72097c5410ef205d4360411d882a043a03cc11d031e292403c4017802e106c19283c507a60f443d4870907ba1ef204dc54702a20b62041c18f062a382a03cc079023a05b4109837680f30474041807909f6088c10a836304261a8203cc083023a01e40c784fb09a607e42a9854702a238ac342809b05b209a433b8adf0d49026e3468e110d0901e60978083013604740c8818f09a607e42a78159054201e438a8719055e0ac43718e190e4501e608e8083025e088426985531c56063c0fc81510a8e121433582610ea21d0c2b682d904d21ae43a98ab30c4a288c305822d00f21d2455986290c9e0554075823d012501e604d8191031e31d462b807908da07c2130c11d010604bc26985531c560984148818f03ca01543608e410f05098620f81910032103400482af0562038c272845e8443134c2a98e2b031e07e40a8854702da1db43a282d904d21b1456f8792825f020c0bc811d025e084c26985531c561d4454882730da508560b6818f0cd61e42097c2150921020e08e816d0f1a084c3d6848b07d606440c784fb09a607e434e82230aa6153c04181591c560a843a6875f057a1b3c3d881710ace04bc1108c75053209d2109c18f0cd5026e08e818f0cd604740b684fb0136084c11186a106c61e42109c18f036610542f1409b823a13ec0d9818f00121eb434e82130446026c5904223823a05b413082230d39098608e816d06da0d943c6422386c21a420b6c09f09421dda08ec16d023a11fc39f411d8446146c39f86e9023a0aea111c73304460ad41e8873e84470aa439382b50e7e140411185ed0c720a9a0b6c82702da0ad4374416d82da036435a416d904e0aac393811d0e5205b439b856f04c20b3c2f985a91aea0f4c39942bb85761cc408282b68577088c2f68639079e13fc153cd5d0e75098608e872904f21ad2111c11d0e5238d435a41bd87a6366208ec1bd023a1c941518727024e1cea08ec2230e760ac439f855f023a0a8c393850104d21cb42738ac715861932111c191031e098412f85451039073e20a810c823b04740dec2b10e7d047626e873a820b0474082416384460a820aec4a11d45052e020843f037e2b820a4c4b3097207da0a3c42f084e302a09eccab179209146034115822a1944652832b193504566518ca706623262082c1910a2e0a82080c6490cbd03e6218848281db10ac17640b7836e073a02dc33319dd004e39c8b8e8017002c3d9800b016e1a9c07c879506c6045402d873d0dae05c400980ed0f5606f429e40f981f20a9c3ae40f980161b5c05b86a702e203e41fc83ad0f9e0d640a3879481f30454082800b016e1a9c009862b0b1e04f43ca81bd06d203e4040810081f3002c05b86a7022a016c39e80850dae05c417382e9016602d407c872100ee183209ec6250c16002c08a805b0e7a02dc353801301da1eac1b18a16822b002c3d980b7001604f43ca86a7022a0d641b6814787b21eea09ec00b016e1a9c3d98363022b0b247588a90816f002c3d980b7027a1cf402d8a91022a004a09ec00b002603b43d582e7016e0ac408285711c6e1894305813d04161eec4fc8a170f2904f605b8013056204142b88e370c6217d400586d702ea0b4205bc00b05ce0ba41ac8ebb06b61e52049c1751535002e0a4800b002603b420e840b08320b9420982e707661e640ba814b0f4202dc049831908a60f1409e84ab0f1504f617382e906ae3aec39788570d2d024e3d0817501da1e641ac8ab30c4a18ac30d8641078a04f41ef86fb028e0d5c049872f07ea1a5a0a3c78b141a0aac3ad413d878a1e842b482e505ce0ba40a3878b06ee0c7425580a3167e33e4674845b0279051e1ab80930e5e218c34b40b7862a0c5c02a800b02961e840a484190826102c20e83b302ea004c076879905ce0ba41b38ab30c56163c0a3878b06ae3aec1a8834f0d2e35a404180b6828f0d9c55986250c16395418e8663072633f40a384f319fd052e0a484190826002c205841d076605d400980ed0f3219cc2b482db05ca0b9c174814b062a0f643c583c51caa0d6c18e8d8b07be33dc67386250df60c5c1ca861b07ce33f45f185050a06109c50c843b0b5d052e0a484190826002c205841d076605d400980ed0f3215a40a583c307be362c37d86290c4a0424327860b02ba0d641ba836f0d2e1e2c043831d10be14ec1a3415d82ea15a417282e707b20c643c5845308ca0d6c42f871d0a720a2427c414b81da1e64174814b07b239543c5414b85ca0b9c174836f06261e2c1e2831d19f233a459f82bb1a010526005879c825b05ec13d814a822b09a475885751505002e009800b02920454368812d02c61b341e282b3151604120a4c2b31d61006e0be85b080170454009812d00360b9400582eb01c61abc1cf84d90da2058c36681090ad20f8c1e486290a6e) (ReplayFast.packedGroup 6 0x4845d5407980220024023806f002e015c1b7808d032200640c78079055e0394071845f016219fc33b867b037e072c06c8ba880f301e40f9820481cb02340c8801900120484062405980f206440c7812d00b207d45f78c6304763152023c0e5002e015c023816b0521011e023805681cb047400b8057092a06440c7817706de119409f81e90aba15142b980551d8604bc072815f06aa0bc40c28783149a1b520c2c1850ee2219c3604185949a190c36d417780ae005c0b5c577027f12541b78db8823b015c1348046810b09145e74059832231cc5fd823b18f9015e008818f0012016402b811d0cfd015e04280590d421a942b3818f027e015c346816b03d2015413486951bda19da0b5c0590d4204fc04282690d4a015c3468aad0bde193c2b384530b5a1a5202bc28b0d0a015c15886a880af02340c880190012049c26e8689181a0a9402b413f810a0164352822105161a1415882a30d52049c344408580b2021473e831714c502160c781cf0cfd01660b580590ea6021409f828b14c6114c10a413f8022063c004871f023b01bc08e408580b21b543dc819b00f2021404680170f0609e42b7812d052a06cc09f822c80b306f40d9819b011a005c0c88019031e00240bb818500b204220c2c177011a066c0c281f104d206f402a82130efe3a143cf421386d6020c0b64177811a066c0c281f104d206f403c8085031e1b4c360856702ee0b2c2f88641042607a402a822d86d61f52109c079091a114c1b584ae83e304b413d82810d8106f60c2819b011a0a540de8281025906f6008818f001201bc08e86b0833701e4110820d0f720ac415786d30f7a1c2475c87ac82d705ac0c2c2b1104d05b60c88c87195608ec603416b84920234110888f052204b20aac19116ae2dd411d8b82820b06440c78104827f064400c818f0012016602c8c0d17fe08f45d580e302722d5c604813f067a300a09fc41b056a1b7202cc34100b2187c1188399193d016602c823b085a311c5ba80ab190e064c11885b5190615f417982fd190904260c88108825b06446498c01025708ec640408d883e10346a6402187b60c9a00bc017011a0082084cb05164e2c72082cc4705ca2fb2046c35f06d21e32023c46514c50086348801706b61a7200bc047002e008403c856d011a19147104047808e1aa408282b10d19041601080790212005a023c017004201e408280470213082c26d40478d1a0abc33d80471c321a22082c017004201e4106848d02f20f8a046c62d0f9d00860108017094a209a010c2b100f2023400b820d0042123415a85d70de1023601080170cf6023415a86a8811b129415782210d1a01e424684ad1c6a19da010c69d011a0ac400b80210ef1023600b808d0f6902d65e68bc104762eaa046c4eb00f1015e071861e804301e4106848d0bad005e03c8021002e015c046875f0e06041415182ab02d61e943bc87b509fe08240f88dce811b05e404680b502120ac4151876907aa1d9474a86bc821305e43ab810505561dcc5158786816b01e410481bc811b01e437682a7020a0a8c38786f103e208246cc4057802e008433d869d0d12011e08286990792042415182ab0d1a1aa42b8813f1cc6090c44040178042015c00b867b0d3a0234023401780ae0084096801705920ac405a858d0a1618e4095870f0a02158c1e885228257041c09540b582f201e404280b50102066a00bc29700420adc23f8016825b015c0108703025a1de40b6821302a905b603c816b010a17cc2c88081016904b615883f10f69015e0108079057e06140968209033605b43c686750ef2123c15887b10d9e1ed402b879a833701e415f81850dea19c4378848f05621c3c38586ad00ae1be20b6c12d020e05b41588e19114e1efa0b6c079025a082400b847f1c321e1a096c021002e19ec34e808d025a11fc354412d852e146c15b408d856238643544021855e04b400b80210d3a011e26d868c8043008402384db056a1ed2023c2b50f0d008603c83eb00420f942b1808d0eda05b42478046811b0f446cc402180f2063c3bc878d0aca286c38285f30bd6164430885cb0c421b0c04680550042066c11684b71641066e3cd8079091e19d415f8185033617143d8858900ae0a321f5c07907ea1de43c6856507d6123c38285eb08160aa43af440b9cd613a43d843f589b60fd41548756825b01e4157812d04121db43bc83eb091e0aa415a87570f0e14042b1804687eb049c3c1404780f20afc3b8878309ce011c76e412d8d3a1a3415a86a90d2a1a9426e812c802f0fd43848017055e088200bc017055e1dfa00bc0170f590fd63d6840b07ea1ef4158877f002f005c6cc43f587aa36643bf82a307e9102e11082b105461ef41face190ec50fc6040816b00f2021405a858d0a160f5c6ca4205840a1c4c101868c840b01e40f982050e250f9e088813a813b027400e436586ca2f5a1bec0c706f90f8e1e884de87bf111c225400b80161f721eec00b10590f6600585128233002c08c43cf8016205a0ffc00b03fd044600581108767002c3f542df80160b7a1d6c00b1d310e960058530871f002c24d43638016396a1abc00b1add0d16005865c863b002c28442eb8016344200ec00b00390ba6005842085cf1f1c5b342e58476314a16dc85d17fd0a9e15582b50dd90a662a784ba82df05bc15340dd8002))))) (q (q (q (ReplayFast.packedGroup 6 0x72458a43ef80a206b206ac387072a03520dac3ef162e06d4586447182ea2b2a236c50d00c511a6002883a811b0004046446787120e9222dc07d003911362b2851f1b9638d20abcceb1aaa2e5a03fc15700fe0baa225c3c507a62342210c3d10841111e08c87f0883f211c20f8b5c887f158c69a432d927e0d6c4a0421386760cb419b8b92808b0114109442b92a20f34469405d80ba392a1b1c22706c510861eb88d284ef09f413b827f1159107e4238636883b196c66e8339171d106e24b84488833179c5ab403f838e00fa20ac2c505d20b3405d8e76850b0a14454441392b2136c4a3440f90e209ec43b440d90f20a044af440b888613c2204c12711211006077833906562dea1ffc36314150ff603685e0843b098c08585450aa6342a0f7c21d03de09045f4410b859a098a008c2c10022042c1cf43f5859a099a1f8c3751cf50fbe0e581bf17ed0fb61bf83e087d70db408b43e9927214044ac43e58ad2157c4f842e388ae131c55480c480e30b0c031807105c50f8e1958b9c849f145c12743df821638ba079c00d01e5058616884c682a713744e840b982a6058405c42998a860a621d4c17701c606141d443c99c7a16921e3ce3d11ca0f5c4c643b1931a25bc4c5812712c90ea600a80a086f705f409d436d8a9a0a7c133435f859a018a0ffc00d03fd08f66128c0f047a2eba1a1c4a901621ffa17ec2fd07c10ca63fe87db1a422002190c9450a4a21c217ec387100d0bc646c894710f2257c746895885cb11c4171c51105d107fe00181fe809f013c18c42dd9b3a151c54142db826e060a166c4ef09da0ba2165c36706d220da079c01501e50afe05680b11031037606e8d4e85730eec6a442a781520b9a152c851109239a43f642978a5214b4031428d804e109c542425d862602f2119c4f102d504a62268128845b065400080bb04ba05ac174422187c20f646c041ff801e07fa10ec1ef1769085669f8376842703cc030421183ea18ea103c181017d00fe01f843d13fd07560ea82da840b08fc1218c0c83ef04641de41f187b20ee20f7c23f048631020eac2450c3d073e108820712f9070e3338da9152506f60de823f04662f520decbd9047232c2077cb7919320cbc64b40d581de0352028c051009a01820cdce5701de0e1204fc09f10d1005e030811102ed00460088016833300441ef4149802205220c4c0110fc505de008863c812f004404b416b8022224a0b2c0110b8d05560088400825b0044266410b802207da084c0110fd103de008849881cb00442d040bb8022133a053c0111bdd01160088044811b00446b240798022347a038c0110a29018e008855a80c300440b2405d84d2130c0ea85c280972cfc59c833d15e9010e1b68948807b16dc2bf81e0807710242334011809602ec1ca817701ca018c51a80c714ee042401e82e3011a0fb41f78011062e0c4418a81c3146229945358a53007601e40188a190312010c2fc857b0b6615f4038846906860ca4534401180c628d40bb8a77007a012c05d8a010082008c52c801100ba162c30080ed0722299202ec06100ba07640588a31062629aa008c06314b228d45008023007a01040bb80e5018e29dc08482f105c602340cd815502d6012c05d83ef01ee0e44532842b05da17e430085fb0c26162c2bf837d0022029c5298251025a0a4c51883190366161c56d81e0814f34542be8041031210fc0df82f30af6017c71680870216029a031c063048a2852096c1df0259018e02580bb0722073c031831703e208c40bb81bc80c705dc5188063039a2a8a031c231039d00f60bb83ef007a08146bd8305060e0ffc5188a1503e206e401d8079048a00bc17f81cf05ba0fa4551403d82ee03941718a770212299c0318a35060a0c1c0638a31140201e40e3803d004606642fc82dd05fe29920ccc03b031234542d9857b033207bc52a420582ee29141228ad483e305dc509824513f9073e0bb8acd048a290a0e1c3fd033506f60e58aa2833705ac530816b02ee2ae402580bb048a0e5451f4155843e012c05d8155072602320c2c0031c0105de0258393017505b601a8aba82d7055402580bb072605ac53b8243146905ae11f8241149d05560258395017504be01a80e2825b09441494123878e2342090c615107d03961f6808d152603945254109897e130453688b714b90416075809281cb2b9c1228a6c811b02345278a35047628f2046c1230751012e552804b01ca023455f833706262b62072c331011a012c196831315810236187804b954a012c19a8b07154a012c19a832d061228a2025c04b144a2afa025ca31011a0fbc02580e506ee0bf41868acf1422028c2838a6881cb2b642548a9e8097012c1888a10809728c401d8a690852074c025408d821215542a484bb011a0fbc1f681050642039404683ef07da04141908a24807b00fc020803c821302341f783ed020a0c841878abf066e12dc56c408d821212dc19a808c82130cc419685550a920424560411d92b213744ab4109861e12ea082c40f082e106c1d940e586122afa046c309160d01e6212842914ed01661e882b880af0ec43f3404786ba0b3200cc27b09ba087200bc2c10aee1332008c0c706f50026023801700ae0234008800906de01bc03c816d0212006433f80ab02a900660828191003200240e181b900b230345ff8295047a) (ReplayFast.packedGroup 6 0xc4414d8043006a0f7418b8373060e0154043834f1c0611241578c7105460ac4163886b114215b451c8dc901b203ac467408780860c4401a83dd062e0dcc02a841f05fa073404380b30ffa08341ee831706e6107c17e81cd0852255c22a80e706b60ac44ac82af0841039e1498249083e0e5419081930b6a345407340b38622107c0e6817901660d6a0bcc23102a72e5419a8ce681670a4c12484a70622107c0e68429060e01541ca8321032616d42be8d15016621dc3e28455041a039e0cb820502a502ce6e480eb01ce08c417a8ce4810f1ffc4aa8875129605e4043837501fe16742c782af0166020446a4375855e1752102c29307263a0a021c03507ba0c1c10282690136010c13f89e0840b0c4414d831102ae0e5401a8205047f202c1b483670ffd081618b837305260e4c1ba41d7847e09045e4839b195505fe1028bab04822f3204dc35101360d3a053c2c1025e05fc05341c983ae072461f43dd84ee0c4414a829a877f03fc0ba8d82875b10a451942fd99da0bf467e43759146107c128843886e70c4404f427784ee103c0eac27905022512068c0d1025d02d60ea80b486cb1ce45c4432180660c821afc2c506bd0d1664e8b81067232a217ec333174107060e0880d0672178a037c2fd1b5201ba197c889040d054e0a98b6f066631b2141c56707ed022e045858105060eaa190c02b005e2d3201dc41100750b864a3820b125d0b664e7849913e108be1178c9c858f23544ae895502de24ea021cbe5058e2f941b2804284eb2de40148bc4849b34fc029422f989606ec6014141882e0502003c0071acd00d618a80348443094405d810c829b05341108c2b066a2d72110c33106662d8a0a6cb5f184e0cf461b40a7829a04c4053421789da13bc1d9415786b2055a109c40707b907860f0834483ff159c1f241e189f600220e3c06b00ce01b4004801c811b065404640c385c2030a06dc1c701b506a65e18c01048a324a0a9cc6718ca0cbc5b6410d88fa01a400483b306ae114201ac06906c60c5c01a8dd1092a3a8c20d847d055e0c4423f82a30219053609780cd014d04366e882c90956027c20f84a50462043463f8ced172a319c0fa8216821b1254034800902ae084c3fb83ad043e13ca077cbdd048a33ba01ac295062200d204fc40101de328c1998b7c80df133c1ad403580d20c5c14c887d08fa11fc1b18009006a15dc1578dd105b21254249841b1d460a8c0a6810d1d9a12b411083bf08960d6a01ac03508fe0a6c03481b904ee25842068321081e0da46d5403580d20d8c51b89f700de007c183886902be0c5c43e84a5006a04341328999049620e40c985b70afe027c08ac887199d027e22e81e1087a317201ac06906c628dc4fb806f006a001c18b849509761574183886902be027c23c847f00aa00240d48dad043a104408a84c3045e0a741548ce106760f0c0ff815310e6250413a88d283ff2a2c1b4824c822b11fc034829d037225841b481ee813f125c0fd8069092e07fc0378035062e3744183809f1a8a057c23c849709a201a4004829b083e06e44cc81a5022a08741d981c909961fdc0f7411594ea04542008245072632aa1b1c0051a090cb65e28c030472320a175c1ef19c10a161ec807884bf098c73082ea83730a14196406980d21782085c10b031e097a034c3f100d20ff40dc83751cea21f413182670836374414a435b82ae33ec5cf833319d5055e1098156851312c425a8445082901a603489f906e613d2034c1b906c601a423e819108f20b3416284b1096a12dc05d8e750766111413240698bc2355c1b1885b08fa06e40c88479059a11fc1fe82c506ea39d414c8265107a018c6d6855d082201a2142c28505060a244e8432d9282255c14388728497220c60e4203984208c4665406980d20a7427c8abb040609dc20781ef04f20cb2101c0550622137c281833b078613040a9835b151626fc4e08e6f11ed054e235820313a2270c45481530495080e24882030cd2221226fc46b05e2137c67044f98552356c55b888909f1140e6108c8d039a337a27cc311053609dc20f8241046222aa255c5e3065610021b1c1b903220b141b184b1096a02ec25544f5860e02f21b1c1b904a6094423e819108f20b341fe88550aee0dd469c8207079e01a41b144f391a625644398ead127113ae51b8a9d002a34720a9c15313a512be23588a913a623ec4e48e9313a1100e63c8cc70806316a19dc41d095e0cec5c44409917a227420488be83730ff423f81b889d3111c03041b983721782272c41f039210020dcc3170371133e71e842a8373178426781b910b62662267c375099e0a6436482a1053a0aa40dc8d570352043442d806908d60bc455d8ce1060e27e426fc421065a2a2c3218956899f17840dc885b1332133a269c999095a2a4426944cf8372216c26782b689a725144988937024e251a190c321128d133e23c81b906ea0c446ad88890535133658885d889873234260cc8b06722dda257c41d19990cae2f1889706560702256c93312b2255c0938938895711841d9449b866a012a24cc56510111246472820311a5123e1ec84d6891729ec0f441b98bc201b414941b5836a2c8c62781b918110f8e1e883d31201055e0ab8d5507c5100e0fa840283ab035c0ea448588ba375c15641b7816e300458481bf17dd02de05b81b70396)) (q (ReplayFast.packedGroup 6 0xd641bb801d073e0de414180b4803b0b1405380d50131005e15480ef0012037c0708131026a0e341ca82910af20a5416281e90342096400b801d02d6026403d848305720272090c0ef109a0acc15b8121058605041488295141207a435181a1049e0f841cf8379070a005441d80b307c20d640a382838506203a090c0ef056e0e541c68e5d030a035c161884d056609a414882950242282416f8147830600241bb814714fd0ace69f8377009d0556713837681df0024240847b056614ac077829106320b140aa42b3856611ec24080090a5214cc29682ab073e199c148835f052a07a40ce82e980ee02d216fc2d31b26329a169c5e516f20cdc5be4121901e01cc09085c085670e3400481d18a5211ec2408295052207a416681a304a207420adc29d02b50a0e03985c1022620fa0adc15b07ea0a42043c67d010d09fe1e38a1d079109ee06f80e107fd09e61188c0683a7302465681d3164509d603d8a36810f07840fc815f010e0af210ac5b1042909c65ee82311769055e0ab883506ba20da137c84b06d627c20ebc1ff0ac615b44fa409d83ae018a04cc099013909b66758231187903be270837701de0a42117c22f11a50926225842a828f11a40a3422f8ffa2554494828312ad085e118814c8423174c54e4201811a002a0f2ccbf06662e1a0ebc08d0945074626b800a81cb039468c41bf85a210b42148cf4836f33c45d283331a01025e702809706ee02ca0ccc48d0dfd03be16f80ee82ab138429381990015032660b80c91885052e23987f0828f11cc1a584e8812f11cc100809702b904561ec83c081b7266454c40cf819e055205bc0810cc9010e0548b3a807f200c3fe8e690fb5009e013803f03d609dc03480091406053c024821704c900fe232803f04ee009a01fc02700d200242bb843108f202dc0f28043059a3b32013c4a5036e133408a81470602052c0138b2d045e2e22013c427004e2c5459782111635009e213802701522dac06d8b72804f009c213828d007e31720a5cb3518c22e4466a8c7b0152052a0a3c4cd094a322c6248c911802051c21e8484836f01a425b8465028a130c0db81bd078609240e881bf0672075a0dfcaf1037e2daa0dbc47f00d20abc15181b702df1ff43ed880302de1fca06dc1f501b509ae3fa8a910ff9095e3fa87fd0b7e200a117c0a9045d09263e187f4845f0744201411583b6129408a824b085208bc4fd819280ff057c03f422f8b6e15fc22e843d18b6317c19c8b6a844f01ec030422382de24ba103c223040e22a2111c28104f22742103c27b11790126024804282470f54091420589c2138c17441d7966206fc62f41d199162cb40df8c5a83931fdc44587fc80a3003c02840b7844606dc05b8b0a828b354c0a28c8c823f11143024051801a047c02841c580820712021c04310ee09c443640438502010a0e0c48d09ed012613e827f009106f619d841d1995065e1a783510aa638a20c6c2df069d05fe28e82d30db227ba01ace5d0069055e1b589da82a7054c1b48dc082a7223441540b382ae0d6c059815282fb05ac07c4179970a08ec5cc4129825230aa099c2a1022e116a094ccf3047632d2081c361117103be295852706bd039e2bc816a81670cf432340a7826e04cc030409588e60632047c4051afd005e0c78257002d022e439808b10a5004e39c801306ca0cc45c5408b90de386443c407582fe06a2003c315000d01261368894808709f41378934806b156415b4007862202cc0218473065e001c0248269008611cc059808b006a0abc158812f1d8a0baa024c04308e602cc197808f0116012418b80e680930c5c1b1808f060e02cc0458043006a20ec51b83411c060124638809519da33946148b9518ce01d44d54095946e0d041188c3f16c230c45fa8427005a0bcc2be8ae4811f02cc02180a7040e025404740a78116029c64681d7180d029e045803501660c5c1838ca11932301c217804308e60d8c19283270682029c7018bc9009231342f182f30c0e16f408140b384ee0c5c059808b052a039e66f8ccb184202fe0e68230816709dc04582951919022e1888317017e03bc18380b31cea039c01a808b012a380c4028595107a0d9c135408b817e00d40bc808a817f03bc05980e7008600d402a833b078611cc1258889040e02fc0be81150952073443a894312aa17542b883be81df02cc0738043098211cc444820704ed02ce01a80ef02520c1c0598e03047e0ac44268dad038104a6073803509820d1409481d1047d04a65ab83391805039e1888295058205e407386c91cea06041fd40e7806a0a5418b8179060e380c0738363008620ec02481c1047d039e14a8035062e05e41838e0306c6010c41d804901ce08fa024c2c1009204a46d68449109a15d42364179808603bc103808f811e28da077c04306c628da073c419067208ba059c3071c06040204ac095040d029e00380a6810f089c133406f84ea00c40168b4880870c5c188804306e60bf420f81cd00de05e41ad406f85fa107c0e68393072a019611880ee808700d418380431d760c4403284e50755019601a83dd062e0dcc18380431d760194188829b00de0cac1d5406f8302362416081290c6a36b414b884c80870c44021808707ba001c03782b30a5e04bc0f7406f883e0f7418b8373039209a4157812f00de07bc45981bc810f) (q (ReplayFast.packedGroup 6 0x504151822b0169026602b8021012601dc00b806b055e153c06880e3019a0c541ca83bd002a20ec04f4057802e001c00b826900aa06340368021012606cc0ee828b03be0c5415184a1055e153c0a0815d045603bc44c838100ae035c22f4093802e001c04c802100ee024c18a82de813300840498017000e07740ae83150165024e0c6802108de3b1400b806d0012001c0ee806700d6024c223815d06920d3400381dd02ba01dc2ab806d05b601841ca80b504a60a4204bcc0504623252049c017062a001c0ee818d004205e41ca8387012606cc76f842308de3b1403681f31c0a03bc0328c31188230d461f8c3b17fa10ec25f80c2812701dc04f407382fa0ada02bc26d10c203fc2cd8629012a05c402b80930585015e55980fc804306340a0884d002e01b40bc8315000e03a4717802105820a2c16b82a3031213c4031816b0a32015c1a78096804306340748017000e07740fd806b00ce0c54036800902f20264088807301de0d3c1aa847302a201ec010813a81330a4400381dd03f601ac18a806d00120adc03980ef06aa057c1f5809881d3005c0c6814102f238bc0748a4102d903a61ca80d7000e07740fd81b300da0154134820505160a8c15780e90b4e070426e859903fe03fc0948e3b08110706137836706d2213a074c00703660c540368269033609b40748095076208340e04205800e07740fd806b062a01b400482910196037c03980ef025f02641aa4073862a01b402a826900e6066a065c12f056e0334065836d054107fe118833916cd07e664e82311815077e03581f882bb19b40ae41d7988208c4677418d831a005c003806b062a01b4004855308f612040ef8077033603bc24e82050a660ad40eb8e9f0169077e003806b03ba01b400485530902127c1c782b503ae14cc15e839e8337001c0cd8c98831b063400b41d789023a8455d80d4831b01b4004818c833706cc13c406d80da001a0c6c47b09020ac4294852d06be0a42039c5c100e6203c71f883e82f30c1c00b405180a206b207dc5c109ba03ec4084155846205e2091cb3d04762ca2048c0b1015a2bca043c3cd13d9013e3e288030ffa1f6c3fd8c1501b2048c2b18e22802f013c00b8829002e021c145804f0121049e152819b05961fbc3ef81270fc1024616082d70121025604a81551091021e00b825d010d05f61728e70810f005c1898087009e10c4528809e810f0a5400b83050626013c13481df001210c422980f902822944109818d01de021a04bc0ef08bd02460a0840b02f9013e158804e80970244025849b06622bca048ca7f03960532027c01704ba0ad40274087901e170441f847100e5013e027801708623464726828f08860b1414b404f802e077c004847b0862118c18e800b0a5e14cc296829106be013c01b839f010e1354174404f802e077c00484630626060c23d8431059a0e3406a8253012e013603b82de802f005c0268d3906b234ac0488a471a5a0abc16a82a30562213402781ad021e022c1348109028f234c4ab895907d224e406c816903fe1084220410983ae05d41fc86290c4e193c31c81471ac23afc46c404f85820a2c08481e8809b01340278359063208fc077824d021d051e13f895f1cce24f2027c04d0526005c15882af05aa0a8c134884d030e08a416c810f009e051a16cc319009e014a114c269042a08a413481ad04a206140a381618b3e02d20aac7ed10a23864411409582c2066c72287df1d72206a026c01705620abc16a82a3109a061c0268319009e09ea026c28b028208ac42681e9058208540d88109001e01340c2809502aa0edc1cf4095812a05561748154859739bc4208a810fb100fe01f87c4857b07841c181f9857a07e2152c2a50fad07d65f38bdd177e2eec5e48be3087a109c0fa80c2858727944f589b10c1e268a07ec4090b5603f42cb85990bbe3af44d242b985ee0c62049c1d7020a267404942b390a6234c08988ce813b02745e542839192214c6a088d284ff257c4ab83d511ad09ee145848a81c3038401b4229821e051e0458c15045e0b1c1118147007e022a111c925045e088c46341d18102231a0e0c91907ae27c20d0cb63174a02fc5cb419b90962054093881e82c31f243eb87cb024e1f62074c1d71c76024c08280e9132a267c70c88ec82af329c5cf80a91681051e10681c0813b2bfc0548b5081071044549819a803b09441144017802e291c00e852f0726353c6a8839b06f60ada00ec017003a020c04e413182c20b8a04ec0bd0172028c1488301052a15e40d981e90d4609640b5848308460b8a041c01d006e051c00b80bd090211ec294852d0522027414a807701060d7a00ec38d072a005c0a38131104e09ec15b8e5d017a0d64523826906e2007414a8a9d036607a435182a109fa055c71e819d842e04a20abc46b1d4a12bc13f849905b228744c64147828e0a540f486a30169051e00b8395071a04c4413827b056e39741ca80bd06e22a7453f4131817a0e3414a808303a1048653d831881df0b2c0ab40d580160c7426b40a796ae08c45bc404f842a013a00bc0ef030e005a04ec291052a0674043401d85220a540ce81e8802f03bc42682b302420aa400b8037028200241488579052a0b140f481a11412094412c811102d6027418c8d7b003a0e7c1f38151016a01dc0318353076a146204ec0090222) (ReplayFast.packedGroup 6 0xa0444f402d800e003402e802d05520abc23f8277007e0514021c8030fe61f1440087f509ba1404226403f896612e41ac802d055e0024006827700ba0aa423c847f08fa1294184830104d6134c013835f007e03840f8403f834a352c1ed813b03f6229454883d1128d00de0a580b280630ca4401402d806e00b4006800703a20bfc0184037801a00b4003805d08fe00dc00cc277028a1f6c401880100321fd201bc00d005a001c02e8dd1092a125c0e481c707320baa016c007001a00b401b81950612009a01bc4b309720372016c009001a12cc25c8359000e017423c847f08fa12941848301004e065401b82b705e209dc016826b084206a42ee81df007e0f8428b835e806f001c0068309004e065400084b3097211e423f847d00120a8c501816f02ce053c0a88037030a033c08581fc806f0d640458309004e06541b784b3097200dc01f810b03e20d7c10f866709fa352c2758093078613cc21f895f129e23642068a80807f012411180d9048d00c604e8318805b0bc4210846b000e0e54184830103f626640dc835f09fa10fa008c47f005900360068011005a20a2006c011005a003421a8011090600c4003829500ee050415182d7030e034405580b4805b0ac4297802a802300341878295001a0bbc0188dd1092a0a640168011052611e423f8435000e00241cb839907120e9403e8251010e0e8408781c880630c24006402d855e0a5200fc0b5057e117a008c391001b008423c847f08fa12940048293052a0b1416682c9055e15dc00681f3092e19ac6a28d3f07be0d7c12881a504ea0f641d980ad002212dc0594011810e001c02b804314fe02dc0d08129043600b42fe82ec801b008414a82d50aee0a8c157800908fa11e414982cd058a11fc0038065001a118425b84b100f20ecc00880bb0a1e0014028808710760c140da8197039209b2006c021052a15dc004847d08f20a4c16682c508fe001c006814901ea0f7c0e88213092a35ec018400d80ca008414a82d505460abc004847d08f20a4c1668007003e012c00689f7030a0c941cf81c3007d012e2088577055e11e423f847d000e002410981ad09660dbc087835f08ee143c021403f88220b14008839f09660dfc1098051006303c4133401f80ca0a5416a80210aee002423e847905260b3413483cf02ae11fc1518479001215dc23e835706be14641d380070766083415782c5006200140c280a1064a05dc00f8007071a012c01f80af829a29fc11881550152048a025ca7f0096015c09482ed0bf2184c06480bf036d00c623f82a3001215dc23e83cf055e0c040b080b5018a04c4057803080cb0a541578009004211f423c8293059a0b1423f83e103aa0e4c010847f052a0abc1f085770546002423e847905260b340038269044e104428780ad06be007424a84b3021e072401f839500ca2af409e422780420a542bb800908fa11e414982cd079e055c003800908fa0f3c1ca830102c2085e26380b5137a031409880bf054d0836230836f057108261bb80ef040507660f681e700ce02340d8404f8fa620ac380884a8087001c043804f14fe085c02141499c5e132421984b9096605241af855083a7108410488d8810f021c71e891d079624420e8c3970631034e06981a31be902de0e98b43039607640548b64813b21ec013406184b60182018c4a506b212cc1b7830900220e7c1d98379086e08343c2809d00620c6c0e883f3016d00c653f81b70086109422e8031106502de469893912b202dc4ab41d18c4e1824312860b067e07440408dd91199088e14188d680fb0ef40fb83b900fa27dc19241e183c2210c1e5884a80c7018c22883d884270c6417d8dd0841b09fc159842104130f4c4ac420792c20352102cd910412054a100c3950379035623582a501aa190c41583e31ba9035606a884083f7077c64741f1897212cc1b7835f032211dc0b241e395161f344178e971061055e16284b909660c0411040ad87c20fb4247409982ae02b404c41e187a20f1442241df9666334c6668ce319b60a320eac4610509071e18c8053004d06fe27085270a560802043c3d3010d069e13e81d4802315dc0084191832208b20ccc487091216ca0c6c463060e0632090c12103d105ee17c812e82cb0b340bd404380862e5a03dc1ed03ce019c0e3819500fa01ec000806104b605920bec30702f906360ee8450800b001456b40ad816202b457b417d860a07b20bdc07f04c503ce0a580f31075052e0a58227107505e66768231187d016e5d1805b19fd05c64eb81e682d709dc6f9888e82bb081c1b489608277323c5bb833d19150446206828101ff098446b40fd845e05bc1638199044500ee6b5803b03c103a6003805c81cf0c3c18881ec81c73b542e040d7862a391a04fc30d013d021e1eb808681ab1fbc41887d902c62142068c22b058a09540b540cd8a420ada061c25711a623540bd88ca815703140b089bd0686117a015c021061e00aa04fc30b03d100be184802080570a54017802b004100be0ca80010012008421a829104a209640d1802f07120352017c0e7090500ae18881e8805300ac014802f16c100ae5da802b169d026659180ab16fd024e0f883bb034e046203bc3990043005c01081e3000d015e0df82d1185e10946164021831a00842378ec5002e001c02b8021012601dc04c818d0516)))) (q (q (ReplayFast.packedGroup 6 0xc146608cbb0162349a010c30f196d007e17f8cba803b01b4000401980da097200bc1b301d100560638023087615f430981990b66289c1be831f01120d1a008cdaf000e02f2007c00f0ada2f1a007c9550ace255a006c42d085e3342005c0690001002605e8069005d000e4a4804712a9000600a8011001a039c00a80110002005c29982b102d606f2000c015001214b4294800d002205c4046800b002e1204299847b016601340ca8001011a0d7c09681b10422000c007817a802f005423f8016802b006400a8186803300a469f8021001a007400f839501ce0064013801d0032005400681b3040609b407182d28053008400f800d003a0e54073801d0032005400681b301de08240eb816b01f60b7a010c01f071a003400e8171072a05f400c801500120abc1518005030a008469f809b08e60504426883b01f22adc0d881ed00d607dc2a6825e8043003400e801f055e001415180e7003200540d9814101de28dc1048ab700b60904557401f801a00740738019002a06cc17585a7038213740ff88aa803b00540108397002a0084187800d062207a40ca800100560a2c16b84350282213411984828033005400bc00d062a035c1848016802b003400c80e708ca007414c887d03ce07b4035806708f206cc0048015072a0e341cd81f7003e00a409a80df005a068c1d984d700f602ca016c88f0401007e23281ed055e05b400f4015803200340738465003a0a640f6806b00ce079c23c847d0366002400a8393011e03d41c581f7003e00a41f384c502a208746a281b08053021c136802782ba06f200fc4650532280c2bb8dd1029e125c10e81d8802b003400c80e7003a11940f3847908fa06cc00a82a9003e0e7c069802c803f002400684650032005415780e7003a0a6443e81e7032a000416d838707b6007c0d183b309ae096c0a5829b02ba07ba00fc88f01e60a6a00ac00d0032039c232801d053207b4035806703ce11e423e8009003e060c15b8207002a0e7c01381a31bea04cc0b24027911e06f200ac2b702fa039c232829903da01ac03381e703660e1c1f080cd0232093c00a8495025e045c44781a9113608c4125401f88ca374443f8074803b003406b8019803e0c4400f801d052200340ee800908fa00a41ab806b092a119400c887d092601cc227847500fe056c7398027016500a6006801f03ba0074148846500320a6443e8009005239b4112818d076500a600f8311003a0adc00c800d08ca0a44162829900620a743338253004e0e7c01a8135006d009e00e82b7001a007c0ee866b05220b14232801910fa09a425281b3078604e41ed813702960c1c457810d004e12f40148e3302a608140608a8b0c86212a014c05703ea00a40bc805b0c06117431f85ff01da09146144031803a0adc00c800d08ca007c0358291053221f40048ec302be01fc01d84c500620e342ac403b801a007c035801d05220024232801910fa3b0c03f815f056e0f6c018ca9d060e21a2016c45f098e08c419c82e6803f0074148800d08ca0064134800903d209440d183b3003e0aa412780d507c2021c04c401f801a119443e8299005a0bfc15b844f001a119414c887d036600c400f84d907260e6c01d81e1007a029c19c832c807b0cdc048403b8132078c421884b09fe013a00fc44f09ae0e1c1c6801f016a131c0f08339034100c60188393073609b413881e100762af4603403b846232ca018c4d7071a117a016c31903a23a7200ec00d0aee04fc15782c108ca00646e8849705aa002423e82a3003a01ac1d4806710fe12940d982fb0622009e03781f9014e025c0cd8339180610a401e8192803b11946e88497051607a4090827b03a200742334019801a119423c847d00120dbc25c84b300320abc14882c5059a009c03581dd0606018c1108a9d00fe3b0a013c009097211f423c84b300320abc148835f058a0f7c1b7800d08ca06cc0f482511af6068c1ec8477004e0c240ce80af03c1009e09c8309042d006625984b9001a119423c847d0012006414882b7058a0b341af851707be01c414f83e10346020c04f81e901960e7a00cc4b309720dbc134800d08fa06cc00482c105460a2c1ef8189003219ac6a287e5033e07740ac83b3025a04541f08309015e049a00cc4b909660b041ef82a308f20034013831505820a2c0c4836f04d206cc18481270032001419280ae804f0c5425c82c109660a8c006828b03120f7c1ac826908ca12940d9827b004e0e7457589bd016a0254062845701520b9c31184290079009e1ca8127003302d406284c7015208c41734015832a000413a806104ea0c9400a8044801b003400c802708fe0ac423d852d0a5210c4004803b1c9a0394080835f01b5009e00c800d001220a41898317061e10c423c8461096a12c4013811f051206446a2815f04390066003801905520ad4157800d00ba09dc0218145001a006415782b5055200b40a0818704ee0ddc69f810100ea324c6008ab702550066006805d007e00641588277028a1f6c3e288010fea058c3fc4019807e003402e8019007e003402e802d054608fc0458031028a04440a3403f805a00fc15882770a66003418483771a7e040409d403f805a003402e803f04ee0d640c180310bba030c17882150102343c117403f801a017401682a306b2022c163835906ee051c69f810901fa) (ReplayFast.packedGroup 5 0x39741f4811d0a3d001e0038030801f074c1e1801500760924158802d0ffa02044398941001606e4155856b12720364007402d856225044398169001606e4016803d1a2e00fc30c85f5006d00f64a48069075625544a0856f10e6046c16785ef0be6185c308803f14760c6c7518dd91b3a24a2016c06d0372002c4a0887300d214341b8803d005a17bc30b803f1bd60ef201fc3790746253201ec0691a7e165201dc8d3002b0f4c23f885311aa0d9c00088cf0146235437086e50562232c0058287002900de0b98592805b0b240164027846e090c5d6401d804e007411a8034801f041c092400b92ae00ec4ad83670016235c007895f006e386449e403b8016235c01b893d020e003c4af856300d202944004037801e00dc4008069054600ea01bc877001e257c00580fe801f0aac49e800b11ae041c01e800f12b60d9c1e98037057500f615889450ae201a4400800b11ae0aac0a1893c801700f415a895f001601044a28877034e0162005c00b055e00fa020c2b512be0a8c49e8501007a21dc0ba83d11a5100fe4ad8945041e082c4968007800e006a01ec03d06d2200201ec06906ce256a01dc95b128a257c4ab887706ce36aa01bc87701b2235a006cc25166e335c00681cb1a4d009658482311659008e012895307a2254200fc1db003d00560ba80eb09ce159c5db818b1b9218a431280410c9e182c07584e702ea062c08985671c862b2c0828dc9097e116401180150b0900d611e8035004e08e400e403584760212015c02b07dd00ce01580f68063073c170402b80560002017c18f037d00b6698817e805701b405c402980da361a013c02b17d2009c5f58bb90002028c0368029160100ae0158bdf06722d4a013c02b17be2ee4019842f179a009c0c985bb0b120c5c580831317d202c402f8041060a2f82013cbb9179a072c0e680268053141c014402b80560c44580402b8612015405e800080530c045f0402796020c5c5f54025878a0f2c4ac402184622c2460f81c51849007e00f8b091846307442c8bee803f20e41188b2d0cae316a001c069003e136c0dc8002803f01a44388943128224fc0ba8102803b306c00f8c59004e33040108cc5037610f400e8b2b004a32241d68322804f32245c38309196e00a45c381e5067a330c00f8c5908e614cc1d78cc518ee173401340298152009e18a8b2a803f007c0518000803f306c6448021198a073400f8cb7055a16e42e78029003a2cac2838cbb00a607cc10c84a9004d00a6014801d165500a6010805503da002400040278602330200fc01f06222caa00fcc1b00423314283801e8043322418b8b2b0042306c0e5842f0626)) (q (ReplayFast.packedGroup 3 0x213452380170016001c001400b83020b740154003803201b400481ed002e002c008830106b2003c00280a30006006c154827705e200346da811c8037002400c806d03da01a45468a47000a213400e801b056d00760d68033056d0056004801900da07b40518a8d04ca151400f8a8304ed003e036800e800b01b4002800f86e202f2002c06d017a001400482b101ae09da002c009061214cc23d82b50556004c1928211000a199c007400980da0022007c035003a09040134007801e01a400a895912ba0d9c157806912ba001c20940158046003c1e183d1055e01a44aa856110e6250400580370bde17b430b8639007e) (q (ReplayFast.packedGroup 2 0x140c38002800b0024008800307160e4c1b88029003201b4158802f042207ac13b8012800701b46c3800900220c0400c806d03da01a4002884d0006001c0d5806d03da028c024801e800f0064036800903da028c16e8017149226640d78021004a00e466782731839000e00a8009003201b40f68069000a) (ReplayFast.packedGroup 0 0x100d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19278 : (runProg 6 (evenMask 217) (s19278,get4 s19278 0) p19278).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  intro h26 h38 h86 h88 h90 h94 h100 h102 h106 h108 h118
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u118 (R u94 (R u86 Z1111 86) 94) 118)
  have u82 := (R u118 (R u94 (R u86 Z1120 86) 94) 118)
  have u70 := (R u118 (R u94 (R u86 Z1122 86) 94) 118)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s19278 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4782 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1181 u85 85),(R Z5964 u82 82),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R u49 Z2517 49),(R (R Z7203 u82 82) u88 88),(R u49 Z2517 49),(R u49 Z2517 49)⟩,Z3641⟩,⟨⟨(R u38 Z262 38),(R Z4958 u76 76),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u26 Z1410 26),Z6248,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u118 (R u86 Z2797 86) 118),(R Z7489 u88 88),(R u118 (R u86 Z2797 86) 118),(R u118 (R u86 Z2797 86) 118)⟩,Z3984⟩,⟨⟨(R Z590 u44 44),Z5147,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z6747,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u63 Z3128 63),Z7812,(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4173 u112 112)⟩,⟨⟨(R u79 Z792 79),(R Z5486 u124 124),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u106 Z2116 106),(R (R Z6956 u70 70) u88 88),(R u106 Z2116 106),(R u106 Z2116 106)⟩,Z3321,Z4544⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4846,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u26 Z1236 26),(R Z6064 u70 70),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u113 Z2540 113),(R Z7231 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3739⟩,⟨⟨Z349,(R (R Z5000 u76 76) u124 124),Z349,Z349⟩,⟨(R Z1499 u85 85),(R Z6380 u88 88),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u127 Z2852 127),(R Z7532 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z4038⟩,⟨⟨Z671,Z5191,Z671,Z671⟩,⟨(R Z1918 u102 102),(R Z6799 u88 88),(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R Z3200 u30 30),(R Z4248 u124 124)⟩,⟨⟨Z951,(R Z5647 u112 112),Z951,Z951⟩,⟨Z2203,(R Z7019 u70 70),Z2203,Z2203⟩,Z3445,(R Z4684 u107 107)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4893 u107 107),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u26 Z1303 26),Z6130,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u113 Z2621 113),(R Z7277 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3829⟩,⟨⟨(R Z404 u88 88),(R (R Z5054 u76 76) u124 124),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6544,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2921 49),Z7617,(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R Z4078 u76 76)⟩,⟨⟨(R u15 Z728 15),(R Z5264 u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1977,Z6865,Z1977,Z1977⟩,(R u63 Z3247 63),Z4424⟩,⟨⟨Z977,Z5731,Z977,Z977⟩,⟨Z2347,(R Z7082 u88 88),Z2347,Z2347⟩,Z3500,(R Z4732 u124 124)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4916 u76 76),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1389,(R Z6188 u82 82),Z1389,Z1389⟩,⟨(R u100 Z2679 100),Z7340,(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3876⟩,⟨⟨(R u106 Z503 106),(R Z5096 u107 107),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6620,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u106 Z2997 106),Z7672,(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z4121⟩,⟨⟨(R u79 Z754 79),Z5432,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2038,(R (R Z6910 u70 70) u82 82),Z2038,Z2038⟩,(R u63 Z3266 63),(R Z4500 u112 112)⟩,⟨⟨Z1006,(R Z5835 u124 124),Z1006,Z1006⟩,⟨(R (R Z2398 u102 102) u112 112),Z7144,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,Z3591,Z4756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4807 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1190,Z5982,Z1190,Z1190⟩,⟨(R u113 Z2527 113),(R (R Z7211 u82 82) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3672⟩,⟨⟨(R u15 Z315 15),(R (R Z4964 u76 76) u124 124),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1414,Z6268,Z1414,Z1414⟩,⟨(R u63 Z2811 63),(R Z7500 u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z4002⟩,⟨⟨(R u15 Z622 15),Z5171,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u108 (R u100 Z1855 100) 108),(R Z6752 u82 82),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,(R u127 Z3151 127),Z4178⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5503 u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z6972 u70 70),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,Z3357,Z4552⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4854,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1282 u90 90),(R Z6076 u70 70),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u49 Z2545 49),(R Z7250 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3760⟩,⟨⟨Z365,(R (R Z5008 u76 76) u112 112),Z365,Z365⟩,⟨(R u94 (R u86 Z1534 86) 94),Z6416,(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨Z2878,(R Z7549 u88 88),Z2878,Z2878⟩,Z4046⟩,⟨⟨(R Z694 u30 30),(R Z5218 u112 112),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1923,Z6808,Z1923,Z1923⟩,(R u118 (R u94 Z3212 94) 118),Z4326⟩,⟨⟨Z964,Z5651,Z964,Z964⟩,⟨Z2300,(R Z7037 u82 82),Z2300,Z2300⟩,Z3456,Z4698⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4899 u112 112) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1341,Z6144,Z1341,Z1341⟩,⟨(R u113 Z2633 113),(R Z7308 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3854⟩,⟨⟨(R u1 Z426 1),Z5060,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1606,Z6560,Z1606,Z1606⟩,⟨(R u113 Z2943 113),Z7644,(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R (R Z4098 u76 76) u107 107)⟩,⟨⟨(R u15 Z737 15),(R Z5288 u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2002,(R (R Z6887 u70 70) u88 88),Z2002,Z2002⟩,(R u127 Z3251 127),(R Z4446 u107 107)⟩,⟨⟨Z981,(R Z5743 u112 112),Z981,Z981⟩,⟨Z2352,(R Z7088 u88 88),Z2352,Z2352⟩,Z3525,(R Z4738 u76 76)⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4920 u76 76),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1394,(R Z6204 u82 82),Z1394,Z1394⟩,⟨Z2700,Z7359,Z2700,Z2700⟩,Z3881⟩,⟨⟨(R u15 Z518 15),(R Z5100 u124 124),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6700,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z3025 63),Z7744,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4130⟩,⟨⟨(R u15 Z759 15),(R Z5441 u124 124),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z2045 38),(R (R Z6918 u70 70) u88 88),(R u38 Z2045 38),(R u38 Z2045 38)⟩,(R u63 Z3270 63),Z4510⟩,⟨⟨(R (R Z1019 u82 82) u88 88),(R Z5863 u112 112),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7157,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3613,(R Z4764 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4812,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1200,Z6000,Z1200,Z1200⟩,⟨(R u113 Z2531 113),(R Z7217 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3686⟩,⟨⟨(R u79 Z331 79),(R (R Z4987 u76 76) u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),Z6292,(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R u127 Z2834 127),(R Z7509 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z4018⟩,⟨⟨(R u79 Z645 79),(R Z5183 u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z6763 u82 82),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,(R u127 Z3163 127),Z4188⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5507,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u108 (R u106 Z2173 106) 108),(R Z6979 u70 70),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,Z3397,Z4638⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4858,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1287,(R Z6092 u70 70),Z1287,Z1287⟩,⟨(R u118 (R u113 Z2568 113) 118),(R Z7258 u82 82),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,Z3764⟩,⟨⟨Z372,(R (R Z5032 u76 76) u112 112),Z372,Z372⟩,⟨(R u94 (R u86 Z1541 86) 94),Z6454,(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u118 Z2886 118),Z7571,(R u118 Z2886 118),(R u118 Z2886 118)⟩,(R Z4054 u76 76)⟩,⟨⟨(R u94 Z703 94),Z5236,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u38 Z1929 38),Z6822,(R u38 Z1929 38),(R u38 Z1929 38)⟩,(R u94 Z3222 94),Z4350⟩,⟨⟨Z969,(R (R Z5703 u112 112) u124 124),Z969,Z969⟩,⟨Z2329,(R Z7043 u82 82),Z2329,Z2329⟩,Z3465,(R (R Z4714 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4903 u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1369,(R Z6170 u82 82),Z1369,Z1369⟩,⟨Z2645,(R Z7317 u88 88),Z2645,Z2645⟩,Z3861⟩,⟨⟨(R u65 Z441 65),Z5068,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1630 u30 30),Z6580,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u113 Z2955 113),Z7651,(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R (R Z4108 u76 76) u112 112)⟩,⟨⟨(R u79 Z744 79),(R Z5303 u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2025,(R Z6897 u70 70),Z2025,Z2025⟩,(R u127 Z3256 127),Z4458⟩,⟨⟨Z985,(R (R Z5748 u112 112) u124 124),Z985,Z985⟩,⟨(R u38 Z2362 38),Z7097,(R u38 Z2362 38),(R u38 Z2362 38)⟩,Z3563,(R Z4746 u76 76)⟩⟩,⟨⟨⟨Z194,(R Z4926 u76 76),Z194,Z194⟩,⟨(R u26 Z1398 26),(R Z6220 u82 82),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z7380,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3903⟩,⟨⟨(R u79 Z555 79),Z5126,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1765,(R Z6719 u70 70),Z1765,Z1765⟩,⟨(R (R Z3068 u107 107) u124 124),Z7763,(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩,Z4146⟩,⟨⟨(R u15 Z763 15),(R Z5452 u124 124),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u100 Z2063 100),(R Z6929 u70 70),(R u100 Z2063 100),(R u100 Z2063 100)⟩,(R u63 Z3274 63),(R Z4530 u107 107)⟩,⟨⟨(R Z1046 u22 22),(R Z5870 u112 112),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2475 u44 44),(R Z7178 u82 82),(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3617,Z4769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4836 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1205 u22 22),(R (R Z6036 u70 70) u82 82),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u113 Z2535 113),(R Z7224 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3724⟩,⟨⟨(R u79 Z341 79),(R Z4994 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1467,(R Z6354 u88 88),Z1467,Z1467⟩,⟨(R u127 Z2846 127),(R Z7524 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z4030⟩,⟨⟨(R u79 Z657 79),(R Z5187 u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u100 Z1867 100),Z6776,(R u100 Z1867 100),(R u100 Z1867 100)⟩,Z3175,Z4210⟩,⟨⟨Z940,(R Z5606 u124 124),Z940,Z940⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z7000 u70 70),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,Z3433,(R Z4676 u107 107)⟩⟩,⟨⟨⟨Z88,(R Z4881 u124 124),Z88,Z88⟩,⟨(R u26 Z1296 26),Z6108,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u49 Z2596 49),(R Z7269 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3774⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R Z5050 u76 76),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6492,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u118 Z2899 118),Z7601,(R u118 Z2899 118),(R u118 Z2899 118)⟩,(R Z4070 u76 76)⟩,⟨⟨(R u94 Z716 94),(R Z5254 u112 112),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u38 Z1937 38),Z6840,(R u38 Z1937 38),(R u38 Z1937 38)⟩,(R u63 Z3237 63),Z4360⟩,⟨⟨Z973,(R Z5707 u124 124),Z973,Z973⟩,⟨Z2342,(R Z7052 u82 82),Z2342,Z2342⟩,Z3491,(R Z4722 u124 124)⟩⟩,⟨⟨⟨Z152,(R Z4909 u76 76),Z152,Z152⟩,⟨Z1376,(R (R Z6180 u82 82) u88 88),Z1376,Z1376⟩,⟨Z2658,Z7331,Z2658,Z2658⟩,Z3868⟩,⟨⟨(R u26 Z471 26),Z5072,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R Z1657 u88 88),Z6604,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2965,Z7660,Z2965,Z2965⟩,(R Z4117 u76 76)⟩,⟨⟨(R u79 Z748 79),(R Z5309 u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2030,(R (R Z6904 u70 70) u82 82),Z2030,Z2030⟩,(R u127 Z3262 127),Z4472⟩,⟨⟨Z989,(R Z5752 u124 124),Z989,Z989⟩,⟨(R u106 Z2380 106),Z7111,(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3575,(R Z4750 u76 76)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4936 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u26 Z1406 26),(R Z6236 u85 85),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u118 (R u86 Z2783 86) 118),(R Z7424 u85 85),(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩,(R Z3976 u76 76)⟩,⟨⟨Z586,(R Z5142 u107 107),Z586,Z586⟩,⟨(R u100 Z1798 100),(R Z6730 u70 70),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R Z3096 u44 44),Z7772,(R Z3096 u44 44),(R Z3096 u44 44)⟩,(R Z4166 u107 107)⟩,⟨⟨(R u15 Z767 15),Z5461,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2083,(R (R Z6949 u70 70) u88 88),Z2083,Z2083⟩,(R (R Z3316 u112 112) u124 124),(R Z4538 u112 112)⟩,⟨⟨(R (R Z1176 u85 85) u88 88),Z5890,(R (R Z1176 u85 85) u88 88),(R (R Z1176 u85 85) u88 88)⟩,⟨(R Z2479 u44 44),(R Z7185 u82 82),(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3632,(R Z4778 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4783,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1187,Z5968,Z1187,Z1187⟩,⟨(R u49 Z2524 49),(R (R Z7205 u82 82) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3642⟩,⟨⟨Z300,(R Z4961 u76 76),Z300,Z300⟩,⟨Z1411,Z6256,Z1411,Z1411⟩,⟨(R u118 (R Z2800 u102 102) 118),(R Z7491 u88 88),(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩,Z3992⟩,⟨⟨(R Z591 u44 44),(R Z5166 u107 107),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u100 Z1851 100),(R Z6748 u82 82),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u63 Z3136 63),Z7829,(R u63 Z3136 63),(R u63 Z3136 63)⟩,(R Z4174 u112 112)⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R Z5495 u107 107) u112 112),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u106 Z2119 106),(R (R Z6958 u70 70) u88 88),(R u106 Z2119 106),(R u106 Z2119 106)⟩,Z3325,(R Z4546 u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4847 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1273,(R Z6068 u70 70),Z1273,Z1273⟩,⟨Z2541,(R Z7235 u82 82),Z2541,Z2541⟩,Z3756⟩,⟨⟨Z353,(R Z5001 u76 76),Z353,Z353⟩,⟨(R u94 (R u86 Z1528 86) 94),(R Z6400 u88 88),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨Z2855,(R Z7539 u88 88),Z2855,Z2855⟩,Z4040⟩,⟨⟨Z689,(R Z5192 u124 124),Z689,Z689⟩,⟨(R Z1919 u102 102),(R Z6802 u88 88),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R (R Z3201 u30 30) u54 54),Z4250⟩,⟨⟨Z952,(R (R Z5648 u112 112) u124 124),Z952,Z952⟩,⟨(R Z2212 u44 44),(R Z7021 u70 70),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3451,(R Z4692 u107 107)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4894 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u26 Z1304 26),Z6132,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u113 Z2622 113),(R Z7279 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3830⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R Z5055 u76 76),(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6546,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2929 49),Z7629,(R u49 Z2929 49),(R u49 Z2929 49)⟩,(R Z4080 u76 76)⟩,⟨⟨(R u15 Z731 15),Z5265,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1978,Z6878,Z1978,Z1978⟩,(R u127 Z3248 127),Z4426⟩,⟨⟨Z978,(R (R Z5739 u107 107) u112 112),Z978,Z978⟩,⟨Z2348,(R Z7083 u88 88),Z2348,Z2348⟩,Z3501,(R Z4733 u76 76)⟩⟩,⟨⟨⟨(R Z167 u36 36),(R (R Z4917 u76 76) u112 112),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1390,(R Z6194 u82 82),Z1390,Z1390⟩,⟨(R u100 Z2683 100),Z7342,(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3878⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z5097,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6638,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u106 Z3008 106),Z7682,(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z4122⟩,⟨⟨(R u79 Z755 79),(R Z5437 u107 107),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2039,(R (R Z6913 u70 70) u82 82),Z2039,Z2039⟩,(R u63 Z3267 63),Z4502⟩,⟨⟨Z1016,(R Z5837 u124 124),Z1016,Z1016⟩,⟨Z2401,Z7145,Z2401,Z2401⟩,Z3593,Z4757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4809 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1191,Z5990,Z1191,Z1191⟩,⟨(R u113 Z2528 113),(R (R Z7212 u82 82) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3680⟩,⟨⟨(R u15 Z318 15),(R Z4965 u76 76),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1425,Z6272,Z1425,Z1425⟩,⟨(R u63 Z2814 63),(R Z7502 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z4004⟩,⟨⟨(R u15 Z633 15),(R Z5178 u107 107),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u100 Z1856 100),(R Z6757 u82 82),(R u100 Z1856 100),(R u100 Z1856 100)⟩,(R u127 Z3152 127),(R Z4182 u124 124)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5504 u112 112) u124 124),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z6974 u70 70),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,Z3359,(R Z4628 u107 107)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4855 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1283 u90 90),(R Z6080 u70 70),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u49 Z2549 49),(R Z7253 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3761⟩,⟨⟨Z366,(R Z5009 u76 76),Z366,Z366⟩,⟨(R u94 (R u86 Z1535 86) 94),Z6438,(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R Z2880 u54 54),(R Z7551 u88 88),(R Z2880 u54 54),(R Z2880 u54 54)⟩,Z4048⟩,⟨⟨(R Z695 u30 30),Z5219,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u38 Z1925 38),Z6817,(R u38 Z1925 38),(R u38 Z1925 38)⟩,(R u118 Z3214 118),Z4328⟩,⟨⟨Z965,Z5660,Z965,Z965⟩,⟨Z2302,(R (R Z7039 u82 82) u88 88),Z2302,Z2302⟩,Z3458,(R Z4704 u124 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4900 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1362,Z6148,Z1362,Z1362⟩,⟨(R u113 Z2634 113),(R Z7310 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3858⟩,⟨⟨(R u65 Z434 65),Z5062,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1627 u30 30),Z6566,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u113 Z2947 113),Z7645,(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R (R Z4100 u76 76) u107 107)⟩,⟨⟨(R u15 Z741 15),Z5289,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2007,(R Z6889 u70 70),Z2007,Z2007⟩,(R u127 Z3252 127),(R Z4448 u107 107)⟩,⟨⟨Z982,(R Z5745 u124 124),Z982,Z982⟩,⟨(R u38 Z2356 38),(R Z7091 u88 88),(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3536,(R Z4739 u76 76)⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z4922 u76 76),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u26 Z1395 26),(R Z6208 u82 82),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u49 Z2717 49),Z7363,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3882⟩,⟨⟨(R u15 Z519 15),Z5101,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6713 u70 70),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z3037 63),Z7750,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4140⟩,⟨⟨(R u15 Z760 15),Z5442,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z2046 38),(R Z6920 u70 70),(R u38 Z2046 38),(R u38 Z2046 38)⟩,(R u63 Z3271 63),Z4512⟩,⟨⟨(R Z1021 u88 88),(R (R Z5864 u112 112) u124 124),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7171,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3614,Z4765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4827,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1201,Z6028,Z1201,Z1201⟩,⟨(R u113 Z2532 113),(R Z7218 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3697⟩,⟨⟨(R u79 Z334 79),(R Z4988 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R Z6310 u85 85),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨(R u127 Z2837 127),(R Z7511 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z4020⟩,⟨⟨(R u79 Z646 79),Z5184,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u108 (R u100 Z1861 100) 108),(R Z6765 u88 88),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,(R u127 Z3164 127),Z4194⟩,⟨⟨(R Z887 u22 22),(R Z5508 u124 124),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u108 (R u106 Z2174 106) 108),(R Z6993 u70 70),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,Z3399,(R Z4642 u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4878,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u26 Z1290 26),(R Z6102 u82 82),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z7264 u82 82),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,Z3765⟩,⟨⟨Z375,(R Z5033 u76 76),Z375,Z375⟩,⟨(R u94 Z1542 94),Z6460,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u118 Z2888 118),Z7590,(R u118 Z2888 118),(R u118 Z2888 118)⟩,(R Z4056 u76 76)⟩,⟨⟨(R u94 Z707 94),(R Z5243 u112 112),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u38 Z1931 38),Z6825,(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R u118 (R u94 Z3223 94) 118),(R Z4354 u112 112)⟩,⟨⟨Z970,(R Z5704 u112 112),Z970,Z970⟩,⟨Z2330,(R Z7044 u82 82),Z2330,Z2330⟩,Z3467,(R (R Z4716 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4904 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1370,(R Z6172 u82 82),Z1370,Z1370⟩,⟨Z2647,(R Z7319 u88 88),Z2647,Z2647⟩,Z3863⟩,⟨⟨(R u65 Z452 65),(R Z5069 u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1631,Z6588,Z1631,Z1631⟩,⟨(R u113 Z2956 113),Z7656,(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4110 u76 76)⟩,⟨⟨(R u79 Z745 79),Z5306,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2027,(R Z6900 u70 70),Z2027,Z2027⟩,(R u127 Z3257 127),(R Z4462 u124 124)⟩,⟨⟨Z986,(R Z5749 u112 112),Z986,Z986⟩,⟨(R u38 Z2363 38),Z7098,(R u38 Z2363 38),(R u38 Z2363 38)⟩,Z3566,(R (R Z4747 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4933 u76 76) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1400,(R Z6222 u82 82),Z1400,Z1400⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z7411 u85 85),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,(R Z3950 u107 107)⟩,⟨⟨(R (R Z562 u76 76) u107 107),Z5135,(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨(R Z1788 u36 36),(R Z6721 u70 70),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z3086,Z7765,Z3086,Z3086⟩,Z4148⟩,⟨⟨(R u15 Z764 15),Z5453,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2066,(R (R Z6934 u70 70) u85 85),Z2066,Z2066⟩,(R u127 Z3292 127),Z4534⟩,⟨⟨Z1129,(R (R Z5871 u112 112) u124 124),Z1129,Z1129⟩,⟨(R Z2476 u44 44),(R Z7180 u82 82),(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3618,Z4772⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4837,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1206 u22 22),(R Z6040 u70 70),(R Z1206 u22 22),(R Z1206 u22 22)⟩,⟨(R u113 Z2536 113),(R Z7226 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3733⟩,⟨⟨(R u79 Z343 79),(R Z4997 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1469 u30 30),(R Z6356 u88 88),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u127 Z2847 127),(R Z7527 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z4032⟩,⟨⟨(R u79 Z659 79),(R (R Z5188 u112 112) u124 124),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1871,(R Z6781 u85 85),Z1871,Z1871⟩,Z3177,Z4224⟩,⟨⟨Z941,(R (R Z5639 u107 107) u112 112),Z941,Z941⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z7009 u70 70),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,Z3434,(R (R Z4678 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4882,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u26 Z1297 26),Z6118,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u49 Z2597 49),(R Z7272 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3793⟩,⟨⟨(R Z401 u70 70),(R (R Z5051 u76 76) u112 112),(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6534,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2910 u88 88),Z7604,(R Z2910 u88 88),(R Z2910 u88 88)⟩,(R Z4072 u76 76)⟩,⟨⟨(R Z719 u70 70),Z5255,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u38 Z1939 38),Z6844,(R u38 Z1939 38),(R u38 Z1939 38)⟩,(R u63 Z3238 63),(R Z4362 u124 124)⟩,⟨⟨Z974,(R Z5728 u112 112),Z974,Z974⟩,⟨Z2343,Z7061,Z2343,Z2343⟩,Z3495,(R Z4724 u124 124)⟩⟩,⟨⟨⟨Z158,(R Z4910 u76 76),Z158,Z158⟩,⟨Z1381,(R Z6182 u82 82),Z1381,Z1381⟩,⟨Z2665,Z7333,Z2665,Z2665⟩,Z3873⟩,⟨⟨(R u26 Z473 26),Z5089,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1659,Z6614,Z1659,Z1659⟩,⟨(R u26 Z2969 26),Z7663,(R u26 Z2969 26),(R u26 Z2969 26)⟩,(R Z4118 u76 76)⟩,⟨⟨(R u79 Z749 79),(R Z5310 u124 124),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z2032 38),(R (R Z6905 u70 70) u82 82),(R u38 Z2032 38),(R u38 Z2032 38)⟩,(R u127 Z3263 127),(R Z4492 u107 107)⟩,⟨⟨Z990,(R Z5832 u112 112),Z990,Z990⟩,⟨(R u106 Z2381 106),Z7117,(R u106 Z2381 106),(R u106 Z2381 106)⟩,Z3578,Z4751⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4953 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1407 26),Z6242,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u118 (R u86 Z2788 86) 118),(R Z7431 u85 85),(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩,Z3978⟩,⟨⟨(R Z587 u44 44),(R Z5144 u112 112),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1817 u107 107),(R Z6731 u82 82),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z3097 u44 44),Z7799,(R Z3097 u44 44),(R Z3097 u44 44)⟩,(R Z4168 u107 107)⟩,⟨⟨(R u15 Z768 15),(R Z5462 u124 124),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2107 u42 42),(R (R Z6951 u70 70) u88 88),(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z3317,(R Z4539 u112 112)⟩,⟨⟨(R (R Z1177 u85 85) u88 88),Z5918,(R (R Z1177 u85 85) u88 88),(R (R Z1177 u85 85) u88 88)⟩,⟨(R u49 Z2509 49),(R (R Z7190 u82 82) u85 85),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3633,Z4779⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4800,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1188,(R Z5974 u88 88),Z1188,Z1188⟩,⟨(R u113 Z2525 113),(R (R Z7206 u82 82) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3649⟩,⟨⟨(R u15 Z308 15),(R (R Z4962 u76 76) u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1412,Z6260,Z1412,Z1412⟩,⟨Z2806,(R Z7492 u88 88),Z2806,Z2806⟩,Z3998⟩,⟨⟨Z618,(R Z5168 u112 112),Z618,Z618⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R Z6750 u82 82) u88 88),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,(R u63 Z3138 63),(R Z4175 u112 112)⟩,⟨⟨Z811,(R Z5496 u107 107),Z811,Z811⟩,⟨(R Z2135 u107 107),(R Z6961 u70 70),(R Z2135 u107 107),(R Z2135 u107 107)⟩,Z3351,(R Z4548 u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4851,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1274,(R Z6072 u70 70),Z1274,Z1274⟩,⟨(R u49 Z2543 49),(R Z7237 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3758⟩,⟨⟨Z356,(R Z5004 u76 76),Z356,Z356⟩,⟨(R u94 Z1529 94),Z6410,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2859,(R Z7542 u88 88),Z2859,Z2859⟩,(R Z4042 u124 124)⟩,⟨⟨(R Z692 u30 30),Z5210,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R Z1920 u102 102),(R Z6803 u88 88),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R (R Z3203 u30 30) u54 54),Z4318⟩,⟨⟨Z961,(R Z5649 u112 112),Z961,Z961⟩,⟨(R Z2214 u44 44),(R Z7031 u70 70),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3452,(R Z4694 u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4897,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u26 Z1308 26),Z6136,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u113 Z2624 113),(R Z7291 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3831⟩,⟨⟨(R u1 Z411 1),(R (R Z5056 u76 76) u124 124),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6556,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2932 49),Z7631,(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4090 u76 76)⟩,⟨⟨(R u15 Z734 15),(R Z5266 u124 124),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1989,Z6880,Z1989,Z1989⟩,(R u127 Z3249 127),Z4438⟩,⟨⟨Z979,(R Z5740 u107 107),Z979,Z979⟩,⟨(R u38 Z2350 38),(R Z7085 u88 88),(R u38 Z2350 38),(R u38 Z2350 38)⟩,Z3505,(R Z4734 u76 76)⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4918 u76 76),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1392,(R Z6196 u82 82),Z1392,Z1392⟩,⟨(R u100 Z2692 100),Z7354,(R u100 Z2692 100),(R u100 Z2692 100)⟩,Z3879⟩,⟨⟨Z512,(R Z5098 u112 112),Z512,Z512⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6644,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z3013 u90 90) u124 124),Z7734,(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩,Z4123⟩,⟨⟨(R u79 Z757 79),(R Z5439 u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2040,(R (R Z6914 u70 70) u82 82),Z2040,Z2040⟩,(R u63 Z3268 63),(R Z4506 u124 124)⟩,⟨⟨(R (R Z1017 u82 82) u88 88),(R (R (R Z5858 u107 107) u112 112) u124 124),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7154,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3595,Z4760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4810,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1192,Z5996,Z1192,Z1192⟩,⟨(R u113 Z2529 113),(R (R Z7214 u82 82) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3682⟩,⟨⟨(R u15 Z320 15),(R Z4979 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1441 u76 76) u90 90),Z6280,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u63 Z2815 63),(R Z7505 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z4006⟩,⟨⟨(R u15 Z634 15),(R (R Z5179 u107 107) u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u100 Z1857 100),(R Z6760 u82 82),(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u127 Z3153 127),(R Z4184 u124 124)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5505 u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z6975 u70 70),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,Z3393,(R Z4634 u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4856,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1285 u90 90),(R Z6086 u70 70),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u49 Z2550 49),(R Z7254 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3762⟩,⟨⟨Z369,(R (R Z5010 u76 76) u124 124),Z369,Z369⟩,⟨(R u94 Z1536 94),Z6446,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R Z2883 u54 54),(R Z7561 u88 88),(R Z2883 u54 54),(R Z2883 u54 54)⟩,(R Z4050 u76 76)⟩,⟨⟨(R Z696 u30 30),(R Z5220 u124 124),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u38 Z1926 38),Z6819,(R u38 Z1926 38),(R u38 Z1926 38)⟩,(R u118 (R u94 Z3218 94) 118),(R Z4346 u107 107)⟩,⟨⟨Z966,(R (R Z5694 u107 107) u112 112),Z966,Z966⟩,⟨Z2314,(R Z7040 u82 82),Z2314,Z2314⟩,Z3460,(R Z4710 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4901 u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1364,Z6156,Z1364,Z1364⟩,⟨(R u113 Z2635 113),(R Z7313 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3859⟩,⟨⟨(R u65 Z437 65),Z5065,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1628 u30 30),Z6568,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u113 Z2952 113),Z7648,(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4104 u76 76)⟩,⟨⟨(R u79 Z742 79),(R (R Z5299 u107 107) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2019,(R Z6891 u70 70),Z2019,Z2019⟩,(R u127 Z3253 127),(R Z4454 u112 112)⟩,⟨⟨Z983,Z5746,Z983,Z983⟩,⟨(R u38 Z2357 38),(R Z7094 u88 88),(R u38 Z2357 38),(R u38 Z2357 38)⟩,Z3545,(R Z4740 u76 76)⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z4924 u76 76),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u26 Z1396 26),(R Z6212 u82 82),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u49 Z2719 49),Z7370,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3883⟩,⟨⟨(R u15 Z531 15),(R Z5121 u107 107),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z6714 u70 70) u82 82),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u127 Z3057 127),Z7751,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4142⟩,⟨⟨(R u15 Z761 15),Z5443,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2050,(R Z6922 u70 70),Z2050,Z2050⟩,(R u63 Z3272 63),Z4522⟩,⟨⟨(R (R Z1022 u82 82) u88 88),(R Z5865 u112 112),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7174 u82 82) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3615,(R Z4766 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4834 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1202,(R Z6032 u70 70),Z1202,Z1202⟩,⟨(R u113 Z2533 113),(R Z7220 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3716⟩,⟨⟨(R u79 Z335 79),(R (R Z4989 u76 76) u124 124),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),(R Z6316 u85 85),(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨(R u127 Z2840 127),(R Z7522 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,(R Z4026 u107 107)⟩,⟨⟨(R u79 Z648 79),(R Z5185 u124 124),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u108 (R u100 Z1862 100) 108),Z6767,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,(R u127 Z3165 127),Z4206⟩,⟨⟨Z917,(R Z5592 u107 107),Z917,Z917⟩,⟨(R u108 (R u106 Z2175 106) 108),(R Z6994 u70 70),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,Z3420,(R Z4644 u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4879 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u26 Z1291 26),(R Z6104 u82 82),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z7265 u82 82),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,Z3767⟩,⟨⟨Z377,(R Z5035 u76 76),Z377,Z377⟩,⟨(R u94 (R u86 Z1546 86) 94),Z6466,(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u118 Z2896 118),Z7593,(R u118 Z2896 118),(R u118 Z2896 118)⟩,(R Z4062 u76 76)⟩,⟨⟨(R u94 Z709 94),(R Z5245 u124 124),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u38 Z1933 38),Z6826,(R u38 Z1933 38),(R u38 Z1933 38)⟩,(R u63 Z3232 63),(R Z4356 u112 112)⟩,⟨⟨Z971,(R Z5705 u124 124),Z971,Z971⟩,⟨Z2338,(R Z7046 u82 82),Z2338,Z2338⟩,Z3488,(R Z4718 u112 112)⟩⟩,⟨⟨⟨Z141,(R Z4906 u76 76),Z141,Z141⟩,⟨Z1371,(R (R Z6176 u82 82) u85 85),Z1371,Z1371⟩,⟨Z2652,Z7320,Z2652,Z2652⟩,Z3864⟩,⟨⟨Z455,Z5070,Z455,Z455⟩,⟨(R u94 Z1644 94),Z6600,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u113 Z2958 113),Z7657,(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R (R Z4114 u76 76) u124 124)⟩,⟨⟨(R u79 Z746 79),(R Z5307 u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2028,(R (R Z6901 u70 70) u82 82),Z2028,Z2028⟩,(R u127 Z3260 127),(R Z4464 u124 124)⟩,⟨⟨Z987,(R Z5750 u124 124),Z987,Z987⟩,⟨Z2364,Z7100,Z2364,Z2364⟩,Z3572,(R Z4748 u76 76)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4934 u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1404,(R Z6230 u82 82),Z1404,Z1404⟩,⟨(R u113 Z2738 113),(R Z7416 u85 85),(R u113 Z2738 113),(R u113 Z2738 113)⟩,(R Z3959 u112 112)⟩,⟨⟨Z567,Z5137,Z567,Z567⟩,⟨(R Z1789 u36 36),(R Z6723 u70 70),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z3094 u44 44),Z7767,(R Z3094 u44 44),(R Z3094 u44 44)⟩,Z4158⟩,⟨⟨(R u15 Z765 15),(R Z5458 u107 107),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u100 Z2075 100),(R (R Z6946 u70 70) u88 88),(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R u127 Z3294 127),Z4536⟩,⟨⟨Z1130,(R Z5872 u124 124),Z1130,Z1130⟩,⟨(R Z2477 u44 44),(R Z7181 u82 82),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3619,Z4773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4838,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1208 u22 22),(R (R Z6048 u70 70) u88 88),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨(R u113 Z2537 113),(R Z7228 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3735⟩,⟨⟨(R u79 Z344 79),(R (R Z4998 u76 76) u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1470 u30 30),(R Z6370 u88 88),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u127 Z2849 127),(R Z7528 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,(R Z4034 u112 112)⟩,⟨⟨(R u79 Z660 79),(R Z5189 u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u38 Z1873 38),(R Z6793 u88 88),(R u38 Z1873 38),(R u38 Z1873 38)⟩,(R Z3198 u54 54),(R Z4232 u107 107)⟩,⟨⟨Z948,(R (R Z5641 u107 107) u124 124),Z948,Z948⟩,⟨(R u106 Z2180 106),(R Z7012 u70 70),(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3436,(R (R Z4680 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4890 u107 107) u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u26 Z1298 26),Z6120,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u49 Z2598 49),(R Z7274 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3794⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R (R (R Z5052 u76 76) u112 112) u124 124),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6536,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2912,Z7608,Z2912,Z2912⟩,(R Z4074 u76 76)⟩,⟨⟨(R u15 Z726 15),(R Z5256 u124 124),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u38 Z1942 38),Z6847,(R u38 Z1942 38),(R u38 Z1942 38)⟩,(R u63 Z3239 63),(R Z4364 u124 124)⟩,⟨⟨Z975,Z5729,Z975,Z975⟩,⟨Z2344,Z7067,Z2344,Z2344⟩,Z3496,Z4726⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4913 u76 76),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1382,(R Z6184 u82 82),Z1382,Z1382⟩,⟨(R Z2670 u36 36),Z7334,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3874⟩,⟨⟨(R Z481 u42 42),Z5090,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6616,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u26 Z2978 26),Z7669,(R u26 Z2978 26),(R u26 Z2978 26)⟩,(R Z4119 u76 76)⟩,⟨⟨(R u79 Z750 79),Z5311,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z2033 38),(R (R Z6907 u70 70) u82 82),(R u38 Z2033 38),(R u38 Z2033 38)⟩,Z3264,Z4496⟩,⟨⟨Z1004,(R (R Z5833 u112 112) u124 124),Z1004,Z1004⟩,⟨Z2384,Z7130,Z2384,Z2384⟩,Z3579,Z4753⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4954 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u26 Z1408 26),Z6244,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u118 (R u86 Z2792 86) 118),(R Z7433 u85 85),(R u118 (R u86 Z2792 86) 118),(R u118 (R u86 Z2792 86) 118)⟩,Z3980⟩,⟨⟨(R Z588 u44 44),Z5145,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u100 Z1845 100),Z6735,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z3124,Z7800,Z3124,Z3124⟩,Z4170⟩,⟨⟨(R u79 Z786 79),Z5463,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2108 u42 42),(R (R Z6952 u70 70) u88 88),(R Z2108 u42 42),(R Z2108 u42 42)⟩,Z3318,(R Z4540 u112 112)⟩,⟨⟨(R (R Z1179 u85 85) u88 88),Z5960,(R (R Z1179 u85 85) u88 88),(R (R Z1179 u85 85) u88 88)⟩,⟨(R u49 Z2515 49),(R (R Z7195 u82 82) u85 85),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3635,(R Z4780 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4802,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1189,Z5978,Z1189,Z1189⟩,⟨(R u113 Z2526 113),(R (R Z7208 u82 82) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3651⟩,⟨⟨(R u15 Z309 15),(R Z4963 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1413,Z6264,Z1413,Z1413⟩,⟨(R u63 Z2808 63),(R Z7494 u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z4000⟩,⟨⟨(R u15 Z621 15),(R Z5170 u124 124),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z6751 u82 82),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,(R u63 Z3140 63),(R Z4176 u112 112)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5499 u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u108 (R u106 Z2163 106) 108),(R Z6970 u70 70),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,Z3352,Z4550⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4853 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1277,(R Z6074 u70 70),Z1277,Z1277⟩,⟨(R u49 Z2544 49),(R Z7249 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3759⟩,⟨⟨Z359,(R Z5007 u76 76),Z359,Z359⟩,⟨(R u94 Z1530 94),Z6412,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2877,(R Z7548 u88 88),Z2877,Z2877⟩,(R Z4044 u124 124)⟩,⟨⟨Z693,Z5211,Z693,Z693⟩,⟨(R Z1922 u102 102),(R Z6805 u88 88),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u118 Z3208 118),Z4322⟩,⟨⟨Z963,(R Z5650 u124 124),Z963,Z963⟩,⟨Z2295,(R Z7033 u70 70),Z2295,Z2295⟩,Z3454,(R Z4696 u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4898 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u26 Z1311 26) u30 30),Z6140,(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,⟨(R u113 Z2632 113),(R Z7307 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3832⟩,⟨⟨(R u1 Z415 1),Z5058,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6558,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2940 113),Z7643,(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z4092 u76 76)⟩,⟨⟨(R u15 Z735 15),Z5267,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2001,(R (R Z6884 u70 70) u82 82),Z2001,Z2001⟩,(R u127 Z3250 127),Z4440⟩,⟨⟨Z980,(R Z5742 u107 107),Z980,Z980⟩,⟨Z2351,(R Z7087 u88 88),Z2351,Z2351⟩,Z3519,(R Z4736 u76 76)⟩⟩,⟨⟨⟨(R u100 Z177 100),(R (R Z4919 u76 76) u124 124),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1393,(R Z6200 u82 82),Z1393,Z1393⟩,⟨(R Z2695 u124 124),Z7355,(R Z2695 u124 124),(R Z2695 u124 124)⟩,Z3880⟩,⟨⟨(R u15 Z517 15),Z5099,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6672,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 Z3024 63),Z7741,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4124⟩,⟨⟨Z758,Z5440,Z758,Z758⟩,⟨(R u38 Z2044 38),(R (R Z6916 u70 70) u82 82),(R u38 Z2044 38),(R u38 Z2044 38)⟩,(R u63 Z3269 63),(R Z4508 u124 124)⟩,⟨⟨(R (R Z1018 u82 82) u88 88),(R (R Z5859 u107 107) u112 112),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7155,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3596,Z4763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4811 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1199,Z5998,Z1199,Z1199⟩,⟨(R u113 Z2530 113),(R Z7215 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3684⟩,⟨⟨(R u79 Z328 79),(R Z4980 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1442 u90 90) u124 124),Z6290,(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨(R u63 Z2826 63),(R Z7508 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z4008⟩,⟨⟨Z643,(R (R Z5181 u107 107) u124 124),Z643,Z643⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z6761 u82 82),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,(R u127 Z3162 127),Z4186⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5506 u124 124),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u106 Z2172 106),(R Z6978 u70 70),(R u106 Z2172 106),(R u106 Z2172 106)⟩,Z3395,(R Z4636 u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4857 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1286 u90 90),(R Z6088 u70 70),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u49 Z2551 49),(R Z7256 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3763⟩,⟨⟨Z370,(R Z5011 u76 76),Z370,Z370⟩,⟨(R u94 (R u86 Z1540 86) 94),Z6448,(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨Z2884,(R Z7563 u88 88),Z2884,Z2884⟩,(R Z4052 u76 76)⟩,⟨⟨(R Z697 u30 30),Z5221,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u38 Z1928 38),Z6820,(R u38 Z1928 38),(R u38 Z1928 38)⟩,(R u118 (R u94 Z3221 94) 118),(R Z4348 u107 107)⟩,⟨⟨Z967,(R Z5702 u112 112),Z967,Z967⟩,⟨Z2319,(R Z7041 u82 82),Z2319,Z2319⟩,Z3463,(R Z4712 u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4902,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1366,Z6168,Z1366,Z1366⟩,⟨(R u113 Z2636 113),(R Z7316 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3860⟩,⟨⟨(R u65 Z440 65),(R Z5067 u107 107),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1629 u30 30),Z6572,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2953 113),Z7649,(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R (R Z4106 u76 76) u112 112)⟩,⟨⟨(R u79 Z743 79),(R Z5302 u107 107),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2024,(R Z6894 u70 70),Z2024,Z2024⟩,(R u127 Z3254 127),(R Z4456 u112 112)⟩,⟨⟨Z984,(R Z5747 u112 112),Z984,Z984⟩,⟨Z2358,Z7095,Z2358,Z2358⟩,Z3547,(R Z4743 u76 76)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4925 u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u26 Z1397 26),(R Z6218 u82 82),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z7374,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3886⟩,⟨⟨(R u79 Z550 79),Z5124,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u106 (R u100 Z1753 100) 106),(R Z6718 u70 70),(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,⟨(R u127 Z3062 127),Z7753,(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4144⟩,⟨⟨(R u15 Z762 15),(R Z5450 u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u100 Z2062 100),(R Z6925 u70 70),(R u100 Z2062 100),(R u100 Z2062 100)⟩,(R u63 Z3273 63),Z4524⟩,⟨⟨Z1039,(R (R Z5869 u112 112) u124 124),Z1039,Z1039⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7176 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3616,Z4767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4835,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1204 u22 22),(R (R Z6034 u70 70) u82 82),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R u113 Z2534 113),(R Z7223 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3719⟩,⟨⟨(R u79 Z340 79),(R Z4990 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1447,(R Z6352 u88 88),Z1447,Z1447⟩,⟨(R u127 Z2841 127),(R Z7523 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,(R Z4028 u107 107)⟩,⟨⟨(R u79 Z656 79),Z5186,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z6775,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,(R u127 Z3166 127),Z4208⟩,⟨⟨Z939,Z5605,Z939,Z939⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z6997 u70 70),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,Z3432,Z4648⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z4880,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨(R u26 Z1292 26),Z6106,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2594,(R Z7268 u82 82),Z2594,Z2594⟩,Z3773⟩,⟨⟨Z378,(R (R Z5047 u76 76) u112 112),Z378,Z378⟩,⟨(R u94 (R Z1549 u90 90) 94),Z6482,(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u118 Z2897 118),Z7596,(R u118 Z2897 118),(R u118 Z2897 118)⟩,(R Z4064 u76 76)⟩,⟨⟨(R u94 Z713 94),Z5247,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u38 Z1935 38),Z6828,(R u38 Z1935 38),(R u38 Z1935 38)⟩,(R u63 Z3233 63),Z4358⟩,⟨⟨Z972,Z5706,Z972,Z972⟩,⟨Z2339,(R Z7050 u82 82),Z2339,Z2339⟩,Z3489,(R Z4720 u112 112)⟩⟩,⟨⟨⟨Z146,(R Z4908 u76 76),Z146,Z146⟩,⟨Z1375,(R (R Z6178 u82 82) u88 88),Z1375,Z1375⟩,⟨Z2656,Z7325,Z2656,Z2656⟩,Z3866⟩,⟨⟨Z459,(R Z5071 u124 124),Z459,Z459⟩,⟨(R u94 Z1645 94),Z6602,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨Z2961,Z7659,Z2961,Z2961⟩,(R (R Z4116 u76 76) u124 124)⟩,⟨⟨(R u79 Z747 79),(R (R Z5308 u112 112) u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2029,(R (R (R Z6903 u70 70) u82 82) u88 88),Z2029,Z2029⟩,(R u127 Z3261 127),Z4470⟩,⟨⟨Z988,Z5751,Z988,Z988⟩,⟨(R u38 Z2368 38),Z7104,(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3574,(R (R Z4749 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z4935 u76 76) u124 124),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u26 Z1405 26),(R Z6232 u82 82),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u113 Z2743 113),(R Z7422 u85 85),(R u113 Z2743 113),(R u113 Z2743 113)⟩,(R Z3974 u76 76)⟩,⟨⟨Z576,Z5140,Z576,Z576⟩,⟨(R u100 Z1797 100),(R Z6727 u70 70),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z3095 u44 44),Z7769,(R Z3095 u44 44),(R Z3095 u44 44)⟩,Z4160⟩,⟨⟨(R u15 Z766 15),(R Z5460 u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z2080 u102 102) u112 112),(R (R Z6947 u70 70) u88 88),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,(R u127 Z3299 127),(R Z4537 u112 112)⟩,⟨⟨Z1154,(R Z5886 u82 82),Z1154,Z1154⟩,⟨Z2478,(R Z7184 u82 82),Z2478,Z2478⟩,Z3620,Z4776⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4845 u112 112),Z35,Z35⟩,⟨Z1235,(R Z6062 u70 70),Z1235,Z1235⟩,⟨(R u113 Z2538 113),(R Z7229 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3738⟩,⟨⟨(R u79 Z346 79),(R Z4999 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u94 Z1480 94),(R Z6372 u88 88),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u127 Z2850 127),(R Z7530 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,(R Z4036 u112 112)⟩,⟨⟨Z669,(R Z5190 u124 124),Z669,Z669⟩,⟨Z1885,(R Z6794 u88 88),Z1885,Z1885⟩,(R (R Z3199 u30 30) u54 54),(R Z4246 u124 124)⟩,⟨⟨Z950,(R Z5642 u107 107),Z950,Z950⟩,⟨(R u106 Z2187 106),(R Z7018 u70 70),(R u106 Z2187 106),(R u106 Z2187 106)⟩,Z3437,(R Z4682 u107 107)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4891 u107 107),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u26 Z1302 26),Z6124,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u49 Z2610 49),(R Z7275 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3799⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R (R Z5053 u76 76) u112 112),(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6540,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2920 49),Z7611,(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R Z4076 u76 76)⟩,⟨⟨(R u15 Z727 15),Z5260,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R u38 Z1948 38) u54 54),Z6859,(R (R u38 Z1948 38) u54 54),(R (R u38 Z1948 38) u54 54)⟩,(R u63 Z3242 63),Z4366⟩,⟨⟨Z976,(R Z5730 u124 124),Z976,Z976⟩,⟨Z2345,(R Z7075 u85 85),Z2345,Z2345⟩,Z3498,(R Z4730 u124 124)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4915 u76 76) u107 107),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1388,(R Z6186 u82 82),Z1388,Z1388⟩,⟨(R Z2671 u36 36),Z7336,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3875⟩,⟨⟨(R u106 Z492 106),Z5091,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6618,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u26 Z2980 26),Z7670,(R u26 Z2980 26),(R u26 Z2980 26)⟩,(R Z4120 u76 76)⟩,⟨⟨(R u79 Z751 79),(R Z5312 u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z2034 38),(R (R Z6909 u70 70) u82 82),(R u38 Z2034 38),(R u38 Z2034 38)⟩,(R u63 Z3265 63),(R Z4498 u112 112)⟩,⟨⟨Z1005,(R Z5834 u112 112),Z1005,Z1005⟩,⟨(R u106 Z2393 106),Z7136,(R u106 Z2393 106),(R u106 Z2393 106)⟩,Z3589,Z4755⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),(R Z4955 u76 76),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R u26 Z1409 26),Z6246,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u118 (R u86 Z2794 86) 118),(R Z7446 u85 85),(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩,Z3982⟩,⟨⟨(R Z589 u44 44),(R Z5146 u124 124),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6744,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u63 Z3127 63),Z7802,(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4172⟩,⟨⟨(R u79 Z787 79),(R Z5484 u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u106 Z2115 106),(R (R Z6955 u70 70) u88 88),(R u106 Z2115 106),(R u106 Z2115 106)⟩,Z3320,Z4542⟩,⟨⟨(R Z1180 u88 88),(R Z5962 u82 82),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u49 Z2516 49),(R (R Z7202 u82 82) u88 88),(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3639,Z4781⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19278 ok19278)
