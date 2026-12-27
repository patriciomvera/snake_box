import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s26079 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277173) (lf 57349) (lf 57349)) (node (lf 855771900466610318) (lf 6862999537914772619308) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1908935) (lf 1044950569250971730) (lf 1908935) (lf 1908935)) (node (lf 66528305913909) (lf 1098979471933440056) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 11342520455) (lf 79172890460176) (lf 11342520455) (lf 11342520455)) (node (lf 90068884532266470469812234) (lf 9297996782744185028662) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 104576584825608357357895706) (lf 7748299120674179547148) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1153060609606975724)) (node (node (lf 44531361898505) (lf 94563637493784) (lf 44531361898505) (lf 44531361898505)) (node (lf 64325255864341) (lf 1135020364117229646) (lf 64325255864341) (lf 64325255864341)) (node (lf 7047274567) (lf 9002839851673342902292) (lf 7047274567) (lf 7047274567)) (lf 3326229)) (node (node (lf 10330428900450345598984) (lf 6863008536317934354460) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 855786745484361882) (lf 12348547128) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 9298240007368016167084) (lf 111063023042616) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3195205))) (node (node (node (lf 1597575) (lf 3506557) (lf 1597575) (lf 1597575)) (node (lf 12148088965) (lf 94566053576748) (lf 12148088965) (lf 12148088965)) (node (lf 1053962173196812426) (lf 6272559592575707807752) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8121147447) (lf 1062957271447371844) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403029131) (lf 810727103535677456) (lf 10403029131) (lf 10403029131)) (node (lf 59926403964941) (lf 1135009369000771642) (lf 59926403964941) (lf 59926403964941)) (node (lf 68725718556701) (lf 127552744914956) (lf 68725718556701) (lf 68725718556701)) (lf 2105591)) (node (node (lf 1812111379) (lf 100059853537304) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730989123407855638) (lf 860288693024784392) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66527500754985) (lf 9002956945263654748180) (lf 66527500754985) (lf 66527500754985)) (lf 3211559)) (node (node (lf 14698373275) (lf 10469670940) (lf 14698373275) (lf 14698373275)) (node (lf 35738221977629) (lf 15839256684) (lf 35738221977629) (lf 35738221977629)) (node (lf 16175194287) (lf 108864805060676) (lf 16175194287) (lf 16175194287)) (lf 3178833))) (node (node (node (lf 10000375941) (lf 107213658980392) (lf 10000375941) (lf 10000375941)) (node (lf 96218610196615) (lf 95663149285422) (lf 96218610196615) (lf 96218610196615)) (node (lf 1513271052884099088) (lf 101164197019656) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 8255135803) (lf 9003074085033454960744) (lf 8255135803) (lf 8255135803))) (node (node (lf 86321394720907) (lf 119856431841296) (lf 86321394720907) (lf 86321394720907)) (node (lf 855780147877691534) (lf 16107044928) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 876647) (lf 1098955282677628940) (lf 876647) (lf 876647)) (lf 17249050865)) (node (node (lf 29138736029715) (lf 688152) (lf 29138736029715) (lf 29138736029715)) (node (lf 66524279136309) (lf 801717703714160652) (lf 66524279136309) (lf 66524279136309)) (node (lf 7449976939) (lf 828753596270444582) (lf 7449976939) (lf 7449976939)) (lf 3457327)) (node (node (lf 86322065875085) (lf 8043555127638289121320) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564855) (lf 945860937456959544) (lf 1564855) (lf 1564855)) (node (lf 132507192107241) (lf 14764703824) (lf 132507192107241) (lf 132507192107241)) (lf 3440987))) (node (node (node (lf 13355786375) (lf 983107) (lf 13355786375) (lf 13355786375)) (node (lf 1333122668064743462) (lf 12080119860) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 51132995624981) (lf 7748461248061741924360) (lf 51132995624981) (lf 51132995624981)) (lf 68727329235005)) (node (node (lf 5301739535) (lf 1134992876326060056) (lf 5301739535) (lf 5301739535)) (node (lf 133602945163411) (lf 704596) (lf 133602945163411) (lf 133602945163411)) (node (lf 7047258181) (lf 111060607123476) (lf 7047258181) (lf 7047258181)) (lf 3260681)) (node (node (lf 98966516703378) (lf 6641602571436743295004) (lf 98966516703378) (lf 98966516703378)) (node (lf 94298575369917379513745432) (lf 945837291984273428) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 62129722712109) (lf 7748515309948968140842) (lf 62129722712109) (lf 62129722712109)) (lf 3391803)) (node (node (lf 221207) (lf 1080956277062369320) (lf 221207) (lf 221207)) (node (lf 1613893) (lf 990899676537126980) (lf 1613893) (lf 1613893)) (node (lf 16846332147) (lf 7748524321546269409330) (lf 16846332147) (lf 16846332147)) (lf 3178861)))) (node (node (node (node (lf 548869) (lf 3408249) (lf 548869) (lf 548869)) (node (lf 2214797329) (lf 9297969755648862617644) (lf 2214797329) (lf 2214797329)) (node (lf 1613961) (lf 1044956066809110620) (lf 1613961) (lf 1613961)) (node (lf 112434528969722038816768052) (lf 8707908139066776682552) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 756683911430455428) (lf 85771570872336) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 102815948431499) (lf 1080963973643763766) (lf 102815948431499) (lf 102815948431499)) (node (lf 138003542139035) (lf 91268860657676) (lf 138003542139035) (lf 138003542139035)) (lf 1153060609204256988)) (node (node (lf 10035172900632860393480) (lf 810743593928343576) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 134702591025331) (lf 1135039055815114836) (lf 134702591025331) (lf 134702591025331)) (node (lf 16040927463) (lf 882786896194338836) (lf 16040927463) (lf 16040927463)) (lf 3490073)) (node (node (lf 3959660571) (lf 837755296893321244) (lf 3959660571) (lf 3959660571)) (node (lf 9224227823600260169882) (lf 13154115652) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1135039063399366828) (lf 127555697705016) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3342661))) (node (node (node (lf 873778601320824964) (lf 3408255) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 98967590600836) (lf 131952938975276) (lf 98967590600836) (lf 98967590600836)) (node (lf 44535523106831) (lf 7231790284410349322248) (lf 44535523106831) (lf 44535523106831)) (node (lf 135805928259766) (lf 9002956971651933814852) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 13624270987) (lf 100065222246416) (lf 13624270987) (lf 13624270987)) (node (lf 11611234445) (lf 119859250413626) (lf 11611234445) (lf 11611234445)) (node (lf 16980353181) (lf 801717704855011340) (lf 16980353181) (lf 16980353181)) (lf 2056431)) (node (node (lf 5570453523) (lf 100063611633688) (lf 5570453523) (lf 5570453523)) (node (lf 101717107859607) (lf 891787499385962504) (lf 101717107859607) (lf 101717107859607)) (node (lf 13282196222757368004648) (lf 93469628776486) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3457321)) (node (node (lf 18143888187405) (lf 138548935098396) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723839311901) (lf 97860763222066) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040911023) (lf 120959433146436) (lf 16040911023) (lf 16040911023)) (lf 3195219))) (node (node (node (lf 13221666949) (lf 13087752250) (lf 13221666949) (lf 13221666949)) (node (lf 100617059360903) (lf 1080959575597416494) (lf 100617059360903) (lf 100617059360903)) (node (lf 63227757748243) (lf 115457848393736) (lf 63227757748243) (lf 63227757748243)) (lf 16980598971)) (node (node (lf 95117487743109) (lf 1080943082923016208) (lf 95117487743109) (lf 95117487743109)) (node (lf 8781505959233624260750) (lf 113257751363648) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1892581) (lf 93468420816916) (lf 1892581) (lf 1892581)) (lf 3187075)) (node (node (lf 46732801155093) (lf 983064) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339772715033) (lf 909804096918732812) (lf 31339772715033) (lf 31339772715033)) (node (lf 7181262891) (lf 891803991053746214) (lf 7181262891) (lf 7181262891)) (lf 3195187)) (node (node (lf 121506840682645) (lf 783718702192640040) (lf 121506840682645) (lf 121506840682645)) (node (lf 11806492703664705601592) (lf 1062950674377728056) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 132507124990184) (lf 120960372670546) (lf 132507124990184) (lf 132507124990184)) (lf 3514795))) (node (node (node (lf 13355901063) (lf 138551552344148) (lf 13355901063) (lf 13355901063)) (node (lf 15637749927) (lf 1135006070465888308) (lf 15637749927) (lf 15637749927)) (node (lf 64327672045637) (lf 1062924286098374664) (lf 64327672045637) (lf 64327672045637)) (lf 114852675792889672658288700)) (node (node (lf 9731956875) (lf 92363272028184) (lf 9731956875) (lf 9731956875)) (node (lf 1089971177462849682) (lf 16912449620) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 15906709733) (lf 127553281785876) (lf 15906709733) (lf 15906709733)) (lf 3244301)) (node (node (lf 1237015) (lf 774704903586414620) (lf 1237015) (lf 1237015)) (node (lf 12416630964) (lf 1062930883168428052) (lf 12416630964) (lf 12416630964)) (node (lf 13429734148749317144620) (lf 101167015591986) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3178813)) (node (node (lf 188431) (lf 11274993704) (lf 188431) (lf 188431)) (node (lf 11953940565910645915652) (lf 1062957271447494724) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577880243) (lf 990889780731052082) (lf 16577880243) (lf 16577880243)) (lf 3342701)))) (node (node (node (node (lf 548875) (lf 3539321) (lf 548875) (lf 548875)) (node (lf 1319069) (lf 837764092986343468) (lf 1319069) (lf 1319069)) (node (lf 12175328519692063694914) (lf 1099005865245966440) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 139104664461493) (lf 1062964968028782652) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 2885787659) (lf 92368640737296) (lf 2885787659) (lf 2885787659)) (node (lf 837765199746654346) (lf 12214796342) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 990912328639266970) (lf 7231889365801174908940) (lf 990912328639266970) (lf 990912328639266970)) (lf 1056863)) (node (node (lf 88520417976457) (lf 11677319192) (lf 88520417976457) (lf 88520417976457)) (node (lf 12416622741) (lf 1135039055815180400) (lf 12416622741) (lf 12416622741)) (node (lf 16040911047) (lf 8707745989688981749780) (lf 16040911047) (lf 16040911047)) (lf 3490077)) (node (node (lf 10537361555) (lf 837755300651417628) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311931) (lf 655423) (lf 68723839311931) (lf 68723839311931)) (node (lf 7584211023) (lf 13288128572) (lf 7584211023) (lf 7584211023)) (lf 3260743))) (node (node (node (lf 4630585349) (lf 13087408144) (lf 4630585349) (lf 4630585349)) (node (lf 125356406571140) (lf 1080958476085805100) (lf 125356406571140) (lf 125356406571140)) (node (lf 130855776895174) (lf 9002677715489687502856) (lf 130855776895174) (lf 130855776895174)) (node (lf 113643749955258445950943288) (lf 8707908145663846449220) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 7453250302387237781643) (lf 8855274904083629555728) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 129753983303820) (lf 1135009369000935482) (lf 129753983303820) (lf 129753983303820)) (node (lf 778319) (lf 7305793435686459179020) (lf 778319) (lf 778319)) (lf 1153058960071049406)) (node (node (lf 14161191059) (lf 1135009369000722456) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 1044909887320743944) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 132506789404841) (lf 107763280150566) (lf 132506789404841) (lf 132506789404841)) (lf 3260715)) (node (node (lf 51131384569877) (lf 981870486714236956) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570745373) (lf 909832140035276850) (lf 68723570745373) (lf 68723570745373)) (node (lf 62129856946281) (lf 13288210502) (lf 62129856946281) (lf 62129856946281)) (lf 3359063))) (node (node (node (lf 1543577607) (lf 13086933056) (lf 1543577607) (lf 1543577607)) (node (lf 1035923583082487942) (lf 819754093865517108) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 133605361344659) (lf 801715504489578504) (lf 133605361344659) (lf 133605361344659)) (lf 16846250171)) (node (node (lf 774698310208405636) (lf 810733698323546136) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 92487031301390908245950482) (lf 119852807929920) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1925351) (lf 7748398204264028389396) (lf 1925351) (lf 1925351)) (lf 3260675)) (node (node (lf 83418980840616371656237074) (lf 131948912214040) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 35737953542169) (lf 765693306889125908) (lf 35737953542169) (lf 35737953542169)) (node (lf 15906726059) (lf 108863060230186) (lf 15906726059) (lf 15906726059)) (lf 3326259)) (node (node (lf 990879889489084564) (lf 810740297540993064) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 565315) (lf 127556167467068) (lf 565315) (lf 565315)) (node (lf 1990771) (lf 129757136912476) (lf 1990771) (lf 1990771)) (lf 3260771))) (node (node (node (lf 22541666164743) (lf 756683904919994384) (lf 22541666164743) (lf 22541666164743)) (node (lf 15637881001) (lf 131953475846196) (lf 15637881001) (lf 15637881001)) (node (lf 12544308438262509879316) (lf 8707745983091911983112) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 139105067245805)) (node (node (lf 11745222795) (lf 92367030124568) (lf 11745222795) (lf 11745222795)) (node (lf 33538930286643) (lf 16912449622) (lf 33538930286643) (lf 33538930286643)) (node (lf 15906676933) (lf 7305712375291212873748) (lf 15906676933) (lf 15906676933)) (lf 3440913)) (node (node (lf 12282159251) (lf 6715425576528734748700) (lf 12282159251) (lf 12282159251)) (node (lf 1531963) (lf 860285396771553322) (lf 1531963) (lf 1531963)) (node (lf 139104396091627) (lf 115460666966066) (lf 139104396091627) (lf 139104396091627)) (lf 3375425)) (node (node (lf 1319063) (lf 927833890268758056) (lf 1319063) (lf 1319063)) (node (lf 12027736550504854511682) (lf 1044943978019749958) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9224480056519836713138) (lf 945857082320977976) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3441009)))) (node (node (node (node (lf 1204357) (lf 3391869) (lf 1204357) (lf 1204357)) (node (lf 417827) (lf 9297996777246626889772) (lf 417827) (lf 417827)) (node (lf 129207314800843) (lf 6789032397843495747592) (lf 129207314800843) (lf 129207314800843)) (node (lf 134706416615604) (lf 8117459212916736180292) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 2885902347) (lf 774698308798349328) (lf 2885902347) (lf 2885902347)) (node (lf 1053944579064422538) (lf 12482773050) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1810525) (lf 108861046964236) (lf 1810525) (lf 1810525)) (lf 974959)) (node (node (lf 87970662170764) (lf 12080021528) (lf 87970662170764) (lf 87970662170764)) (node (lf 1098979476296319124) (lf 9127321608) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 15503777959) (lf 8560199058696801173524) (lf 15503777959) (lf 15503777959)) (lf 3473695)) (node (node (lf 12550627475) (lf 1080949679992602652) (lf 12550627475) (lf 12550627475)) (node (lf 33539064438813) (lf 15570108479) (lf 33539064438813) (lf 33539064438813)) (node (lf 110620845065368920025317422) (lf 14764703804) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3195211))) (node (node (node (lf 9463472261) (lf 13087211544) (lf 9463472261) (lf 9463472261)) (node (lf 88859811084653856798556166) (lf 100067235512366) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1071970524325265550) (lf 7231889363602151653384) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 13872528070710125199416) (lf 9002956974950468698186) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 9887652990688889487364) (lf 79172890787856) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11142328850567594852366) (lf 13825065024) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 17181671584) (lf 8117450174931155845132) (lf 17181671584) (lf 17181671584)) (lf 8658067521)) (node (node (lf 14161240211) (lf 131948912050200) (lf 14161240211) (lf 14161240211)) (node (lf 1515577) (lf 1098953083654496264) (lf 1515577) (lf 1515577)) (node (lf 15638241449) (lf 127554489745446) (lf 15638241449) (lf 15638241449)) (lf 3457325)) (node (node (lf 85837127663781805736280084) (lf 774711499179786280) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516155) (lf 105015708975160) (lf 516155) (lf 516155)) (node (lf 70926084186193) (lf 13556645962) (lf 70926084186193) (lf 70926084186193)) (lf 3490135))) (node (node (node (lf 4765048839) (lf 704547) (lf 4765048839) (lf 4765048839)) (node (lf 31338833174537) (lf 102266661453876) (lf 31338833174537) (lf 31338833174537)) (node (lf 1089990970752647314) (lf 9002812823478508863496) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 70926889558125)) (node (node (lf 1171471) (lf 10469212184) (lf 1171471) (lf 1171471)) (node (lf 133602945179827) (lf 13825130574) (lf 133602945179827) (lf 133602945179827)) (node (lf 1089999768121016514) (lf 101165002326036) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3326211)) (node (node (lf 99516339626131) (lf 6346436651858344083484) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737953443865) (lf 882810540257738772) (lf 35737953443865) (lf 35737953443865)) (node (lf 16846250155) (lf 129753781469226) (lf 16846250155) (lf 16846250155)) (lf 3211577)) (node (node (lf 270363) (lf 9297978760649094119464) (lf 270363) (lf 270363)) (node (lf 1614019) (lf 909834881834975295) (lf 1614019) (lf 1614019)) (node (lf 7852679219) (lf 134156257230956) (lf 7852679219) (lf 7852679219)) (lf 3211625))) (node (node (node (lf 9740061028098481635332) (lf 79169132363792) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1400875) (lf 1135006070466052148) (lf 1400875) (lf 1400875)) (node (lf 1794139) (lf 81373255860236) (lf 1794139) (lf 1794139)) (lf 141304224719069)) (node (node (lf 13892968591) (lf 819749693805658136) (lf 13892968591) (lf 13892968591)) (node (lf 64325524299827) (lf 138554572243056) (lf 64325524299827) (lf 64325524299827)) (node (lf 1876165) (lf 828743699323617300) (lf 1876165) (lf 1876165)) (lf 3195157)) (node (node (lf 31337759285257) (lf 810733700471226396) (lf 31337759285257) (lf 31337759285257)) (node (lf 32439015923739) (lf 945860936517435434) (lf 32439015923739) (lf 32439015923739)) (node (lf 132507057823917) (lf 134152364916786) (lf 132507057823917) (lf 132507057823917)) (lf 3506497)) (node (node (lf 1269903) (lf 1080956277062549544) (lf 1269903) (lf 1269903)) (node (lf 15503843527) (lf 990902975072010314) (lf 15503843527) (lf 15503843527)) (node (lf 68727597867109) (lf 7748515317645549535288) (lf 68727597867109) (lf 68727597867109)) (lf 3539313))))) (node (node (node (node (node (lf 90117) (lf 3309941) (lf 90117) (lf 90117)) (node (lf 2214830105) (lf 810742495222071340) (lf 2214830105) (lf 2214830105)) (node (lf 1630345) (lf 1062964968028889170) (lf 1630345) (lf 1630345)) (node (lf 68727329169461) (lf 8117513249515194957880) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9731907717) (lf 6641530507245635469328) (lf 9731907717) (lf 9731907717)) (node (lf 102816082665643) (lf 12214337590) (lf 102816082665643) (lf 102816082665643)) (node (lf 121510733439179) (lf 8117234002149041668108) (lf 121510733439179) (lf 121510733439179)) (lf 1153060609606975708)) (node (node (lf 18143082815497) (lf 1080958476085461016) (lf 18143082815497) (lf 18143082815497)) (node (lf 64325524299797) (lf 119852807929940) (lf 64325524299797) (lf 64325524299797)) (node (lf 7047274535) (lf 81369229656084) (lf 7047274535) (lf 7047274535)) (lf 3375385)) (node (node (lf 10330428900450345582600) (lf 819740898383806492) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1126004372998078634) (lf 12819300408) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1080994218402152620) (lf 12348686392) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3227973))) (node (node (node (lf 1204363) (lf 3539325) (lf 1204363) (lf 1204363)) (node (lf 15369412777) (lf 1135001672419377196) (lf 15369412777) (lf 15369412777)) (node (lf 8634058124478159274122) (lf 81372987424776) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986667575) (lf 8117513256112264724548) (lf 7986667575) (lf 7986667575))) (node (node (lf 11476770955) (lf 8855247882485865283600) (lf 11476770955) (lf 11476770955)) (node (lf 59927477723149) (lf 113262180548666) (lf 59927477723149) (lf 59927477723149)) (node (lf 1567320846287667228) (lf 129751768203276) (lf 1567320846287667228) (lf 1567320846287667228)) (lf 2105583)) (node (node (lf 3422724115) (lf 12214255640) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407757334) (lf 105012487749640) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66528037642281) (lf 8560280123490093989908) (lf 66528037642281) (lf 66528037642281)) (lf 3309863)) (node (node (lf 1286173) (lf 10469687324) (lf 1286173) (lf 1286173)) (node (lf 68723839311925) (lf 16376127604) (lf 68723839311925) (lf 68723839311925)) (node (lf 16040943823) (lf 111063828348996) (lf 16040943823) (lf 16040943823)) (lf 3211601))) (node (node (node (lf 1155205) (lf 13087653934) (lf 1155205) (lf 1155205)) (node (lf 127005338443943) (lf 11677630510) (lf 127005338443943) (lf 127005338443943)) (node (lf 184725470322704) (lf 9127297032) (lf 184725470322704) (lf 184725470322704)) (lf 16980599027)) (node (node (lf 95117487743115) (lf 131951059927056) (lf 95117487743115) (lf 95117487743115)) (node (lf 1071961176664260774) (lf 983104) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 942183) (lf 9002956940865608237068) (lf 942183) (lf 942183)) (lf 2105597)) (node (node (lf 46730922074131) (lf 704536) (lf 46730922074131) (lf 46730922074131)) (node (lf 35737953558569) (lf 882782497342480396) (lf 35737953558569) (lf 35737953558569)) (node (lf 8255283307) (lf 882796791798988838) (lf 8255283307) (lf 8255283307)) (lf 3506479)) (node (node (lf 121506572230805) (lf 774711502937882664) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564847) (lf 990896933730746424) (lf 1564847) (lf 1564847)) (node (lf 141303419347177) (lf 15570108496) (lf 141303419347177) (lf 141303419347177)) (lf 3490139))) (node (node (node (lf 11208351879) (lf 1597560) (lf 11208351879) (lf 11208351879)) (node (lf 1333122668064743432) (lf 98961684168756) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 64327135158341) (lf 8560117987306438590472) (lf 64327135158341) (lf 64327135158341)) (lf 68726792364093)) (node (node (lf 5301723147) (lf 774711497837576216) (lf 5301723147) (lf 5301723147)) (node (lf 133603213598867) (lf 14630469716) (lf 133603213598867) (lf 133603213598867)) (node (lf 7852630117) (lf 9932767252) (lf 7852630117) (lf 7852630117)) (lf 3293449)) (node (node (lf 98966046916740) (lf 774704902110019612) (lf 98966046916740) (lf 98966046916740)) (node (lf 94300641405253634983526424) (lf 990873288258060308) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 68727060930605) (lf 8117450191423830261802) (lf 68727060930605) (lf 68727060930605)) (lf 3440955)) (node (node (lf 221199) (lf 92367030321192) (lf 221199) (lf 221199)) (node (lf 1459221260487139394) (lf 1044942878508122180) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16443662547) (lf 8117459203021131530290) (lf 16443662547) (lf 16443662547)) (lf 3244397)))) (node (node (node (node (lf 90119) (lf 3424633) (lf 90119) (lf 90119)) (node (lf 4362346521) (lf 6863008545114027376684) (lf 4362346521) (lf 4362346521)) (node (lf 1908873) (lf 1062970465587028060) (lf 1908873) (lf 1908873)) (node (lf 112434676543674628493180980) (lf 107757508788284) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1138699) (lf 702640712344371216) (lf 1138699) (lf 1138699)) (node (lf 129205167038635) (lf 100063611715638) (lf 129205167038635) (lf 129205167038635)) (node (lf 138003407855819) (lf 6789149493632830849036) (lf 138003407855819) (lf 138003407855819)) (lf 1056891)) (node (node (lf 10035389081661512728588) (lf 819750793317302296) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 12148170901) (lf 1080983764853276758) (lf 12148170901) (lf 12148170901)) (node (lf 16577798375) (lf 7748515297854340235284) (lf 16577798375) (lf 16577798375)) (lf 3522841)) (node (node (lf 6107144219) (lf 102265050841116) (lf 6107144219) (lf 6107144219)) (node (lf 35738222026805) (lf 13289119814) (lf 35738222026805) (lf 35738222026805)) (node (lf 1957999) (lf 129754720993336) (lf 1957999) (lf 1957999)) (lf 3162439))) (node (node (node (lf 1089541) (lf 3441023) (lf 1089541) (lf 1089541)) (node (lf 125356406571176) (lf 11543707692) (lf 125356406571176) (lf 125356406571176)) (node (lf 100949364644900102929465358) (lf 7748299118475156291592) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 70926621122665) (lf 8560280149878373056580) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 11476885643) (lf 819734305072136208) (lf 11476885643) (lf 11476885643)) (node (lf 15906218155) (lf 131953878499386) (lf 15906218155) (lf 15906218155)) (node (lf 138553297944732) (lf 7231952416195958210572) (lf 138553297944732) (lf 138553297944732)) (lf 2056383)) (node (node (lf 10134659219) (lf 1135007169977434136) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669479) (lf 945830694914506760) (lf 135802102669479) (lf 135802102669479)) (node (lf 13282196226605860044840) (lf 97867675353126) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3506473)) (node (node (lf 33537319477269) (lf 927827290917290012) (lf 33537319477269) (lf 33537319477269)) (node (lf 33538661785629) (lf 97862910705714) (lf 33538661785629) (lf 33538661785629)) (node (lf 16040714415) (lf 127556503011396) (lf 16040714415) (lf 16040714415)) (lf 3277139))) (node (node (node (lf 1613957) (lf 524323) (lf 1613957) (lf 1613957)) (node (lf 127005875364007) (lf 95665565368366) (lf 127005875364007) (lf 127005875364007)) (node (lf 102158438020456222141603906) (lf 127552476479496) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 16846315739)) (node (node (lf 95118293082253) (lf 1080943083460100112) (lf 95118293082253) (lf 95118293082253)) (node (lf 1466419) (lf 131948912214080) (lf 1466419) (lf 1466419)) (node (lf 1925349) (lf 6567806583544469602324) (lf 1925349) (lf 1925349)) (lf 3195139)) (node (node (lf 46732801187861) (lf 16912449560) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524279136297) (lf 945832893937762316) (lf 66524279136297) (lf 66524279136297)) (node (lf 16040960235) (lf 101166478721066) (lf 16040960235) (lf 16040960235)) (lf 3227955)) (node (node (lf 121506840682637) (lf 6715425583125804515368) (lf 121506840682637) (lf 121506840682637)) (node (lf 96718788228421268288241696) (lf 1098983324787834936) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 140753663541484) (lf 127557442535506) (lf 140753663541484) (lf 140753663541484)) (lf 3162467))) (node (node (node (lf 13356032135) (lf 119859854393430) (lf 13356032135) (lf 13356032135)) (node (lf 101716168335497) (lf 12080283700) (lf 101716168335497) (lf 101716168335497)) (node (lf 51132995510293) (lf 7453367386077380771848) (lf 51132995510293) (lf 51132995510293)) (lf 114852675792889672121417788)) (node (node (lf 9731956871) (lf 11274616856) (lf 9731956871) (lf 9731956871)) (node (lf 1089973376486105234) (lf 14630469718) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 16443580645) (lf 129752305074196) (lf 16443580645) (lf 16443580645)) (lf 3293453)) (node (node (lf 3691192343) (lf 774704905868115996) (lf 3691192343) (lf 3691192343)) (node (lf 101717040857256) (lf 1098983322371915796) (lf 101717040857256) (lf 101717040857256)) (node (lf 13429788193594314407980) (lf 11945869362) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3277117)) (node (node (lf 778263) (lf 131952670539816) (lf 778263) (lf 778263)) (node (lf 11953940565910645915652) (lf 1098986074036666436) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16846315731) (lf 1044932977064804402) (lf 16846315731) (lf 16846315731)) (lf 3211631)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1319057) (lf 102266124582956) (lf 1319057) (lf 1319057)) (node (lf 12175256455500754599946) (lf 5460866824533992112136) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 138554908754148) (lf 7453376426261984362564) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 5033271307) (lf 756683908007133200) (lf 5033271307) (lf 5033271307)) (node (lf 1053944579064430763) (lf 927841586850152502) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1126020867820241050) (lf 101164465455116) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 1007735)) (node (node (lf 720655664502898824) (lf 95663149137944) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16443187381) (lf 630578720997998600) (lf 16443187381) (lf 16443187381)) (node (lf 16040911015) (lf 9002893894868871446548) (lf 16040911015) (lf 16040911015)) (lf 3522845)) (node (node (lf 10537361547) (lf 9297996768450533867548) (lf 10537361547) (lf 10537361547)) (node (lf 33539064504365) (lf 778320) (lf 33539064504365) (lf 33539064504365)) (node (lf 7584210991) (lf 13556596796) (lf 7584210991) (lf 7584210991)) (lf 3293511))) (node (node (node (lf 1409392645) (lf 107213658325016) (lf 1409392645) (lf 1409392645)) (node (lf 1368103) (lf 1080958476622889004) (lf 1368103) (lf 1368103)) (node (lf 113813011087502) (lf 91268592222216) (lf 113813011087502) (lf 113813011087502)) (node (lf 13872528070710259515448) (lf 9003056050843736145988) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1155085) (lf 9297996761853464100880) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 981886979388653626) (lf 1433647) (lf 1433647)) (node (lf 2105565) (lf 7453367388276404027404) (lf 2105565) (lf 2105565)) (lf 2105473)) (node (node (lf 12013723795) (lf 524312) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 1062924286098661384) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15638257833) (lf 108862791794726) (lf 15638257833) (lf 15638257833)) (lf 3326251)) (node (node (lf 51131384569869) (lf 6641602578033813061672) (lf 51131384569869) (lf 51131384569869)) (node (lf 95509714830349899919687708) (lf 945860937054306354) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 62129856946257) (lf 127556637229126) (lf 62129856946257) (lf 62129856946257)) (lf 3408215))) (node (node (node (lf 2617319431) (lf 13087211584) (lf 2617319431) (lf 2617319431)) (node (lf 1035927981128999046) (lf 819754096281436212) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 133055538421954) (lf 7231925392399170682888) (lf 133055538421954) (lf 133055538421954)) (lf 16846119099)) (node (node (lf 774704907479523466) (lf 819740897712504856) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 92487031319405306755432466) (lf 131949449314368) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1990887) (lf 8117333085738890510356) (lf 1990887) (lf 1990887)) (lf 3285391)) (node (node (lf 83418980840614172431630340) (lf 8053751832) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 66524816023605) (lf 12819005460) (lf 66524816023605) (lf 66524816023605)) (node (lf 16040943819) (lf 11409162282) (lf 16040943819) (lf 16040943819)) (lf 3424567)) (node (node (lf 990879889489084556) (lf 6863008542915004121128) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 581699) (lf 134153237332028) (lf 581699) (lf 581699)) (node (lf 7986913395) (lf 134155183489116) (lf 7986913395) (lf 7986913395)) (lf 3309923))) (node (node (node (lf 22541666230281) (lf 774698303697911824) (lf 22541666230281) (lf 22541666230281)) (node (lf 15637749897) (lf 12080578612) (lf 15637749897) (lf 15637749897)) (node (lf 12617996332616565440534) (lf 9002893888271801679880) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 139105067245789)) (node (node (lf 13892706443) (lf 1134999473395925016) (lf 13892706443) (lf 13892706443)) (node (lf 31339638579221) (lf 131956025983066) (lf 31339638579221) (lf 31339638579221)) (node (lf 1941733) (lf 7453286327881157722132) (lf 1941733) (lf 1941733)) (lf 3457297)) (node (node (lf 12282159239) (lf 6862999529118679597084) (lf 12282159239) (lf 12282159239)) (node (lf 33539064487979) (lf 860288695306485802) (lf 33539064487979) (lf 33539064487979)) (node (lf 132507057873069) (lf 120958225186866) (lf 132507057873069) (lf 132507057873069)) (lf 3408193)) (node (node (lf 1319055) (lf 1080956277062533160) (lf 1319055) (lf 1319055)) (node (lf 12027664488512300269574) (lf 1044943972181205062) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 2007157) (lf 990893079265771576) (lf 2007157) (lf 2007157)) (lf 3457393)))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 1597573) (lf 1597573)) (node (lf 12148121769) (lf 11543248940) (lf 12148121769) (lf 12148121769)) (node (lf 1053962173398212802) (lf 7231754255613330292744) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 138554908639412) (lf 8707755023276515573828) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 5033385995) (lf 810727102059282448) (lf 5033385995) (lf 5033385995)) (node (lf 1417261) (lf 102260219052090) (lf 1417261) (lf 1417261)) (node (lf 68725718605909) (lf 9395896332) (lf 68725718605909) (lf 68725718605909)) (lf 974943)) (node (node (lf 87970662170760) (lf 1080962874132037656) (lf 87970662170760) (lf 87970662170760)) (node (lf 1499191) (lf 12818907144) (lf 1499191) (lf 1499191)) (node (lf 9076870068535266164902) (lf 945837291111841812) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490079)) (node (node (lf 14698111123) (lf 85769960554524) (lf 14698111123) (lf 14698111123)) (node (lf 68723570860077) (lf 15570821224) (lf 68723570860077) (lf 68723570860077)) (node (lf 16175194347) (lf 15570108476) (lf 16175194347) (lf 16175194347)) (lf 3244363))) (node (node (node (lf 10000343173) (lf 138551552344088) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120682653817520134) (lf 102266258800686) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 62127843434513) (lf 8707628889501600137224) (lf 62127843434513) (lf 62127843434513)) (node (lf 2056315) (lf 1098993765584617552) (lf 2056315) (lf 2056315))) (node (node (lf 9887652997286160605194) (lf 1134986279256588304) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 11142328850567594819598) (lf 688192) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 843877) (lf 8560172032700990390284) (lf 843877) (lf 843877)) (lf 8658034801)) (node (node (lf 14161436819) (lf 8053587992) (lf 14161436819) (lf 14161436819)) (node (lf 35737953558581) (lf 666609717040283660) (lf 35737953558581) (lf 35737953558581)) (node (lf 16175145129) (lf 129753513033766) (lf 16175145129) (lf 16175145129)) (lf 3359023)) (node (node (lf 85837127663781805736280076) (lf 94569274638376) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516151) (lf 882810542673657912) (lf 516151) (lf 516151)) (node (lf 13577380161132323242088) (lf 127556905664586) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3539287))) (node (node (node (lf 9597689991) (lf 1597526) (lf 9597689991) (lf 9597689991)) (node (lf 57728185999399) (lf 837768492375031860) (lf 57728185999399) (lf 57728185999399)) (node (lf 1089990970752647314) (lf 828737102253850632) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 70926889558077)) (node (node (lf 1140973579) (lf 85767678558232) (lf 1140973579) (lf 1140973579)) (node (lf 102816485367955) (lf 119860592590926) (lf 102816485367955) (lf 102816485367955)) (node (lf 1876069) (lf 9932603412) (lf 1876069) (lf 1876069)) (lf 3350935)) (node (node (lf 99516339626117) (lf 6715371533333206204444) (lf 99516339626117) (lf 99516339626117)) (node (lf 66524816023593) (lf 891794096455729172) (lf 66524816023593) (lf 66524816023593)) (node (lf 15772246187) (lf 134151828045866) (lf 15772246187) (lf 15772246187)) (lf 3277113)) (node (node (lf 270359) (lf 102265856147496) (lf 270359) (lf 270359)) (node (lf 1630403) (lf 909834889686761540) (lf 1630403) (lf 1630403)) (node (lf 8255332403) (lf 828760191998033970) (lf 8255332403) (lf 8255332403)) (lf 3260777))) (node (node (node (lf 9740061028098951421958) (lf 9663873040) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 32438747504683) (lf 837769590544482358) (lf 32438747504683) (lf 32438747504683)) (node (lf 51133398278219) (lf 6567707499954620760076) (lf 51133398278219) (lf 51133398278219)) (lf 141304224653533)) (node (node (lf 7600842263877932630150) (lf 837764092583575576) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64324987412501) (lf 16912449656) (lf 64324987412501) (lf 64324987412501)) (node (lf 1892455) (lf 7231952420594004721684) (lf 1892455) (lf 1892455)) (lf 3227925)) (node (node (lf 84626873552489231146975240) (lf 810733700605444124) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 94905178124558541550665754) (lf 1044940128319766570) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139104396091565) (lf 12348522552) (lf 139104396091565) (lf 139104396091565)) (lf 3522881)) (node (node (lf 1564827) (lf 1134999473396301864) (lf 1564827) (lf 1564827)) (node (lf 13893165191) (lf 1062960569982378058) (lf 13893165191) (lf 13893165191)) (node (lf 68727597867093) (lf 8117450199120411656248) (lf 68727597867093) (lf 68727597867093)) (lf 3178869))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 155653) (lf 155653)) (node (lf 2214830097) (lf 98967589650476) (lf 2214830097) (lf 2214830097)) (node (lf 15637995657) (lf 1098993765584617535) (lf 15637995657) (lf 15637995657)) (node (lf 112434676557187077582389332) (lf 9002956965054864048184) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 11342520453) (lf 6862891436130552741904) (lf 11342520453) (lf 11342520453)) (node (lf 96218878664843) (lf 927841584031465526) (lf 96218878664843) (lf 96218878664843)) (node (lf 138003542139091) (lf 8559955859918876213260) (lf 138003542139091) (lf 138003542139091)) (lf 1153060609606910172)) (node (node (lf 44531361882121) (lf 94566053412888) (lf 44531361882121) (lf 44531361882121)) (node (lf 12416622771) (lf 131948912230484) (lf 12416622771) (lf 12416622771)) (node (lf 7986798663) (lf 7305793440084505690132) (lf 7986798663) (lf 7986798663)) (lf 3424537)) (node (node (lf 1269787) (lf 100066027552796) (lf 1269787) (lf 1269787)) (node (lf 1126004372998078618) (lf 1564732) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1135039063399415980) (lf 115461069619256) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3260741))) (node (node (node (lf 1597579) (lf 3359103) (lf 1597579) (lf 1597579)) (node (lf 12148121733) (lf 11543412780) (lf 12148121733) (lf 12148121733)) (node (lf 1695823) (lf 6567707497755597504520) (lf 1695823) (lf 1695823)) (node (lf 16577880247) (lf 8560235113882099269700) (lf 16577880247) (lf 16577880247))) (node (node (lf 13624254603) (lf 9297969740255699828752) (lf 13624254603) (lf 13624254603)) (node (lf 11068532865973856059404) (lf 12482936890) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16980353243) (lf 134149814779916) (lf 16980353243) (lf 16980353243)) (lf 2105535)) (node (node (lf 5570207763) (lf 927841584031383576) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957927) (lf 882810539452432392) (lf 101717107957927) (lf 101717107957927)) (node (lf 13282196226605860044900) (lf 9003001981259928535060) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3326247)) (node (node (lf 15944730714125) (lf 131951865233436) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738221912093) (lf 16375513183) (lf 35738221912093) (lf 35738221912093)) (node (lf 16040943791) (lf 13153992772) (lf 16040943791) (lf 16040943791)) (lf 3244369))) (node (node (node (lf 13221601413) (lf 1135014320159031342) (lf 13221601413) (lf 13221601413)) (node (lf 100616656707719) (lf 11677925422) (lf 100616656707719) (lf 100616656707719)) (node (lf 1728595) (lf 107761266884616) (lf 1728595) (lf 1728595)) (lf 16980599019)) (node (node (lf 95118293049483) (lf 9664659472) (lf 95118293049483) (lf 95118293049483)) (node (lf 1071961176664260750) (lf 16912449600) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 942187) (lf 8707908114877520871436) (lf 942187) (lf 942187)) (lf 2105585)) (node (node (lf 29139004497941) (lf 14630469656) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737953558553) (lf 882782499154460684) (lf 35737953558553) (lf 35737953558553)) (node (lf 7315742795) (lf 7748515307749944885286) (lf 7315742795) (lf 7315742795)) (lf 3522863)) (node (node (lf 121506572230797) (lf 9297933724652820332584) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738222010401) (lf 1044940129259290680) (lf 35738222010401) (lf 35738222010401)) (node (lf 1153054011731837160) (lf 15838576720) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3277149))) (node (node (node (lf 13355835527) (lf 16913031292) (lf 13355835527) (lf 13355835527)) (node (lf 12416524455) (lf 1080962874132135988) (lf 12416524455) (lf 12416524455)) (node (lf 46734814781461) (lf 9002839845076273135624) (lf 46734814781461) (lf 46734814781461)) (lf 114852675792889672658419804)) (node (node (lf 5301723143) (lf 810740295393411096) (lf 5301723143) (lf 5301723143)) (node (lf 837769598330101906) (lf 16107044948) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 7315693637) (lf 115458653700116) (lf 7315693637) (lf 7315693637)) (lf 3326217)) (node (node (lf 810733704834072708) (lf 94568469331996) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101717107974313) (lf 1044940126843371540) (lf 101717107974313) (lf 101717107974313)) (node (lf 13429788193594314408036) (lf 8560172049193664806954) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3473723)) (node (node (lf 516123) (lf 1134999473396121640) (lf 516123) (lf 516123)) (node (lf 1459212463387459588) (lf 1044942872669577284) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16443662515) (lf 909824986633027634) (lf 16443662515) (lf 16443662515)) (lf 3260781)))) (node (node (node (node (lf 155655) (lf 3449251) (lf 155655) (lf 155655)) (node (lf 4362346513) (lf 819749694476828716) (lf 4362346513) (lf 4362346513)) (node (lf 127556637982856) (lf 1098999268176199772) (lf 127556637982856) (lf 127556637982856)) (node (lf 112434676557187076642734132) (lf 115454224498748) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1006739467) (lf 9297861653864642740240) (lf 1006739467) (lf 1006739467)) (node (lf 102816082649227) (lf 1135007169977516086) (lf 102816082649227) (lf 102816082649227)) (node (lf 120410684874907) (lf 7231871351402665394188) (lf 120410684874907) (lf 120410684874907)) (lf 1056887)) (node (node (lf 10035389081661512728584) (lf 837765192095219736) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 16443154611) (lf 119854821228630) (lf 16443154611) (lf 16443154611)) (node (lf 15638257863) (lf 8117450179329202356244) (lf 15638257863) (lf 15638257863)) (lf 3391773)) (node (node (lf 6107127819) (lf 837755298235498524) (lf 6107127819) (lf 6107127819)) (node (lf 35738222026797) (lf 13288333382) (lf 35738222026797) (lf 35738222026797)) (node (lf 7584211051) (lf 134152767569976) (lf 7584211051) (lf 7584211051)) (lf 3211591))) (node (node (node (lf 872488965) (lf 3506559) (lf 872488965) (lf 872488965)) (node (lf 125355869667460) (lf 138550008840236) (lf 125355869667460) (lf 125355869667460)) (node (lf 113813078204559) (lf 8117233999950018412552) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528306077753) (lf 8707854102468317904964) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13624369291) (lf 837748699823554576) (lf 13624369291) (lf 13624369291)) (node (lf 130303739125901) (lf 12483231802) (lf 130303739125901) (lf 130303739125901)) (node (lf 778331) (lf 828739302619283468) (lf 778331) (lf 778331)) (lf 2023663)) (node (node (lf 10403094675) (lf 102258876825624) (lf 10403094675) (lf 10403094675)) (node (lf 135801968418983) (lf 990866691188293640) (lf 135801968418983) (lf 135801968418983)) (node (lf 13282196226605860028456) (lf 101166210285606) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3162411)) (node (node (lf 33537050976269) (lf 1080949679992766492) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570810925) (lf 882810542271004722) (lf 68723570810925) (lf 68723570810925)) (node (lf 8855513644349823500462) (lf 129755526299716) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3342675))) (node (node (node (lf 1105927) (lf 548928) (lf 1105927) (lf 1105927)) (node (lf 819750800968704134) (lf 6863008549512073887796) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 102158438002440724053245970) (lf 129751499767816) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16846315707)) (node (node (lf 95118293049477) (lf 774704900767711256) (lf 95118293049477) (lf 95118293049477)) (node (lf 32439284441139) (lf 8053751872) (lf 32439284441139) (lf 32439284441139)) (node (lf 1990885) (lf 7231889370199221420052) (lf 1990885) (lf 1990885)) (lf 3219847)) (node (node (lf 83417800140907063963435012) (lf 113255469662232) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524279136281) (lf 1062926485121916940) (lf 66524279136281) (lf 66524279136281)) (node (lf 16846266603) (lf 11408998442) (lf 16846266603) (lf 16846266603)) (lf 3277107)) (node (node (lf 121506572181645) (lf 810740296198815784) (lf 121506572181645) (lf 121506572181645)) (node (lf 11806492703664705601568) (lf 107764957872188) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 140753663541480) (lf 129756465823826) (lf 140753663541480) (lf 140753663541480)) (lf 3195235))) (node (node (node (lf 1122313) (lf 138551552344150) (lf 1122313) (lf 1122313)) (node (lf 128105521160359) (lf 12080300084) (lf 128105521160359) (lf 128105521160359)) (node (lf 64327672045589) (lf 7748515291257270468616) (lf 64327672045589) (lf 64327672045589)) (lf 114852565098911132447113276)) (node (node (lf 11745239183) (lf 92364614205464) (lf 11745239183) (lf 11745239183)) (node (lf 1089973376620322962) (lf 16107044950) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1908965) (lf 134150351650836) (lf 1908965) (lf 1908965)) (lf 3326221)) (node (node (lf 5838675991) (lf 9297933718055750565916) (lf 5838675991) (lf 5838675991)) (node (lf 12416630952) (lf 12819152934) (lf 12416630952) (lf 12416630952)) (node (lf 13429788191944845590572) (lf 107764085456946) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3326269)) (node (node (lf 86441664369572614215221262) (lf 11275272232) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 125357547602052) (lf 945864779774967878) (lf 125357547602052) (lf 125357547602052)) (node (lf 16846315699) (lf 882806686598266936) (lf 16846315699) (lf 16846315699)) (lf 3285391)))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 1106053) (lf 1106053)) (node (lf 319523) (lf 837764094328520748) (lf 319523) (lf 319523)) (node (lf 12175328513094792527882) (lf 76974940848136) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1135041812513980596) (lf 891820483728162884) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 2885804043) (lf 756683910288834576) (lf 2885804043) (lf 2885804043)) (node (lf 1053937981860438154) (lf 100063611879478) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1126020867820175514) (lf 9395732492) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 1007727)) (node (node (lf 720655664502898824) (lf 819754091852234776) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 134702591025301) (lf 860268901815189512) (lf 134702591025301) (lf 134702591025301)) (node (lf 16577781959) (lf 7748524305053594992660) (lf 16577781959) (lf 16577781959)) (lf 3359007)) (node (node (lf 12550643867) (lf 10469507100) (lf 12550643867) (lf 12550643867)) (node (lf 33539064504349) (lf 14094426194) (lf 33539064504349) (lf 33539064504349)) (node (lf 7449927759) (lf 655420) (lf 7449927759) (lf 7449927759)) (lf 3342663))) (node (node (node (lf 4630618117) (lf 13086752792) (lf 4630618117) (lf 4630618117)) (node (lf 30239724216359) (lf 1135001672419835948) (lf 30239724216359) (lf 30239724216359)) (node (lf 130855776895118) (lf 6789149491433807593480) (lf 130855776895118) (lf 130855776895118)) (node (lf 13872496543863466164280) (lf 9003074065242245660740) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 24740957921293) (lf 9664200720) (lf 24740957921293) (lf 24740957921293)) (node (lf 25841409253391) (lf 981886981401952314) (lf 25841409253391) (lf 25841409253391)) (node (lf 1810593) (lf 882782498147827724) (lf 1810593) (lf 1810593)) (lf 8658067577)) (node (node (lf 14161207443) (lf 113254932676632) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 1098953083654234120) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16175145189) (lf 11140726822) (lf 16175145189) (lf 16175145189)) (lf 3375405)) (node (node (lf 85835946946058649289785356) (lf 6715389554328785485864) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 95509714816837451367415836) (lf 1044940128856637490) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 70926084186217) (lf 129755660517446) (lf 70926084186217) (lf 70926084186217)) (lf 3424599))) (node (node (node (lf 4764803079) (lf 13826023502) (lf 4764803079) (lf 4764803079)) (node (lf 1035927981531652230) (lf 9297978767246163886132) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119860928987282) (lf 7748434226463977652232) (lf 119860928987282) (lf 119860928987282)) (lf 2072701)) (node (node (lf 774704907278172292) (lf 837755296490422296) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 102816619602099) (lf 138546787582016) (lf 102816619602099) (lf 102816619602099)) (node (lf 1990891) (lf 8560054943508725055508) (lf 1990891) (lf 1990891)) (lf 3293443)) (node (node (lf 83418980840616371454885892) (lf 119852807929880) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 66524279119913) (lf 860285395295158292) (lf 66524279119913) (lf 66524279119913)) (node (lf 16040943787) (lf 120957688315946) (lf 16040943787) (lf 16040943787)) (lf 3506487)) (node (node (lf 990878240020267148) (lf 819747495453573160) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 614467) (lf 891820491177246788) (lf 614467) (lf 614467)) (node (lf 8255348851) (lf 129757942218856) (lf 8255348851) (lf 8255348851)) (lf 3342691))) (node (node (node (lf 9739988966106397196292) (lf 810727101253746704) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 128105521160329) (lf 138550545711156) (lf 128105521160329) (lf 128105521160329)) (node (lf 12618104422856248672278) (lf 9002956938666584981512) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 139105067180253)) (node (node (lf 11745222791) (lf 783720896249823256) (lf 11745222791) (lf 11745222791)) (node (lf 64325255864371) (lf 14630715482) (lf 64325255864371) (lf 64325255864371)) (node (lf 16443547845) (lf 801722102901522452) (lf 16443547845) (lf 16443547845)) (lf 3490065)) (node (node (lf 13745439023113) (lf 810733699129049116) (lf 13745439023113) (lf 13745439023113)) (node (lf 33539064487963) (lf 105014769451050) (lf 33539064487963) (lf 33539064487963)) (node (lf 139104127639725) (lf 127555295051826) (lf 139104127639725) (lf 139104127639725)) (lf 3440961)) (node (node (lf 1564833) (lf 92367030485032) (lf 1564833) (lf 1564833)) (node (lf 12027736546106338197510) (lf 1062958370959122502) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66528306159701) (lf 1044936275599523896) (lf 66528306159701) (lf 66528306159701)) (lf 3482023)))) (node (node (node (node (lf 1138823) (lf 3441021) (lf 1138823) (lf 1138823)) (node (lf 11611218053) (lf 94563637657644) (lf 11611218053) (lf 11611218053)) (node (lf 981897982089117834) (lf 8707493781512778776584) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023543) (lf 8560199085085080240196) (lf 2023543) (lf 2023543))) (node (node (lf 5033517067) (lf 98965710602256) (lf 5033517067) (lf 5033517067)) (node (lf 33538124898317) (lf 1080966172667019322) (lf 33538124898317) (lf 33538124898317)) (node (lf 51133398294557) (lf 115458116829196) (lf 51133398294557) (lf 51133398294557)) (lf 115457138689183988937637950)) (node (node (lf 87970662154376) (lf 98964099989528) (lf 87970662154376) (lf 87970662154376)) (node (lf 31339772796967) (lf 9127583752) (lf 31339772796967) (lf 31339772796967)) (node (lf 1908841) (lf 990873288056635412) (lf 1908841) (lf 1908841)) (lf 3522847)) (node (node (lf 12550627467) (lf 1134992876326354972) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860061) (lf 15570108511) (lf 68723570860061) (lf 68723570860061)) (node (lf 16175194343) (lf 15838576700) (lf 16175194343) (lf 16175194343)) (lf 3293515))) (node (node (node (lf 1122437) (lf 13087506460) (lf 1122437) (lf 1122437)) (node (lf 88859811120685952352403462) (lf 837765196256067630) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 184725470322766) (lf 9002776794681489833992) (lf 184725470322766) (lf 184725470322766)) (node (lf 8389615707) (lf 9003002015344788996178) (lf 8389615707) (lf 8389615707))) (node (node (lf 9887652997285959254020) (lf 9664364560) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 96218744414351) (lf 704576) (lf 96218744414351) (lf 96218744414351)) (node (lf 876645) (lf 8707745985290935238668) (lf 876645) (lf 876645)) (lf 8658034753)) (node (node (lf 7748434236364146507923) (lf 138546787123224) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772813353) (lf 12818939916) (lf 31339772813353) (lf 31339772813353)) (node (lf 1080992019110461608) (lf 134151559610406) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3408175)) (node (node (lf 85837127663780156267462668) (lf 774711500521963560) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516143) (lf 891817741928415288) (lf 516143) (lf 516143)) (node (lf 13577380161132323242064) (lf 134153975529546) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3359067))) (node (node (node (lf 10134560903) (lf 14631329882) (lf 10134560903) (lf 10134560903)) (node (lf 57727112241161) (lf 8855274923874838855732) (lf 57727112241161) (lf 57727112241161)) (node (lf 51132995625029) (lf 7231952413996934955016) (lf 51132995625029) (lf 51132995625029)) (lf 68727329366109)) (node (node (lf 1140973575) (lf 1080949679992307736) (lf 1140973575) (lf 1140973575)) (node (lf 133603213615283) (lf 131955220676686) (lf 133603213615283) (lf 133603213615283)) (node (lf 7315726437) (lf 107762072190996) (lf 7315726437) (lf 7315726437)) (lf 3178761)) (node (node (lf 810733704834072708) (lf 6862945485923151052828) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 66524816023577) (lf 909808494965243924) (lf 66524816023577) (lf 66524816023577)) (node (lf 9224444023324234301610) (lf 7305793452179133595690) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3326265)) (node (node (lf 270351) (lf 11274813480) (lf 270351) (lf 270351)) (node (lf 1663171) (lf 107758515519556) (lf 1663171) (lf 1663171)) (node (lf 7718199347) (lf 891810587452342322) (lf 7718199347) (lf 7718199347)) (lf 3309929))) (node (node (node (lf 9740061028098951421956) (lf 79170474541072) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 25841543503883) (lf 102266795671606) (lf 25841543503883) (lf 25841543503883)) (node (lf 51133398278171) (lf 7231790286609372577804) (lf 51133398278171) (lf 51133398278171)) (lf 139104664527069)) (node (node (lf 1187857) (lf 94562295316504) (lf 1187857) (lf 1187857)) (node (lf 33538930286613) (lf 113255469711438) (lf 33538930286613) (lf 33538930286613)) (node (lf 7449944167) (lf 7748461254658811691028) (lf 7449944167) (lf 7449944167)) (lf 3277077)) (node (node (lf 10330428900450345598996) (lf 8855247889082935050268) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 94905178124558541550600218) (lf 1098983323848310826) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139104127590573) (lf 107764488110136) (lf 139104127590573) (lf 139104127590573)) (lf 3547567)) (node (node (lf 1237135) (lf 1080956277599633448) (lf 1237135) (lf 1237135)) (node (lf 1035941177349128326) (lf 1098989372571549770) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 68727597867061) (lf 9002893914660080746552) (lf 68727597867061) (lf 68727597867061)) (lf 3195253))))) (node (node (node (node (node (lf 286725) (lf 3375481) (lf 286725) (lf 286725)) (node (lf 4362346525) (lf 810742496564248620) (lf 4362346525) (lf 4362346525)) (node (lf 1908933) (lf 1098993770618060882) (lf 1908933) (lf 1908933)) (node (lf 112434676557187077582389300) (lf 9003002001051137835064) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 11342585993) (lf 702640711002193936) (lf 11342585993) (lf 11342585993)) (node (lf 129204361732267) (lf 100061195796534) (lf 129204361732267) (lf 129204361732267)) (node (lf 121510733373595) (lf 9002677717688710758412) (lf 121510733373595) (lf 121510733373595)) (lf 1139548161054703836)) (node (node (lf 44532435656713) (lf 1135001672419213336) (lf 44532435656713) (lf 44532435656713)) (node (lf 101716973740181) (lf 131949449314388) (lf 101716973740181) (lf 101716973740181)) (node (lf 6912794663) (lf 7453367392674450538516) (lf 6912794663) (lf 6912794663)) (lf 3473689)) (node (node (lf 1946378259) (lf 819740902141902876) (lf 1946378259) (lf 1946378259)) (node (lf 1126004372998013082) (lf 13154902084) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1135037413930598572) (lf 120958627840056) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3293509))) (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (node (lf 15369412781) (lf 11543429164) (lf 15369412781) (lf 15369412781)) (node (lf 44535523139655) (lf 6789068426640514777096) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577781943) (lf 8707809066472044118084) (lf 16577781943) (lf 16577781943))) (node (node (lf 11476787339) (lf 819734301314039824) (lf 11476787339) (lf 11476787339)) (node (lf 1351139265865949196) (lf 12482953274) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 14832853149) (lf 7305712370893166362636) (lf 14832853149) (lf 14832853149)) (lf 2056439)) (node (node (lf 3422773267) (lf 1080963973643681816) (lf 3422773267) (lf 3422773267)) (node (lf 101717107957911) (lf 882780300131205128) (lf 101717107957911) (lf 101717107957911)) (node (lf 13282160193960349040680) (lf 9003056024455457079316) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3375401)) (node (node (lf 33537051025429) (lf 10469965852) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723839311917) (lf 860288695843356722) (lf 68723839311917) (lf 68723839311917)) (node (lf 16040911055) (lf 115461874925636) (lf 16040911055) (lf 16040911055)) (lf 3162451))) (node (node (node (lf 1220741) (lf 1135006070465912884) (lf 1220741) (lf 1220741)) (node (lf 127005875314855) (lf 95663283666990) (lf 127005875314855) (lf 127005875314855)) (node (lf 50033618231379) (lf 9127460872) (lf 50033618231379) (lf 50033618231379)) (lf 16980599003)) (node (node (lf 86321394720901) (lf 138548129792016) (lf 86321394720901) (lf 86321394720901)) (node (lf 1071961176664227982) (lf 113255469662272) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 106994141370981130044981282) (lf 91269397528596) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162371)) (node (node (lf 46731190542357) (lf 16107044888) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524816023607) (lf 891789698409218060) (lf 66524816023607) (lf 66524816023607)) (node (lf 7315742763) (lf 8707745999584586399782) (lf 7315742763) (lf 7315742763)) (lf 3162419)) (node (node (lf 88521223348365) (lf 783718699776720936) (lf 88521223348365) (lf 88521223348365)) (node (lf 11806208975238779568160) (lf 1044936275599810616) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1153054011731837160) (lf 16375513168) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3318163))) (node (node (node (lf 11208417415) (lf 1135020368882270286) (lf 11208417415) (lf 11208417415)) (node (lf 11342766217) (lf 98964100087860) (lf 11342766217) (lf 11342766217)) (node (lf 64327135158293) (lf 882780298319200264) (lf 64327135158293) (lf 64327135158293)) (lf 114852675792889672658419772)) (node (node (lf 5301985295) (lf 819747494782369816) (lf 5301985295) (lf 5301985295)) (node (lf 1089973376620331187) (lf 983124) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 7852564549) (lf 120956211920916) (lf 7852564549) (lf 7852564549)) (lf 3178765)) (node (node (lf 98966516703364) (lf 774704903452196892) (lf 98966516703364) (lf 98966516703364)) (node (lf 101717040857256) (lf 1044916484390510612) (lf 101717040857256) (lf 101717040857256)) (node (lf 110016824881924623630630956) (lf 8707746001783609655338) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3506491)) (node (node (lf 778267) (lf 11274977320) (lf 778267) (lf 778267)) (node (lf 1459221259480481796) (lf 1062957271447273535) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16577880275) (lf 945853783786258482) (lf 16577880275) (lf 16577880275)) (lf 3309933)))) (node (node (node (node (lf 155659) (lf 3506553) (lf 155659) (lf 155659)) (node (lf 10805813393) (lf 819749698234925100) (lf 10805813393) (lf 10805813393)) (node (lf 58829174300683) (lf 1062977068226936936) (lf 58829174300683) (lf 58829174300683)) (node (lf 139104664576181) (lf 134148203872316) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1812045835) (lf 756683906530738192) (lf 1812045835) (lf 1812045835)) (node (lf 129205167055019) (lf 12214501430) (lf 129205167055019) (lf 129205167055019)) (node (lf 1126020867820241098) (lf 93467883945996) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 1056879)) (node (node (lf 79724190736521) (lf 95661806960664) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702322573461) (lf 1135026961187029078) (lf 134702322573461) (lf 134702322573461)) (node (lf 15638257831) (lf 8560172037099036901396) (lf 15638257831) (lf 15638257831)) (lf 3440925)) (node (node (lf 6107389979) (lf 8855274910680699322396) (lf 6107389979) (lf 6107389979)) (node (lf 35738222026781) (lf 13557555274) (lf 35738222026781) (lf 35738222026781)) (node (lf 7584211047) (lf 13153894460) (lf 7584211047) (lf 7584211047)) (lf 3227975))) (node (node (node (lf 1409359877) (lf 3539327) (lf 1409359877) (lf 1409359877)) (node (lf 125356406538372) (lf 1080958476085788716) (lf 125356406538372) (lf 125356406538372)) (node (lf 131405532684431) (lf 8707529810309797806088) (lf 131405532684431) (lf 131405532684431)) (node (lf 13872528070710259515496) (lf 9003002007648207601732) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 13624500363) (lf 102264245534736) (lf 13624500363) (lf 13624500363)) (node (lf 15906218125) (lf 138550948364346) (lf 15906218125) (lf 15906218125)) (node (lf 778327) (lf 8560117989505461846028) (lf 778327) (lf 778327)) (lf 1958079)) (node (node (lf 12013707411) (lf 12482723864) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 1044940126038065160) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16175145191) (lf 11140562982) (lf 16175145191) (lf 16175145191)) (lf 3244331)) (node (node (lf 51129237020685) (lf 1134992876326518812) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570810909) (lf 891817741525762098) (lf 68723570810909) (lf 68723570810909)) (node (lf 1974385) (lf 134153572876356) (lf 1974385) (lf 1974385)) (lf 3391829))) (node (node (node (lf 1006706695) (lf 1597504) (lf 1006706695) (lf 1006706695)) (node (lf 1035927981531660455) (lf 819754092523339828) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 102158438020455122562727954) (lf 134149546344456) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16846250203)) (node (node (lf 702640716170477700) (lf 783712100156669976) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 92484965266054652776169490) (lf 138546787287104) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1876163) (lf 7453250299084138692628) (lf 1876163) (lf 1876163)) (lf 3227907)) (node (node (lf 83418980732527781374738436) (lf 113257751363608) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35737953542185) (lf 860280997248581652) (lf 35737953542185) (lf 35737953542185)) (node (lf 15906726091) (lf 107763548586026) (lf 15906726091) (lf 15906726091)) (lf 3309875)) (node (node (lf 720662262378037388) (lf 98967321215016) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11806492703664705568800) (lf 6375997500) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 140753663525096) (lf 134154512400466) (lf 140753663525096) (lf 140753663525096)) (lf 3228003))) (node (node (node (lf 13745036271623) (lf 702640708586242064) (lf 13745036271623) (lf 13745036271623)) (node (lf 12416524425) (lf 119858847760436) (lf 12416524425) (lf 12416524425)) (node (lf 64327135043605) (lf 8117450172732132589576) (lf 64327135043605) (lf 64327135043605)) (lf 114852675792886373586534460)) (node (node (lf 13892722831) (lf 1080956277062172696) (lf 13892722831) (lf 13892722831)) (node (lf 1482805) (lf 983126) (lf 1482805) (lf 1482805)) (node (lf 16443613413) (lf 7231925398996240449556) (lf 16443613413) (lf 16443613413)) (lf 3375377)) (node (node (lf 5838921751) (lf 6641611578635998052380) (lf 5838921751) (lf 5838921751)) (node (lf 12416614568) (lf 12819185706) (lf 12416614568) (lf 12416614568)) (node (lf 13429788193594314358828) (lf 11946033202) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3350935)) (node (node (lf 1319067) (lf 138549740404776) (lf 1319067) (lf 1319067)) (node (lf 1630279) (lf 990900776048754758) (lf 1630279) (lf 1630279)) (node (lf 16309182643) (lf 909828284765143096) (lf 16309182643) (lf 16309182643)) (lf 3375473)))) (node (node (node (node (lf 1138821) (lf 3375485) (lf 1138821) (lf 1138821)) (node (lf 352291) (lf 837764096744439852) (lf 352291) (lf 352291)) (node (lf 12175328519691862294538) (lf 6567671468958578475016) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 138554908754100) (lf 7748524331441874059332) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 5033287691) (lf 774698305040252944) (lf 5033287691) (lf 5033287691)) (node (lf 1053944578930204810) (lf 1080963974181027894) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1126020317460381850) (lf 107761535320076) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 1007711)) (node (node (lf 79724123619464) (lf 98960341893144) (lf 79724123619464) (lf 79724123619464)) (node (lf 16443154581) (lf 860280996443275272) (lf 16443154581) (lf 16443154581)) (node (lf 16577781927) (lf 7748542319452104507412) (lf 16577781927) (lf 16577781927)) (lf 3440927)) (node (node (lf 14698127515) (lf 85767544635420) (lf 14698127515) (lf 14698127515)) (node (lf 68723570860085) (lf 14765514844) (lf 68723570860085) (lf 68723570860085)) (node (lf 7449731119) (lf 14093533244) (lf 7449731119) (lf 7449731119)) (lf 3162443))) (node (node (node (lf 4630683653) (lf 1597464) (lf 4630683653) (lf 4630683653)) (node (lf 56628540203047) (lf 9297969756748374245422) (lf 56628540203047) (lf 56628540203047)) (node (lf 130855776862350) (lf 93467615510536) (lf 130855776862350) (lf 130855776862350)) (node (lf 13872528070710259417144) (lf 9002956972751445442630) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 9887580933094851559428) (lf 1080943082922835984) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 61026049777679) (lf 1135009369001230394) (lf 61026049777679) (lf 61026049777679)) (node (lf 2105505) (lf 7748515293456293724172) (lf 2105505) (lf 2105505)) (lf 8658067569)) (node (node (lf 12013756563) (lf 5637668888) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 1098983321566609416) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 132506789388457) (lf 115459861659686) (lf 132506789388457) (lf 132506789388457)) (lf 3391789)) (node (node (lf 85837127537679366701088780) (lf 6862963506918730334248) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 532543) (lf 1098983324385181746) (lf 532543) (lf 532543)) (node (lf 62129722695761) (lf 134153707094086) (lf 62129722695761) (lf 62129722695761)) (lf 3473751))) (node (node (node (lf 4764852231) (lf 1597524) (lf 4764852231) (lf 4764852231)) (node (lf 1384489) (lf 837768491032854580) (lf 1384489) (lf 1384489)) (node (lf 133055068520594) (lf 8707664918298619166728) (lf 133055068520594) (lf 133055068520594)) (lf 68727732084845)) (node (node (lf 774704907479523460) (lf 85766202163224) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 100617462112403) (lf 13825114190) (lf 100617462112403) (lf 100617462112403)) (node (lf 1990851) (lf 97866467393556) (lf 1990851) (lf 1990851)) (lf 3318163)) (node (node (lf 83418980840616371656237060) (lf 131949449314328) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 66524279119897) (lf 860288693830090772) (lf 66524279119897) (lf 66524279119897)) (node (lf 16846250187) (lf 127554758180906) (lf 16846250187) (lf 16846250187)) (lf 3522871)) (node (node (lf 990879889489035404) (lf 819747499211669544) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 680003) (lf 891820484734795844) (lf 680003) (lf 680003)) (node (lf 7852679251) (lf 134155988795496) (lf 7852679251) (lf 7852679251)) (lf 3178857))) (node (node (node (lf 9740061023700435124228) (lf 819734300642705424) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1044936279962468488) (lf 1080962874132299828) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12618104422856248573974) (lf 9003074032256896827400) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 141304224719085)) (node (node (lf 13892706439) (lf 810742494416699416) (lf 13892706439) (lf 13892706439)) (node (lf 33538661834773) (lf 16107110512) (lf 33538661834773) (lf 33538661834773)) (node (lf 2007269) (lf 8560090972305744085012) (lf 2007269) (lf 2007269)) (lf 3178773)) (node (node (lf 18143619751945) (lf 98966515908636) (lf 18143619751945) (lf 18143619751945)) (node (lf 67624059232307) (lf 882810541734133802) (lf 67624059232307) (lf 67624059232307)) (node (lf 139104396091621) (lf 129754318340146) (lf 139104396091621) (lf 139104396091621)) (lf 3473729)) (node (node (lf 1269911) (lf 1134999473396285480) (lf 1269911) (lf 1269911)) (node (lf 12027736550504384708614) (lf 945866978798223434) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66528306159669) (lf 882806687403638840) (lf 66528306159669) (lf 66528306159669)) (lf 3506545)))) (node (node (node (node (lf 1204359) (lf 3473789) (lf 1204359) (lf 1204359)) (node (lf 15369347241) (lf 1080958476085624876) (lf 15369347241) (lf 15369347241)) (node (lf 1053955576127045770) (lf 9002641686692668473352) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8121147479) (lf 8707773037675025088580) (lf 8121147479) (lf 8121147479))) (node (node (lf 9597722763) (lf 810727103401459728) (lf 9597722763) (lf 9597722763)) (node (lf 59927477723179) (lf 102262634971194) (lf 59927477723179) (lf 59927477723179)) (node (lf 68725718605853) (lf 120955675049996) (lf 68725718605853) (lf 68725718605853)) (lf 2105595)) (node (node (lf 1204243) (lf 837769590141796376) (lf 1204243) (lf 1204243)) (node (lf 30239992635415) (lf 860285394489851912) (lf 30239992635415) (lf 30239992635415)) (node (lf 66528037642343) (lf 8117513229723985657876) (lf 66528037642343) (lf 66528037642343)) (lf 3162407)) (node (node (lf 14698111115) (lf 113260167282716) (lf 14698111115) (lf 14698111115)) (node (lf 35738221977645) (lf 15838576703) (lf 35738221977645) (lf 35738221977645)) (node (lf 16175194319) (lf 16375513148) (lf 16175194319) (lf 16175194319)) (lf 3539279))) (node (node (node (lf 13221568645) (lf 107213658521640) (lf 13221568645) (lf 13221568645)) (node (lf 100617059377319) (lf 11677466670) (lf 100617059377319) (lf 100617059377319)) (node (lf 184723389923344) (lf 97865662087176) (lf 184723389923344) (lf 184723389923344)) (node (lf 8389615675) (lf 9003056064037875679324) (lf 8389615675) (lf 8389615675))) (node (node (lf 9887652997286160605188) (lf 9664380944) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 131403384971431) (lf 14630469696) (lf 131403384971431) (lf 131403384971431)) (node (lf 942181) (lf 9002893890470824935436) (lf 942181) (lf 942181)) (lf 8657969217)) (node (node (lf 1220629) (lf 13825064984) (lf 1220629) (lf 1220629)) (node (lf 31339772813337) (lf 9396019212) (lf 31339772813337) (lf 31339772813337)) (node (lf 1925227) (lf 828753594928267302) (lf 1925227) (lf 1925227)) (lf 3440943)) (node (node (lf 85837127663781805736230924) (lf 774711500656181288) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564859) (lf 909832140437930040) (lf 1564859) (lf 1564859)) (node (lf 13577380161132323209296) (lf 14093533264) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3391835))) (node (node (node (lf 11208302727) (lf 16107724912) (lf 11208302727) (lf 11208302727)) (node (lf 57728185999369) (lf 9297996781644673400884) (lf 57728185999369) (lf 57728185999369)) (node (lf 64327672045651) (lf 828737103596027912) (lf 64327672045651) (lf 64327672045651)) (lf 68727329366077)) (node (node (lf 3154255887) (lf 85769960259608) (lf 3154255887) (lf 3154255887)) (node (lf 133603213631667) (lf 13825409102) (lf 133603213631667) (lf 133603213631667)) (node (lf 7852597349) (lf 108861583835156) (lf 7852597349) (lf 7852597349)) (lf 3211529)) (node (node (lf 85771907383428) (lf 92369446043676) (lf 85771907383428) (lf 85771907383428)) (node (lf 66524279021593) (lf 81370236452884) (lf 66524279021593) (lf 66524279021593)) (node (lf 1941613) (lf 7453367404769078444074) (lf 1941613) (lf 1941613)) (lf 3359035)) (node (node (lf 778273) (lf 92364614402088) (lf 778273) (lf 778273)) (node (lf 1728707) (lf 945863680263340100) (lf 1728707) (lf 1728707)) (node (lf 16577896691) (lf 7453376416366379712562) (lf 16577896691) (lf 16577896691)) (lf 3342697))) (node (node (node (lf 9731907719) (lf 1080943082922508304) (lf 9731907719) (lf 9731907719)) (node (lf 58827026571307) (lf 837769591886659638) (lf 58827026571307) (lf 58827026571307)) (node (lf 104576584825608357357961242) (lf 7453151215494289850380) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 9445872513900345131228)) (node (node (lf 9346855575561) (lf 11543085080) (lf 9346855575561) (lf 9346855575561)) (node (lf 64325524332597) (lf 981897974504931406) (lf 64325524332597) (lf 64325524332597)) (node (lf 7986815079) (lf 8117396136133673811988) (lf 7986815079) (lf 7986815079)) (lf 3293461)) (node (node (lf 10330428896601853558792) (lf 9297969746852769595420) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 94905178124557991190806554) (lf 12819251250) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1135039063399416036) (lf 108863999754296) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3178821)) (node (node (lf 1564815) (lf 1134999473396580392) (lf 1564815) (lf 1564815)) (node (lf 1630405) (lf 990907373118521426) (lf 1630405) (lf 1630405)) (node (lf 66528306045013) (lf 1044936275599687736) (lf 66528306045013) (lf 66528306045013)) (lf 3228021))))))
set_option maxRecDepth 524288 in
private def p26079 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10761ee841c88370f7420d433187820cc219ac3c106690cde1e0833688a70f7c2294389877e0e221c1c3bf07050e061df838088ab0f7c22a432f87820cba199c3c106650ff61ed83fc883f0f7420f442187ba108222cc3df08b1396e1ee8e5a9e7b0f6c79e4a8b89e62a2a76fc4f71dbd3d6e024879c9eb3048c168874702a93d5e08d806304a11c164068704858b0934129851305893d5601b83e89ea705547a8ceed07d11ee63e487b88ea720343a94f4f832a073a7a6c24d049e0054264822e9e9718247a4c3e91e8f1e1c4014f45824624ea7a1c6ff10053d060318f3b04a13cfe27883ec9e7b01ac28c83fc9e7703d4078802887d30f441f44f3999ce36640d68c9e88af0f7c22b4f37899208b279ac50f1d9a00541294f33840e0e3c798c1890371388e2338e229c4b11bc2338e249e5f067c07482008e271df43894921831e1904223847e91d319241c1483f8b3a166c26c480b901a202a41ac835107e23a41a388e6907f0d741a689d4906b0d7c1a5835b124120ce41a883306ba20fa41ac35f06b620d2796c50f0a793bae27c8eea9e5704743bf4e2f9a4a38bc2328e3c92770f4401b81531dda0fa222bc5ef08ad23c649d88f093233c8c4cd8991071a25aa429c6c10af61a02420cdaf19da11946e744578276115a41cc84110a60d6441c4f239e4628841c78a169517010c157822c870b0efc1c249d7807a017c04447338ede1cca49dc93b06b20d144eb493b93c60d24545492980960fb2478c92911e20d0c49d4f2982621162793c01f01113c9628b85130d610b4610c82d09e470e641d28a9e9e430f7c09884569e3f19241c24f1d9586269c1c78aac9d4f1b047534f1b87be115a78cc4f3045a15d426c4f178a02015429480791e2b1f74371c7c70dc53c4e6db8dbd084e371a3f7c50f049d1cee2df87ef0e753c4606f82ba870f0efc1c34f0f877e19241c34f0d8ab602bc14b4f0b841e032c08c42c787860b1a784c4f7061a08c2647cc8f192a0a7c6514f0789c214a2782c2c31e0716a42d284d887cb0f441f24a67842e02441404a5389c20fa248ec2650666095248acc41020a324a19fc33f122a2474527835d14a524761a2834d14cd245619f891d122a0d1c48b4f01808e057277fcd3104ba36aa77ec03507d53bee1df85e10bca0e0a77cc217013a0a021f5c4e507d51e1e3e387869def13e4025822e9deb13dc30a46ff8f8e1bfa779c04304513bc602182309ddf0f440d78e8f1d463bb63c487018ede1c02775c04b0459398628c8e609dd3052c0dc4ee781de10d2772c593077a037c15c4ee381da0462770c6b907951a2606580c50d12018c0144edf862e3b5276ec3d109ca0f9a76dc0911d393b66271865f0ad91d1e08e86f681af084c06b411d90261d1a08bc11d03e6045a76bc3111dab011c1174ed381de045222dc13b08b50c861dd83209da300c41f380751d9f1b7c3c04ecd89da08b2765c03107cd3b261ed806501f20ff2763c3251cc13b160148e6705c20cca761c4ed1d830aa475fc04304593af6052841c9d77209c39d4eb983ea07fc08a470d90361c3275bc6450c86136206bc0ed0235034e069801701ad3ad6052841e9d6713ac29e4eb183c6042a738c0f91ce13abe05284209d5b13a42a785829d570104741802886f719040c7837a9d530efc3288ea78b361ac2752c5ef02760ba20ebc5df0c3107560ea81ef03ad3a662638e990ad93a8e17d846f0246055236fc8150dbd3a862d085ca9d3f1ec441387029d3b00b408280b89d371b243bf4e998fc2204c3e54e978a8e0a842b44e9587ce15b4749c7830fc720143f14e918cbe182a396ce910e591b4e36988010c151e5e3cb8e9190261dfa747c4e7006e11bc1f54e8d88ce04940aa46fd8fda1bf2745c16d0c3e060431b8e898e121f244074e878b3e172a2e7c5a1058d15be323849282cf13b4115416182ce00640b0456b87ba3a1a25ec56f097a15aa2e4c5c90d46173a743c55b015e107a742cced061a335a73fce7f192d1c963288382800f001c00287249d0704b409582009d030c4413282289cf71d1c40987fa8e3f39ec38f4e7f855e36b2738c5ab086939261e182c48d1307040e380c5040204ac72446878d0e1a7c3444e49819e00a40e081c71c91002600480031ce11c962ec82d08db71b6c3924e7d8e461e4e3e387929cdb39b439647ef904e1fba3c5c8130f2d1b26364878a9cf7204c3eb479d87b21e7273cc8130e5939de3c687988ebb1b6c3ae47ab8da61eaa73ac009000239ce28083f48fb314a4366c6cd0fb11d36369874c8f1b1b343c64e718a8a1052737c56d0f2e39b640987e08e432054390479d89ea0fb2160c3c305811b5e36b879c9cd7204c38f4e698e961cbe402872e8de7140c29445898fea1bca2c2c58909961612733c17302e200a2732c1970925398e2e584e90b99398603582529cbf1d7c4138816879b0edc1e6461b816a042230bc61b099a185a19ec33d06a60cec1a789d6867b397c545833d13c5397e1a0835513a90cfe72f833f06ae0d04490433f9cbe2a2c19f893a9cbf0d4c19d8351125139760f881f703a5396e0c9819708413966234845d1c09395e42e8e55888e216a729c6a50d3e06541c24e519c9a0bc4727cd9d0b6e366a726cd770b6e35d2725c0631c93019c1004e47808a0fb2722c04102c9390e151829f191d) (q (ReplayFast.packedGroup 6 0x40ce3138336a063188c0b783229f7b0ec413d8fbca05f05b430f847483770e740dd502d9cce00a416b83329d57028c755502b81460352814c34d02d6188419150278c3e18ca09cc191039d04d609c81350401409600a801d01a9408e25384b887f703dc2cf83faa04306541c3501f8b5603e421b501d86163f1a7fec37d079a1d843b9473981461a3a39acffd07cd1a3e2a882948903190424042a584f60e3415287350e723aec3bb82b90d1e0f3280dc1951e3d40662f286189dd3062c24e8ee89d63081437a87111d61405e0b7862303da1d54190424981ea092416347198e32042a80ac053047540362d5900ca0271a9c3128f210925404609782e48eaf1d5c34e500f9e760b1a248c3df07ba1242806c0f9058d402e0ca81d0a01340240c0479f8e2e1e7a411c19b040106ee0c4863f104606ea804c7050e293b1602985031d89401e3898668a00b1b343e65003847e0b0c16086ad03fa0cd27b0c0f91ec1400605c8fff8dda1e227fec5291ff71b343c04ff9855a3a827d4c2111f713cfe7d483ce808b011479f4ecb9d9602227fbc1f902353fd63828ff38eea0f3a7f8c197094e074a7f7c03b1fdb04bc0b14feb8996135430c4fe989ee08aa7f3c03d09e608c21fdc3fb086d3f960a381b69fc701cc0864fe1879a06ec7efc7110ef13f763628fa09f7706247dd4fdb80da06020c9c191032600a27ddc39d1f753f662f18f208e33162438c4fd78d421a9c3424fd58dda1fa27e9c12f1fa301040b14fcf8d8619243424fcd874e36727e5c2691dbd17a62f486b09f93165c15c4fc7808e08c236bc4150dae1c6a7e2c03501793f0e32384a50d093f060c4838f03753efe1d486b907993ef60c48fbb8c7e0df27dcc6c509713ede2a882929f6b1ae41e6866b1f6720043b94fb184f60df27bfc6c31efd3ebe16082c70b4a0a5a7d6cee51d761bba7d5c3cb1f533d9c0c04fa79cce0cd27d2c653092d3e8e2d08fa18a7617327cfc14702f93e762bc84d89f37032406180289f33037c7ca4f978082033a7cac3cd1ee6042a171c64d05c53e4e075811a85c7066417183889f23021c06b48238cd61c4e38988229f1f021c08b4f8d8a761722240c18f09013e2e0768f0a9f13017c1284e9b9d360fd27c3c0ef086e1734202c40502353ac675881ba9f0b143c1284f839ee60f327c0c16d03013dfe10884a909713df6279822a9ef707e408a449f8316127c31e84809ef3051c0dc4f77840e3dd635f83cc9ee71bd43bc4f7181da39227b7c3cd054e1ce43bb4f6d807a08ba7b5c0ed1ec516fe3f985be9ed3029406a47f98ef61fe27b3c7090ef13d96223847e9ec716847244f618b5639227a5c7ab0f093c4631e847e9e0b1e1c38d47338e661c72777c0471dc313b41174edb82da05f2768c3fd08193b2e02d805d04013b1636a871a9d4f13a429e4ea383da1f5274ac59f086d39ce00e808894a7139c7a5492189d23cb248ec59f0b8923c6070810c9073167c2e64835807a08a2419c46319b920be09d85ef05d51a260208688905b2474128482b87823b12414c3d11d29209e1e18f04904b0f44768461b840a186a40dc4ad124120660188a528c8b19147534815906620e21f6c3dd07d9204e1de8f10901b20d44784805876e3b821f5c3d107d51fd61e88eca8f9300dc77747c785423b6a3e1c3d31ce51df601b8ea2859f086416743cf876e0f3a15cc3bd05710a0610b828087e30f4c1f843f787a60fda191c3bb064508ee10a823a8473085411c423d842a08f215dc3bd057510561ea841485a7086416943cb876e0f2a1e4c3b707910f1e1db83c687cf0f441f343e387a20f8a226c3d708990fce1e983f287eb0f4c1fa444b87ae112a240c4ad090110ae258842a8e2f1df438b477b8efa1dea3abc77d0ead1d163be87448e171df438541ed8f9207b2388c7c90e211dbe3e487c28deb1f2437a47098f921c22009c76f00251db63b7876c8ddb1dbc37646e58ede1b923a8c76f0ea11b563e386d48dd71f1c37547f38fea1fca3a0c7f50e811ce63fa87388e531fd439447b5901a1ed2400c81b10311efe40d87be8f5f206c3d7476190361d8239bc81b0e6d1f4641387d08db3209c36c47bd904e1ef23d8c8270f611d7e413875e8fdb1fb440047c58fda1f123b5c7ed0ed51d6e3f6875a8f4b20143d2479b900a1e6a374c8050dd1166640a85988f4720543d14759902a1d623e5c8130f951b1e40986c68f4f204c3d3469d905e1a723f5c8290d391f56416869c8fa720ac34e47d1904a1a722ccc7eb0b31131e3e884c68f9f1f3c26347cd8f9a131a3e5c7cb098d1c763ea84c68e371f4c26341ed8e3607b238cc71903d91c5e38e81ec8e2b1c5c0f646d98e2a07b2009c6d900251b5636a80128da31b4400946cf8d9e004a365c6cb00251b1e3638012809301247ae437f87720dfa1bec3b906f911fe256847e88eb12bc23a4473895e11ca23bc4af08ed104e1ea8412882f0f5420b441187aa1042227c3d7089d3cfe1ec8f3e9e6b09a479a48e9877e23a24ebc26713ad391e1ec8e4692530f644944f1f877e3c7a794c3df1e513b1e28c8ec69df3152477c4ebd87ba3af222dc5ef08b53abe1ee8eae9d1f0f44747437b87720dea75ac3dd1d69173e1e185ce8e4b0efc3924e81808e3a02161c3c305850b261e182c89ebf0f747234f5d87b20fb2211c3dd0845) (ReplayFast.packedGroup 6 0xefc1e08b5884fb2e1c13e8ba0962f0aa483d427d96da09f459e490b877e0f04185901084fb2cbc2799081077e2a2c1579073203a0bbc182827d169e2de45b98b75006e11bc092890b1d1a054c0bc8b1704e62dec3168f2292171bf43c28e8e84fb2e0c5c2907305de0abc54583d1077e2d4c5ca803708de175c092827d04e62e6c3168f230c123d0c0aa427d96a6093410a83c107862c6c029817902a6243c37b90750d8e23e413e890a96e305e449d4b6d96d6139c5c34b6b877e0f045d18b598bca0c341734b578a8e15a25aac01d01a12cde00c8023019d2c961f48e930ad12c862328b94963f0f041b64b1588ce175c748491f8c5a18223e1c0771e2a149a3cac7170f7640ba399c37320f9002621380091cee39d225fc5010a4d112673b841487ef178c78d424d96da0f041e1824d04d21fba13fc03107d23b3c03b424d92522db45f1824d04ca2e0a126cbe304fe2e6c25f904b21320f041e1824d049e3d34850804d003a132426884fb07ee2c945908b1f1dae247c58a8b37006e1e521fbc3bf07860f0412784d1049a007414c8f4d05de13ec264804d21422f8c13f829b097e42641fb8bd517762eb45bb83d31dae247c10c8b5917d62f3409185d906e611241698bdb217a1d3a1fbc3c30782093c268824d003a13ec269801f009a42847a68be304fe0a6c5cd84bf213200c41fb87330f2a1f0c2ee8b5507860f04127824d09a6007c48f90ae8f8708641e883bf07860f0412784d1049a007414c8f4d05de13ec02690990f860fa43bf86c9023a1f2c5ab891f16d62df45e9812320d92d5e1df83c305322ef45b983f50a92109420f8bbe8f870f0c1e0824f049a134c00f87c316ae11945aacf1b17811c6e3c9871a8f8708641e883bf07860f0412784d1049a007414c84fb09a6007c48f8b6b16fa2f4c235846506e63034603844908b2120c5fe479585361ccc1e0836d0be60c62399c21907a20efc1e1829905de0c4476f8bbd16e62f2c5dc85d906e611245df841f084210943e187950d921d443bf82d307d204a42348bc109062f0a224c5490e663be21fbc03121320f441df83c30782093c268824d003a0a6427d84d30992007c02690a117c612fc5d78ba716e23b5c48f821716aa2edc23783e90efe1b241fa83f7084a107c5d88549013a1f2c363844917652f8e1e08be31019303e12f80310f121e0437286cd00f20d347834be384fe086c8634b8b87820f0c00a821d049909fe5cd84bf170e303c1328b8321322f8c6078c111e6e095c5b2827e947b0d341ae8a0c84ff00c41e883bf07820f0c5c58b6f0a02432c10b817916a62fc45d1833f0c5a0c2c783907916fe2e1436685d906e61f3413f8a3c9e6f00c484c8c0f04ca095c0238b8316a643045c54c0f87820f0c1268015181d30468258b1a981f0f041e18f37049d2f8e8258be300622c6a5f8c4f7062e08c25f1c6e5178b1e241f34bb589a2161a5b2c3bf07820f0c1499095052112fe86e8be309ce13946088c0f123e12fc5bd8b2f855641da48fc3c1078609941898f4c897f43745f184e7182242645f8904b165e00c425f8bc5123e42fc5da90c317a1247e5e28b2f077e0f04177830d062e2ed45e88b6506e605e4091892d123e0b4c1a1874f0dc6432a86ec4e1170d430e17890c2a097099c82550db8ea61c5286cc4d10afd435e277861309aa15fa86ac16d204e434e744817ca1a30d0c54a50cf8a9e3ad2866c4ef0cfa184a4e6c48308a5272e4e689ca9e8b11bc7a250cb80aa01e2864cb83218f0f0419f50c58c5a29ca861c3bf07820dcc52b8a4d068e29ca30ac4d50c2942f63c990bd083d42861df83c107860934127801f2141430602a817900f142fe1df83c107860b9c17284d3003e095285ec42507e942ee04880b8a1731b3429350b78d9242d63bf83e6a1671e1c1f350b18ab602bc14c492989f224a2857cf1b180d40168028528a15b151c3e550ab8dfe0552854c5490829429e4a490a3a1462a42852c7b908ed428e1a2834d1585428626982eca13f14fc75a509d8f561e4284dc78d0d9521de43b834710f12ece78d8bb2a1330f041e190978a3201ac12a509589a2007412a50938a9e3aba848c01d019d423e7ef81b8a11b14041f8508b89063aba844c0931d39421e04980bca10b13d472347558eaa1c240be50838bc6184a840c3bf078204ec2f782eca0ff153c2bf507d800600141408e6905a52a26569834d1511243e1df83c3125a243c13d88fca0f70efc1e19062a0f30f04507ca21068a283a83bc3bf07863eda83ac347068a054c7a18608a0e713cc1578ef0a0e30e3c52f482989ca20a2837c3730a8e299a836c37305a541ae1e08368a0d313ac30c5067839a3912832c67d0c2d00fe278803e92e725d44b9839112fd418e0518290a0c3140482fc05507ed41762808f06a0b71774094844ca0b304c40b1505789ea00fa82ac3bf07820b9c17284cd003208ba01fc03f1eb9414e2ec8608a0a3178c79449cd939a0d0c1a48916939b23941a289cca09f00f4826c4f7045d412e1e083c300be0932824c5930b79411e1dc863f0fa1411635f8f95841a3e522f4c5ed0bd119ae31f866aa0871b14820c213097140fe72482c7050e090c26c503d83e610d281dc6a10d5a171a81cc61f02da11da81bc053006201e476783e4a06b03a407580288c37186c7b9cf73079d))) (q (q (ReplayFast.packedGroup 6 0x40c60a2817c8eaf0eec31187572061461e2238474952f0d741a28a96a30b0b5478f518385aa3c7c0fb8336864305ac1905181894a12528bfcf3d08190c8e3a98322a2bf01548af84bea2fb18841a68636826f04dc100517b8342066422c4bbf83023a2431941bf8d521a8c34241bd837a07640df41838d521a8c5df417f8306076c0bf41b983c206e2764cf3d1d920b027fdcf071ff60f8a8bcc6bd1f5545de49c835715a545d61af89389f57082c7d55173814a03428b8c26f106945be2b18ac49d9f01ac12843299d9e01f2033c067065145b62b189eea2cf014c8ae471f81e2459a293c50321861c7c2934d278e0a1d4c405832102fa0bec3194d0f9a1e348c6934ea38c4205ac751516b80be017419b51698db63d52194c32904a523e61a388f8a2c3084c26584c901ae4582836d06d0ee9459e05182c0a2cb140c29342e9825e0ba28b1c1fd0225458608d80ef0b59457e78a8076817f05244b340bb817e000c05d515d806201dc8adcecf0fe945660ca8384a2af18845d34a1990161fc215fc2bf0b5928065008a1194220e8c1c58a18942328441cb8a22a2ab03b4107811aa2a7028c0685151945a284c1c88a1a96db09f40aa4a0194122db4500514f841e073a8a6c11d05a5452e2ec812305a5452673a83e6a28f0c141c25145808e0c441145143824644228a0c0ab052941e6233907896e313845b8461b841a186a81fcf03207d405e25790169057135c415491f89be247a58ac30316292f462718bd097c700b45f14f99841a3e6289fc4e507c53d562708f54981b00cc606513d806a0fa289dc4e516ed41be14f906ea24305cc8904f77874a3dda5e6c25d1799408e10890229f7f081c7df4ff184223fc277ec3d11df920661e88818a24b00f48924739855a1ce289cc0ef1d2944de0f781f9023144d600d883ea26713843fa513189061082897ce8302c944b6284850b0d6144ae2f283090c310c863108320a253129c7d451278146027c724512584e63b32891c6ad0d5217c441f406580ca0802890c2450669447e10780eb0401348e234846f1a4544762818238a23703bc1005119841605f288bc3db0a323ada88ac207041a082c4375113a22644545318145126d44560a58147122d444e46b89750292265a888c5a309b1443e2f28612a21b028c14b510b842604627e0c2071f812b762138adca2131764168510786120ba2882c34905a1440e27b83130455440681390ff8f62201a87dc4f7062643ea87ec4f70626010c87dc265045d43e627b83130c31430601790c0a1ef099c82750f584ca3bda879c03707d21dfc08e812305a240a449d50f18f061f8c2b250ef89ee0c347b650ed89aa13342c350eb81460a5223dc45d08f543a679e8276a15b085c26e90aca1cf05f47b383caa1cb3fec78350e39ff60f9a85dc7890dda42ea870c12f02b9437e213907ca1bb0fa4863cfff0179430e281805304ba08e23cfc551052d10ae3cf842aa17f01cc05b50bd86223f1a85ac12f05d542be3c590b4978b00d405e86ed178942ae2a88580a14309bc7b6509990161f4a84ac1ad12f141f602c850707e941e62eb8f431d19015e02b86c6a0ef1ed438a507586be3a2a369c6d30f092ed62648bb48847139c49d40e5815e156c21140e381c60394363506d901618da82ac4f71de1412e0a98f439e86182a808c333066a0b6412384d89f93039c7e44bf1808e2fc22dfc5bf079d1b3e37486ce8eef1afc1e445bf8b7e1dda7f0cfb30cd13dee2798ed49e9b04bc7804f37826211525d9c5d902460fa43bf87890f0a04743808bb288b70f7c22d4f2389e63db2782c65303420e1a748c3a9073a24b273bc545164b139459245db8bb618fc16947478e8e0b4a73acffb0a4d39be09a8f1a982307bc7bd4c0d860606b47464ae38c8e123a23dc47b15c5301e2a8858297fb153c20f4beb8ab610825f1c105017d2f6e04786c697ab1d5c19144158126151420a4bd38a0201541fa4bd186062c540d688030dfe3a32533c5470542299a192c32504a52f362819014979714042944bc3864a0ba25e0c6a70d422efe3088680977b024c2a28e6f08290a26144819d07012eee1879018977301040b28bb7804603525d9c7ed17630b4c3be839d0c152ebe1e58b6b0c652eb632b8659174f1f44403863696fb008c0684b7b840e3f825bcc1290bba113a5bbc5450ad92dd600782d296e7151c2b64b6d8722280a5b5c77b10211c7616987510e391da608e876896471af431988110ef60f3a52ac6bd079d28de26584d50c2525c61df83c1149a293c1c78970930b0efc1e088e7930a2a0c1c78a7c908f048c01b81530e8e0b4236dc6db0f110b9e0bc88e68533130c168427d8d8e1bda11bcb4f1746242c5a7827d16d60f041df82e709aa0f0c172802305322c8c5a985d1023e157c5b690810d561a94340823716ee2de45b98b74846f0c042a382370cbe2e1211bc24d042a0f041e18a3714d229544238237068e1f2c3fd86069647242c5a983bf07822dac17282e709aa0f0c01182990ba2047c82a827d169e2db48408b87172a11bc1e8855f049a085435586a50d022dcc5dc8b7504de09c42a38b2317a220642818f0496e711bc01b83bf0606197c58a8a5f14d2200c1c790aa96d72dac13e890b16da42045c38b53172a2e141778b1510062d663c38e8e84fb2d3c13e8ba2969f) (ReplayFast.packedGroup 6 0x48e24e9c6ad101a205423f83350a263c624adc9d3071e256a929c2d511d10afe28982bea4a331046c4825d1a5906e60a381b8a34713b4284518f8d521a8c1868680a1531aa435191a2a0f31fe491545bd9eea1fe42de4a1d813a42a250aca1d12ce0e3c50a4a9d88d2294a54bc4e7035a41e249cd1cd0d522a742d7859b0b3e2a5c14d857b10a63ad48428313062e48541ef88151b0a31046be8d8b1b0224e466c516191d627b41ae89dc99fb33ec680846319f92a5e54e8a97239a463c75f4a97953a3fdc8de9161008a17042cf8a96a2c31abc88fd11f204924ee092846512752a768e691610a122a72927c51304a138166ec846f19d531b60188a5298ab315423784651c0931566fe84671bf130c62eb85d918a930ae6368c291856118c6184c6d98da11bc2328c7498db31cc2338c6ca49b16dc626524b808239da924c84108ce11bc6d3524781de4916109811a976f00645db522d8bae182a8e2c523244d060e35486a30d02060c307883e9d5f0e3c8e24c5f9bfe350412e8c5e8b47168c7578998924b0d1c49243298fea00c419451f9806e11bc5294d3380aa014c6994d4980aa014c6a44add8b6e2b728e6c08723990a866a682a11b39390e14e8e431ab147368fc922d239923de47b88fca3f346f408b821323f2086c11080d4a38b06245bd4fc9844200a2542c34d150923e647b88f91209237e0a38203069a4712469c8d311bd1d963b287411f91490e105835d2471489e35e9227079d49061cc8a98a47f1abc91ec13508a948ee1d2838f1425234e1ae88d29a3f347c2318d0ca4731afc1e75237868e0d744915235994218b46525233828e46ca2dec6bf0b7948b691685c10b3e16743579233010e3fdc8de8117223e01147685233a45a15ec04391bd022e088406a821323f120ce4198ce4a463088c10d8582a45f04bc0af522d8436152c11185829fcb080c7f24a19943216ea3f9c7f30b7548ae35f85baa0231afc2dd87f91ee9261e1b29010833b23a40ce8f1e91bf261c1a288dea433082c10388de8b5316a4915860f243148ae35486a30d02060c3078f02a4530e5c54c522796d618d2912c8bb075e226a911c05904753de62508f78a3c7478c7dd5221872a0e5c4ce521f96d6409a90ec20b0406221a90dc045081948662a592178afa136290ac6a9240215ec0c1883ea3d72cdc722467f894a19fa1a8d1eb06a222e41ab887886a30d441a98880a3d729cc44d835d10e922ae55f84471579229e35486ad114b0b548f5838490ef229443b835d069a229a452c8b911020d14455488d911a0e8c1d48882911b22341d088a4a42707bc25c521185b217c2848c0152121483e1c48336a41b05640e745378a6e15e42e448d391ae0d1c469520b89de15fa09bc133026d473635486a32399482610980ef0231481e199826b066d48161c8898a9cef04c40af4a9d9fee46f408b86af0426458408d911b1c8e03ac54bc40d14cb14441fe499981de10ca4bec97d14ca2a741ca8998927300c42328e76924f249c1a3893895132a5c5445121a24240b28bbd17714c9458e0f89162a40720b413b52018c1e214a8ffc4d905c23e6a8fec38b07420e8c4c951bd83e246f255ac2af022d29760c581891569263e7ef81b492fb263c4be838f14b9263e1d0838b131d47ce35786a90d4647ca8fdc553083d47e635791f78142027c10040fb802a005c07d4639814218e28fac0ab040147ce7928254a3e3187c8d851ef84aa005411851ed838203521bdc2cb06f53fde0f78ff6a3d707dc19951e9808203548f3c02302bd47968ee811aa3af0d348eb438983e20e228e8c35d238d1c0e8e88702a3c7397c33551e1888e46ca8efc0ef010e046a8eec0e901a93ebe3dc8778803b007407a8faea3b716848d650d3a1a618da8ebc6b523ad47662b18a74a3af080c0a385fb23893e7e1018f9ea3ab0b748ac4d2782d618846934ee987423ba28e9c67d0b0d201610383a9100a2dac8d451d183161b628e7c40b022d47362548684a397134c26a85ac8373080c0dc83caa39307c425c51c7828e082c1d484a1100a06e63ba87790e0a1c440dc51c582d618848c651c386a229ca3b4c7690769470675f822d007a045a8dfc333066205cc1285141870645041c2419d833a0a528dec1fd02350e260fe811885bf1aa435682df066e07dc1c451bb828e46322c0c54b0b0146e60ca91b785aa0e128dac08704ed06e60dc817ca36740bc23887af0f6546c6823863f073a205c33451af8f7e1faa284c5090a7946b62a58582a223169c88851ab85ba0e128d4c6b50bf618ca8d3ce8302bd439e1a890e6a34b0ebc4b14e899d124462873c20b21cd24061b28900a3470c4c3404901847e2402873c1450742439a51ec04102bd283e35486a30d01240616c833091ef28f4507468d87be17bc26c4639838a035223fc2d90665063e320818f08fd02fe05f88f71202052c46646358c721a3431a51a18c3e18da8cfc5fb204d46762fd8668a337029c14a519995f6180453a496f8292051c4b74fab82da3eaa8cbc60314e5465600a801d041e03528c9c06d07de10328c8d19106ba0d4c47b519191fa0d5c501518f8a6a17227abcf891ead46368698632a317008c00f80faa31305bc23a471f8e3e3eba4d6d189135a25f28c4c145028e29da4d6c149135902fe8c480bf12c146260a28147140d)) (q (ReplayFast.packedGroup 6 0x10fc5b18b2d02620184014443f895a12bc949441388c62d6c5f6441192522e9426f84ad095e2e242088451006a104c7a58bfb180610fc9498c0a88a32e242088ba509be11442318f4b089600c43d48b330f1a42342018bf488a32d34601843f18164a64237918116d110fe26f8499253d1046208843f006a0abc59f443f974a137c25883e70efe1e0436487a3211a10fc15784508a7f1b0c3414451967e2e3408284031639104e01a90af16c1104626d8ba5096212bc5a592a1082610fc21e80fd0b5e160c29f84d50a9e3dfc0698411016a268a208c4df096212b45a484110f161dfc59d441389be12c425687a10f461b243c58781211a0f9c3fa8e8f07c600ac001803508d2118c20992a50b062d745898f69014a3ad422880d096272d1c2018b1296bb2d245fc8bf723022d72952c4d50a9e2fdc7908b5ca5432e9426f84db096212b42c385850a7e13542a785af087a1e843d1878b0f02104474783e316ba118c9504ee79dce0ff2951c4d10b054a56180891e89b713e426d4bff89624a5421e87998f461e625cec01f02bd2d2e2578a2689b72e245d284db173a2d2c27992a3006e2ffc94fc469253e0f8a5ffc4cd09b6302c5b1929b0f461e041f184631e422ffa951c4f309b60f9c94fc7810f464a6c605846925314a6e25885b708794a662578ae096972e745d284cd09b612c45a580351e960f9c3bf87810f161e8c5b0843d0b6e13cc60189cd17f52d2e5d284db1696118c22587ab0f0a0f8a5a5c4f3174a2e7494d8499095e4a648468b4b08de2b8294cc4cb09b612c4256878f0d921e943cd877f087a0f9c2db800308264a625a5c4cd09622d2c21e85b718063c845b44b4b899a132c26d84b1095a1e843d1878b0f0244cc1f3800308262d2c94f92a19e422fda94fc4cb21162fb494ec40316554a6e26684db096213cc5a685b7087a1e8c3c08b3b9d1e0f8c2318b3aa527120c5754b61896212b49494b4b96ba422c5b04b3b96963c8459d4b03895a12bc5814f4b88c60fa47a5844aa533302c5a68bfb2116300a225c4ad095e175c2254b9d89da2e725f7c0a500512d6e234846f17de46045ad5297813e029421a5295896212b42a28410a11b12c4257908ca527024c209518d86ba4632948c5dd05a11a3e155868ea51f151420b528d805a01da607c50300a61dfc6078e6b202941d602584f904613fe632f84e30acd3db67b684c91f113e762b98f9c9ed70824039907492a71b147b5926f1ff23a8473180d7224e254c2a8858697d702bc5f54b7d80322df2945ce4b04a90a5e2d085cf052e0b0a07ac0f504a5465e2fd9196a51317ac2f386b0a50f2ba453585fd15cd03c60788e48852f03c414b52858a1e094a7ddc203040a21ea72fc6b50c7e3eec72f8668a507110c940c7a50f0549fe2f085df0d61487e10686bd243e0f3a93ec63d0936199293dc20d074e0f320adc15902b63cea93cc385027a194c32684529ff33dac3628ff924dd08d62cb823510253a7e0a3817d1d3e11d293bc57b0b91485e2ba9216a0070aac80152758b3e49ce36285cca27305b430f86bd079e1dd438287b51016446481784670c653d9e7b392389f0f011c1144aa39546403451d44518b3e1b041078f86880b03bc202913880fb114424b407b80fa000403d527189ce1df42ec8f42a4df03b4885526d8a2a1ac2935cd871b1619746c6526980523cec02f82c6a4cf08341e64e3d8936111c71e5265841a489a7c1c20d1f060422931c5e308a549866d28dc108d6338a925d25b1b52374c2378ce6a43b11ac6d341578c7e055a900c43b2089475624d85fb1c5d47366e58dab08ca33a2836d06d079d3ff66d48dc908ca339a7bac1f303f2032c8a7920d02b640d239ec52f0a6a3ada0eece4f1b290766354869f0b95055e1c6827b0d7e164c0ab82b903ba078c7fe41578e7a3aec3b0877106fa07647ba415182ae00140a8518f86263bda5e8c4e909a214f20d7c1af0366336a420c3db10812c562718b148aab00cc5e842bf8aaa0afa8c0c1cd24954586104921c9e9b0c2c7a64ecf8c8e4602321c643240111fe312847e920318944804321869a0c8256ec64d23a9274e28c8ece885712c4215471d84321c724a9c0391efe035249cc35906b6254a420c51109b120568b0881524c22b0a40ac35b06be24ca2d2ce9307c5144e4e98841239a1ab428985a5101a463c19845a5a4c6184449c89d3081610244208083239a1954116829b062e362c6c18d891afa33642db8037097a3a4c76e45139272274c2058403108201fc8e68513249e16942d592630c22183c26c83dd102a2b72931c6a90d46274c3404add8b92362c6c18d891afe2b746c049d393a619f4351904093a7498c15591cd151615ec49c88410afa142414d808301fa10241c489d31b1a36246a58d7d1926137c85dc03521760f9a931c939239a497a930c3591291497e01e925ca153102c2e44841908242a24edc9db12bd2aae5608aab071e26924edc9db071e277292cc38f109d49262a9841aa477286c91d8964a41f13a42c14f4988ce32da420c93900fe49648e686ad04260db44208305241d3b8e55d83a513412106771924e8c1b139c01b846f1e921832419d2491066210292ec4f30459496e92d8ced08d2337292dc46d08d636ba92cd1cd1515495e37687e9097924e649c8116a4ab144c1275079a0f2) (ReplayFast.packedGroup 6 0x124234bc4e70d2d3f7e10881d09f6706440ac81d09f4b187c1ae902f21fe18ca239c16d0e0a1ed488c846108e53de61d489729ea325cc8fe90709e9719ec33a86b09e170e748f14ee5a5021102767d28908b13a2616a836e9cdb0e44335454b8a9615343584e65899243625fac5a117e9390e78184d90aa2392246ec9ad11ba052c48d4e418326083c10081190182399a6edc54b0aa23dc267ec3af1541302e14a82910ab20e121f1c3e30a0639d2604c03507cd300e189826f209d16962d284bc814f15440534b8d89aa2e32600c03707cd2ffe01e821b01112fee2ec82d297f300d45fbc4e10a0645225fac6c10b992fce062843e97df0aa48754bed834e04840aa4be58d421ab42e64b7586e62dd414040a78f3e0a4c05382c697c3274c7b08f3c97bf167c5324bd781da0b1a156c551055a4432527c34b149d0b462ec82f505a12f267a88150975f390c6474ba5a1ca44ca5c6c287104d2e2627b822c96d72fac7b0841c80c7094c3f780631c91194e32991b696d305ac86d83208e771cec7724b67853e15b47368ef88c2b132c30a48e590ea021c472497392e647f4910898896c711a489e4b6189aa1162166c2cd1bb52d76266857e96b713bc2c14b4d9a9635a41b98d7a9697083c0e84b499512255a5a3c3bb02d61c5a59fc0e124012cee3128335066e0b641b74b339dd61032598c64d235509fe270827e96530a4405391f4964f1aa4351912d1d652c7624284529627315467e4b0fa50e465c8cc4837906e00a2586cb0d23862522586c35306ba2462585c17f1603082c7fa4aff82524a42509c20b227123e647c8a2d0722284a47cc3a7071a2aba47bc8f911ed2bf627284e109ce3902569c4e9156615fa568c35b22e92b1e4ab835915a52ace26884cb0a7926c650d8a2b06ba23fa4d5c3c30d8a1684358499f85ae0cba4aac6a90709253635e816d1d124682428c193039d20e601981ad01791ea63f48ed88a530e7454c41af835e31e40d88c9485a3140c18e825b0a521f5c735811d04760034168477b808e3b32381c2ab24b9085e10b80910d8d1a6e80087f48d2f118c89e8f4724591a460928467089f175c22745bb8cce1a542dd44b7832e084425381d087e3126c40d43098e0605f20f5c83f0b99077e25881df061212b42578afe83cf3dd478541df83ce0c241f881df1efe408c0cb85e10d3e125430984cb1d6a3fc20efc30907e217cc34d84b103be07ac348899f127e2b5c55c87a915bd079e18483f10be61a5c25881e703be1a4425784a7094a2c044d58afd129a2c745634451894a15ba0cfc19f08a10fe601c8bee86130c241fc84b3096e1b0c34f83f1095e2bbc5708b3b1662065c7328fd903a10c26184885112a90c264aa84af07f21b142568b0b15a226c4361877b07e217cc41c86170c260c242778bc893630fc42f9869b03be1a442db8b1292ab12b42578b0c8ef70fe41f885f30bca1dec36188398d3612b40ef8691095e2c3c5688b0d107221445d74839895a12bc1d483911362394c559477b87f21a7c1f885e30ef6399436184af15c22bbc59989a28ef712cc1fc43cd9f660f32216c431085a10d228ac40110710fe694c8b3f1efe2cc459483f10be60fe43548515097207bc4aa84910926178c3bd911092ab1a6c25681df03d61a4425788512376255228acb3f095a12bc2528aea87f32cfc594851507f2129442843f98a2a2ca41f884b903e607d421a843724fe0f741fc877b10a2106426c4851895a12bc568835d12a9145628a877b89ee0fc228acb3f07e212b4257877b15a2214425287a5164e106425c85df09b207cc28a84368ef71a6c594869107e217cc31988110ef6077c1e74b3f895a12bc59f902315d52cfe5988b29167712bc599cabd15e247444a14b31895e268a2f0c5e10bc63992595c1a10822115c5954b2d83422cae3298384965312bc5774b278c8e129435881f509712c761d487aa96270f3c5b58630960707c40e747ab8942401c7bc47a9828e46322d3c4eb0c2511460cd8028885b07e4216849687973f7c1e5444b87f2169c21b441183423e921f8c411174a12b425783f1161a2c0c4aa85fb161e3dfc4d8814708960d7456843f187e22e9425784510f4b1b0c25292131d9d1e8681e84b88c9f192c32784d889b7167c21a43f187e210445d284af157a4a64577894306ba112c23684db080e30223c8c6470d05136e237846d17c1112e34d81df03d61a44869443d81de10da1f8cba509b610443d08483087a102c20387a9096212bc1f88bdf16562fb4273803100aa42dc1f943f1974a10443d084830f52136c21e840b080e1e941f887910f56112c2318b888f4b2f5c3d28b2887e312c425783f107e612ec00080551e962c9a21ec7a9096212bc5f98c01087a10245f284e708c63d2c2258001162510f660087a917e612c4257840d166210f402a844b162742741f947a987fe100c2008b3117ca30043d2c03109ce3d2a3d0c4ad095e2baa3c7ce83147911465708af10bf62bba21fc01723cd10f602484071802119c5b34413890644c426a8452882310f45d2841108262e2221ec3ff174a1044209843d12522f5a21ec4110b6e12c4846878f0f4a10f2209c5b709be4a6c5ff87a10f461b243c0908d1d1e0f8c76e87f508d2118c015803516262d741f184630fea104c94e80a507ba0f8c23487f51d1e)))) (q (q (ReplayFast.packedGroup 6 0x1442298c537107e07ac2e585311cbd3e7625290408eef0d6c29187769f373a4446a839111ad3e5611f89010442088c0b88c311d55135e410876f103a1ed426b4f758c464622739c0171ce53db601c8eca9ecf3d5c8ca8250901313b44044f5f8bb2138c32f85470c161fec73c811d16e93d061388eea9e7713e485e444d824a11942264f3989ce11a432e86d307d53c662c990109e070ae434a8fb08ecb167c7d0465384f61d947de406580d201920d0c1a10ca53ba605a8f94815f02bc2ad8294978303dc014428b9d6e0a2c5e084d89d93178c8bd8f1e901309c476b47af8b6e36523a2ceb509963d7a000c001001a054a38dc71b07e914b63a288108a5702848f644bb8a5a12ec29545118a2249b2238c63508e21ebc4044e43888e3e9200dc01b1c85390600d8e409d6f006c90b4eab8036403a2d4c01b0b512e3600d8b8c87f3006c1fc464f8036193a0cfc01b033d214600d885083d7006c0f54ea3803649a20c9c01b032539b600d8f7482b7006c0ad4e6780363e9a39ec01b0e79397e00d8f9c8307006c0c149878036261a72bc01b1f91395600d92149c7b006c8904e3b803647fa71cc01b222138de00d91229a4f006c81a4d1b803640fa68bc01b2059345600d8eaa9863006c7814c0f80363e6a602c01b1e8120fe00d883e904f006c4134bdd80363c62344c01b0d112f3e00d8eb69727006c7334029803600a226cc01b09b103c62b58b6b249203c238ec1230bb21c725b1c6a90b991c3635c870c96bf1ae4736441589ca1052593c6af164d2c7612c8c0e95c717ac58e499f89ce2d8a4ccc20d2471066e1338f6c82e305c44cf407d833601f20efc1df16bd21b60ef8b9290d7077c5ee486980363cea433c3bb1d4521961a08d268b47168c21e4757895e1d5a431c35d22f1217e2f18e6e90bb0eec80b482b8c4a20aa42dc38b2441215e0c8920c90ab081c774484f9ec23b22424c16d201121163618fc2908712e40f88336859b0e2c19d82cc907b077c5e7483b9ade0dcc6a947f98d7249ea3bbd22b0ff21dda1eec35b0a460f72386c39124cd05fe039817e878f1c343b983c68cdf12647d4417b841201cc0bd466d8cde1a2c33641e78036079a41bc4e700620c7484e8831a1661c8a40bc3850702156487547d581de046a3dec1cd0f5702947cb4795898243c2332c46b08ca380a1e4c6b91fc20f222dfcc3118b2177463a44cf806220a20d7c1af1e7110461ce8a6887bf0f7c1d183a1135d0f7e53c83a912f10f7635f85be87b7082c7b3911887b3139c1f443098c46345a010c4ad0041009e3008353243d009601890ae8043051c184401b899e3dfc1ef83d910aa20f442b80270042009400d883702be051c68a43d9899e0f647bf883d03160f7c42d8ae310d6218c0138021004a006c1ed83dd207a26642198843106203641de8205106e05b43ca43df8f56215a1ecc3d907ba0f7c424841110b9135e223847503c23c42267c85710c61ef442b866509ae133c30983df1c761eae3d58e568ccb215c3d5866509ae133c309886310ca21742fd863d1caa077c43183db07be38dc602842710aa400442f885b21ca346c3dc902e8ccb0f641ee83df0cca135c267861307be0f743ea8e571c711f5643187bd8bf621923d5c3d907ba0f7c332c411109112c631083470c651246324848f8d861a02244c6a70d0510e61ad91c487e3144c2e543d990c610e435a863f09ae133c8ad861307720f7c1ec8ff510ae21742fd84ad0936216c30f8e3d07e21f043de876f0966202c40b8d1b0faa18bc332885f0b1614742af85c487b30f6441e4439a2b621921ecc1a309ae133c8ad861310c6009c1ec801b07be10e4255848910ba215c0af91d4887310e431f8489909e49648ad88690912218c0dc883a8913219425088568873456c43183db07ba0f7c24884890c3a1a9c3568497091e07e424c87ab087244dc422915b10c6219442b885510be1ad42fd84b1216e46c2248c3dd07be1a7c259848e8913456c43183dd07be1224248849709321aa43d590ff24b2219442b88550bf6397c13c8f711086165c8cc4845816643fc1dc89530b96157c42786bd040e3f040dd871110da219c42284b10b2e1f523d5c18922b6218c0138021004a006c432885710621ad41ce85fb040a1eac41b448983f6484c24c84890d62162c8ccd15b10c6219442b885b0d6a17ec25791f0a2b72b8c8ad519790a648c28c6c61f235e206a8bac20b2471456e42e8f7f22b6213a0dcc6bd0371456e43186bd004e0084012801b10ae20f441b849d071e06e61ae81b89a371aec85b87d50c3e216a68bc447231134561ed83dd07be345c68d84271a2944f62898bd6a1ff0f6c1ee90fe90db187c436486b895e12b443551398d8a172a734c5dd1cd143fe0778438a11f423c93350e5804e0084012801b106d19a631e86b90cd13de605a8b7a9df30c7457f87490e424272734c1290f2f0dcc1698e691df110562138c090f2e105204bc1950701015e04b80569ea33de47a850db8a263dc286cc20b244d434e27287f4a16f164c2c88843207a2152857d15b00f142762839222a11b1a9c340500187b60f7480049538b42254a571c4a515c53f8e1048fe2a0e31ab4161504f8d76148c7b54ae387ba0f7c5714ff5894e3fd281ec5ab07b60f7407c8438a00f07dc0f881d0a003167c2184ff5832e) (q (ReplayFast.packedGroup 6 0x1dd4382880b0bf20cd40be89b48bf305a47ed91bc82fb0d74105816b096206040be85f924411f567f3827684d71f5410989530d8a3e4c4ac826b04da3e348ef8117008a45fa4acc233049a3d5c7c28b631e491f563ea853b12b125865048961140525661b787d512b214ec1b683c10a261b04297921307e125669418993234a0d944e289c30d6a238c4dc86c5137a26fc2fd91d11c86256481189c0a34b1f5429d836c96bf28d41c88a16944749c447e49b7a506264c4dd47d5936e1f5408b85c923fa41ca4b6c96d234a288a3eac213136e1f5408d80eb0b922ed44948ed0936f26dc8fe808706dd26de948808700da4a0c4c989c3138a1ad447185c90abe2f9419c89b90416410c24c83cf0eea1dcc382880103022d7c0b48e89136d4a46043836c827b178c09e528b9c960942063c0c1018e00a2943ca8b022d4a0e94182570a6a4702941c257249349242e45281840e0f3a93dc9d308190d3e1a7835b14e525861d48960a4e3241c1c888faa4db1af435c8a349e7f05b479f496d87460e844b65269908a498a92cc9b91386238c4df8a131379488e1268f2493270a6c9118993249313cc8e050e389be1f0a769ca9b0732265a757cd4d1b2a34bc6c884491b252a361098114816307dc0588b9292ff0eac4ba83a712fd27fe1c683a513152796277861280fb00a45fe807c869327941a48a8c8a4b1384871852480cb304475c8ed300c927ee35e8eae93ef27fc47989e513ee27ec91bc35d1425245e539835f06b6245a431c16d10c5272e6a58d831a5a36042248d7e867b0cf44e5499393261722910c02f0f85473e19a8337060a0dba744c3351d120cda772d283181128765c9836c8f8709743e1499d8992134c30947999dca3b72220c42708821e6450e44879e562bfa20ec0a5090e10724c9d1cf0536488c4b744498a920274213844921bd2626910899313120e6c4ce522d853e3242527c3c109b2474c2f491be9397272c539835b149d48ae6cd8c4304ba34ba647cd4b1b160a7c6bd4baf9926362c1518d7a85432ebc1508c8e93270e341d38992a4473e3c7c6907309e60a6c29d91fd0b0e166c93948e19f36238247cc29b11f22a641cd8ac4a4430e941d883991541487e5b7829f1741486e65082a31ba9485e90d8116a42b44c441950e5876243921d5c39f07560eb44ce52138ae215dc5e789d887e31b041f851118d8215dc0f550a789c213746d650a3a14e428c91b8932a14744448515029a3a60cca3aac16b0eaa40a2906c4e90b0d481e8e98336a3db11bc2114f9380fe3e4a4b7c4ed1d7d242635d8636919f25bc467814b12113f1e2768fc68a5701042954ea9877e1ac475491ec8abb1a9c2ae91d2a40347dc06a406580ca0ff28ffd2891e3547f636085130b992d8e34f8b62935b26b446e8950a3df3f1c26690b4a35709dc27991ee96cb2d940f9919b09a24a2a4ecd1d30d61257e475895f028a273a115c229045600548d54345868a2762129c6b11e4a474c12951f588d6342a8f8cd0b08de38ba8f6c64d09b1330e0219152990f11942378cc2990331f4643846319014446888834d1505039680f80e4a3cf479c235846d1bf9479e6fd846f1c0d478e2348cfea3ab13cc60351d38c4e189426c419f833e12522abc5570d6138b6265910c858711bc2368e2c814f029c16151c597de132c75f515f83ea07fc08d4f439e8605528a7c03109c2457a456c8ad073622ea168c62d09be0b42598cc11229d0e1e1c3865116614656051881705212b5628191948e7b1b0439e8680953f2a7c1cd8ad4a36f13cc85551ab8992094a8cec6c10306171a71ec2231c7a136435386ad0ab90a3e1478b3184462cc28ccc1cb038a08028cac0371691462646288bd0bf6231a8bcc4ef23a545a62808b48a24344843c051498cee49fa73ac26b1f112d2627091489117138473a8c088f87014c28187c290fb04bc014465d8cba198c6cf486f90fa222c43a814b10dd222e0a38149110521f643e889f028a222a564c3bf05b647dc0144a898d421ab42e549279512249c5a44a9395920d145494b678a8e2d9a8adc64f0929046608c9137228704f46935123833200a2890c6cd097544461a2835d152143fe111821b0b0d43961d28a689e671284799500185ea40027f0c2a920a93bb62eb844c9d2b00c47f04d2584be4302379c4df0de52e2601e8b889a430bec8a1477d88de1df477683d89a3f008c0b14d13807644ba685cd1f1a2634842348d0a9a27117422f8d129a3f347c69240f981f23a5271ec3651c79124e20f841d0aae124a4e5c33d13953cce35a919c8797081c1c783cb1e650f1e10383a1078e215205cc00f000a02e23fec4df0ffa18220d2c121034a05522f3c4d30bce0cdc9038f88a1a3131430550bd8b6e3a5a85bc5070f9520960828824a15f1774169504d86360db2440c4cd0a7921e6440835b10f11ff63ec87fc9cf7176418e91431cf64a52598cb3109b140fe15490eb09963bc281ec2a91de540d62eb90aca05b0c4c8264f4589ce3d1280bc4d30c3106360c6885ca02345a484e4f4585f63d12807c073017540261a6834b2195400618e8afe979300dc5e44ff5806e055477683e49fc3041434d4fc98c16131476c4fc385f649c27e0c35b21a13ef658e91329f632c34561893306ae29827d3c4d5099a160a7d2c01516a914de1df86c30c92) (ReplayFast.packedGroup 6 0x1322abc11906dd154e2a985569a07340c92542e185c20cda681c48310652d5e2418454880b101401b803518f12b462db8b568c2b18549054ac786ba470a4eccd0f1a4611ac71f492b878227621a1c359068624aa48bcb2d17d50d162ba91d306891e667958d20868b144c7a542d5868a0d22125c2870495046616a8119081610242018ac701fa20540becd8b192635f46c18d8902fa00d476e85b70f061e643f18916958f0b5408c8815009b100c204840b1b16324c6be8d831b1205f46bf80351dba140401e877f0f06022436487e3009a0fd448bcd03084a15ac6a545e78bce23bc71589e08bcf2b44563451b9b16360c2db8d8887e332846748dd71aea36ac0d6865f12b10b5620482d487131ab435485f11c710b5616a8311180600f4182851b0816179c1f8838903ce442c69389171596388c594cd9f19b62c1e2378d8e87e30c4460183050816179c1b6851b1c520fc43128b0685ab046428d836d07823a24205803d17124514182822d0bce132473a8e9b226e0e2410982d516523a7a74dc03d045a132c28d8e9a9d3f0a845144e9b9ce628a414a82a09d130db401e830524de38a473980891d461ab48b5488189a6220273dcd8d19b211bc6be49af9afa33642328d84932f26344d78391132d376e0fa81ce97a32f4490745e79b36328467481ad1b5635d46eb877d19d1134671c8436889330c41634405992e00cc66e41198232497c14d803d0e06101407e88151926352c204840b1afa362427090ba82331014182831106da497c279803d0e06146c6ed92090426100c20591370712079c8858119070203a42f38bfd08a6273c2bf84d11f123abc71184489bb7376c7b885130afd38ae1ae89fc981338cc2368e2a934b269429189a685ab0b541c286a71d11101620284030812102c739803d0e06275c044804d102a272c6c48d7d1a5a324c6bf8bfd09c2302428184251d3510162018409081638a428d836d007a1c0c2798c0306220fc420289d70c4a153c2248b079e3620cc5654b059b4a35bc6e3877d19c52b2e57389e70a462b924a8c951160e2c145654e4389924a8a125c24b09b131565c9832e960b31545824e3b95f62b0c1d489a69b67269457c83a9158111266d98d390892370a5aec4d516b938be55585231e3911266ab84491b7538a600c8f269c473c74555852313b528a651489bb0a4628aa707c2d50705340e26e90bc99fb0c0473d4cc3874a3ba262ac35d1f552e361b28f9496d30be47af44d78936135a02bc3d300ad238e10188e292db476450243ab875625b25b2c2bd16c91df601b877c834b00cc0d245e78bde179a258c6bd09612d562658b8c929b0d744a6495988de3f0a479c9591705193632688f2949f0aa46614a03855247124fac2ab236d277e2f29106939f1b0c7ce49c58aee15c426c49c38466488a4dfc205211d00861018020937b080c8dd469b80621a6a4a9c3bb16d1245e0cc927891c705b474f48b9874a3de2293c25d0a4d1a3673889d28a3742a41a5925e892f072c0e28f6c882b15e472f883f0a3510161b691d307e10d2e03e840b17ca0fc41a543fb95862b142fd8aba87e30db4739803d13ae28748e7434ba15215cc03e8e730816100c5f2803d1e460aac4eb8bff1cce0fec20f880d139509161af88b883b300e45aa808882fb324c6c18d7d1afe362c20a8d8081933f04543834b1599020e7078e0b08de340a03ec17d00fa15ec1f892770106045c0648f8d1dc104f62f2813c810705f403e840b24ed01f61098f9303b249cc2e4859f14ca485c0be81d90b9215e4939859f16c6084c7c990430d8a020c12280cb018612ac03e81ea848b084c0ec9273010e410c2e4808302fa15e42cf8b631f261b1488580e91e4607ac0f3807d095507661098f9312a6410c0be853b0a5e14d4202840b1eae046c08b8ff7237a03a406580c90956091489c81d9137a166c8fd849711c61a348c09083122d09160be8117019246f48af82131cbe193c12249bd82fa44e4544859b1c760cda48bc3191dc10d565c98332869f245c1aa8353069e27b21aac9dd06aa2b0a48bc917139d26e623091f51c5123b64fa89df06ba23b24dbc5c10b86143c52743af959e0ebc4cb49b584ca481a4d9cf21092d264e749856692b3093412c8b1a91e70b741c14349869224f21a2c34511e5238e471836d02fa0abc7c648e39f1e0db2432c6bd079510462088a5690b7216c67e459d9c5e47c47118d0a84d704d476742459e5e01f20bec17d0a7626da0bec17d132609148fe8255a32224148e18a20848b09ac924825502fa17248888087048909560be82550d8209ac5fa85cd23fa17242ce8fe7235509560be92831326238c4e189b513264a0c4dc820b0d7a47f44d983cf10ca1dd20bec95304aa05f420382130a3a09ac94189930a6a14ec2058f931372238c4e18f85137e26f48de835d065e253422b910f18a909564c988f702fa4a0c29d9258848b46f408b847f20e505f612a85c917ca05f4119824d04d625640438247048a46f408b920309e641cc16c89c1907e49ca4acc5c902fa256408b8bb51ecd25662e4817d176a3e2212ac17d0b9208cc1268959010e46f408b8ff7176a447c12a4959976a093a0bec26b236a05f22fcd0ed03d505f694189931372238c4e289c324da264c135928313720d741058be50b5e03f469683cf1b12))) (q (q (ReplayFast.packedGroup 6 0x141c448827724a22262448c891055e141c4488c3500fa16bc0698f7f18b609dc4f748918b92141e29d88150a0e1b1403e85af0a5e32b46dd8891195e264a448cdbb11e62242657c5c124fe27142d34cad9516141a4c9cd7d1b06363464984e71dc914d622b8b128a0f14ec28386c50a6909161228d0e8a0f141c6dd851d00fa3e344cb88c5116a21ec50988be869338ec1a485fb14262bc2283c53b0a0e13b43628993195e2032283c507195914d61a7880d0a6a32be5448d3f0b95168e2d189e6995b14ec40a8cad0b5e36ec6498d7d1b16360c2728ee4995b3e344b74cab9292244449988d90d7a037c6614c8b918a22d41ae887a98c731e40828ce2911b07347cb4887911a48944434507853616bc200850698bf479c67d91e31a01141e6be8c411a5a362c6c18d7f09ca00c46998edd0a0e1dfc3c186c90fc60fd486f8569084a427c6c0499b9afa34b45fc8d8891a702d4469898311ae0d344cd4b25806a2c9260cce9307cd226603e85af18be306444844978d82125a44bc1fd016121ce44b889906ba21ca61ac257151530666318c19020a31745fc8c34983330646558031195a322a631cc63020a32ba656c503195e2d2465549ef937627741d389ee98bf317c6ff8df71a822fe465648b397e21a1a456c8ad074e22ca69fc33105b220fa45dc4cd046122ce45d838d116523e647c915098b737d462d8ded1a7e00c45fb479587ce1e545a44e559d521a9c8104d0d900e18ba49ec4e521e23b72496cd0d127a0e6c4964e41819a03147334939a3ee033a49bc9a115760e3c55248ed91da24e449b835f1599219653589a112822b9c55d8aa5028a219243cd28908a5169e93f85a6848b21e41ac82449c1b0564344499380863b82498c4e513260fa2470c4471c190d267cd88e1127a0e3c4984343808e497216ac34906860b5271fc94710f610ec49f4e2b934202d445e4e29839a034a704c25f243503de21b80f71f0936ee48a8d829a4716dc25d4d13a25a1362687c871112a0d7444740638a1e018a686c3a7071a24c2685c6b10a2218a2613d1d3066130266d68d8f0546325a581d1bf0fdd2bb627b8ebe95a319e43584acf89c213947044ab1806200dc6134a9ba2de2b02164c1f905911a363468f3c945303b48cd4a1da2da27aa4f4ce3908610a361c18385051a448a4ecd22915890f7e1c583a3155d0ebe1ef83af14c5265e5738abb117a279c4a08ae10d7a3daa431caaf158a0e3c4d44835906a265c567839d153520d64cb83a9071e2ac2411c3fb132a2af491989328b47277447589e9142627b22aec8b508762ae224bc57b1caa1712243c61f12850d2e55d8ae9074629aa0a5c14b02922362193c327197206c463e4327836606b468641d98cee19c4495413783ee2c0a088ce711e7902861938d88809b102c02640898b6e33aa03fcb8716a62e8c3be8b7e80c3111c471404d8812013202dc6ad0ab9013602d834f009a0184087811100fe02241b58b831b1235f427080a10196344c66c80371af6303c08f8135026e26bc6c28d6907d2177417b877f023a0b4c81e8b4c80c3016c1a7808906d635f40ec834b1b12013401c8b831ce6033c030849719b2361c2358aca883b109483e408981420f0418d805b009a022403f8111021e032c689836f069e36246be8cd909c200dc6bd8c0f026a04dc4d78d851ad20fa417b84868113016c04442eb99b6367c17d8d6a8113013401c808900be39cc5c98e2906de2cec1978e6705d61a9c848804d207a4082050c83500b7107402d807f0142168c406804d0222043c5c18e830072031c0af45a386da1076050804d00b6043c088807f00720f0472091a6826700dc7a940a1809a016c087811100fe028414d813312a2303c09a841d101a33646c48d7d1b0626bc01b84e107d21e0c54582a90fc6362c5688d4a883b303c06180391a2e05c435686271f120aa47b8413380b6013405080c301960a6c087811100fe01f4177803900da0db41e08a1d181e0804411813505ae06642d182a90266107471186b39aea36ec6ab8e691b95168e545804c82673af420185a28143016c03f804d00fa04cc0508a8b009a00e406a80a3102a36246478a28864f16dc6c540a180b601fc099804d022201f41b683c1009a00e403680d524020284051832707022a2c20e923b1c46375414f8d56883b36547278af71582251c4318aec8267013408781110072030420e89510052064c100813317120c6220ec36d0782390202dc05b009a00e404486b3083a25461e0880d17051ace02d804d007202241b683c1083b4244030c0390382071c765405b809a00e4044805b0422424202eccdb1b1e367c3be8d6a80b7013401c808900b6017c02e89d91812203402680390112016c02f805d00c201b46c18d2d170633646c48d7f1afa080401b84e107ce1dfc364907d21be10946c0841d219e361c25c90a91b1611ac35986c30b6e25443318b0898130f0419a82010d4212e40e2909093b3013401c808900b601741b683c10402018402f81d9239e2a2c11382a90d421ab42ae84b9086e10720ecc1d9009926e674181628b3b1674685846d1371154e36186168837154c20d455799ba1174672417d99d2375c17d8d74809b1024205804c8233343c4ec8c08809b013407e855702323c8c0be8119069d05f6201817c809b155c08c834f1e46) (ReplayFast.packedGroup 6 0x15d42548e5d2051070e1e081a31cca41fc44b832f180a070c40a88368c9b08447f883191e9e075422d84a9106623b43268d7a9077086c09c457f8c5a1bca269c4d30c4a46fa09cc89b0271142e41d8d94827302c4155850b09e615fc2a6902120fe0abc5ae829b027242d44c38ff11e523ec46c28d7b1a9636047348d68930f142c5ae80b1055613cc2bf854d20420abc09c8b5d216a261a09ccff1042204e422c89290a6a3ec44cfc9af14d5261e7d888e28d1308cc126868892f729d4530839114b123561a79003067d22162008276906f361c6a58c931b1a35f44cf8091006a431a285cf7f0161142612c883683672544474853d1e5a142428583311e9620346c38d7b19262d3462081b312ba221403988d4906b037c4a94535942625ea127cc6518ba118c630412da3a6261a058cb27016224a444d834f151627d2058c12d164e2b4c44d829b044e0aac11289290afe41fc0268b5501ea19440588535106a35ea058c2ef1cee48bc2d18d7b1c7602c46d940f595a6399407a824f24a2168a5aac815164f226c10d8161055e24a44c9cfb113252bce023912e91c735ec6c682f91ad104b609686551136238c5938af3055e24a44444b278afa15d48e9843f152a089468b4af38632086c4948457152f20cc47648e3913605847d8897b02c23ec444d82af1252238a509ca1319da0bf46cf4a1385fe0c0466d482395ca2b9c4a08abb13422b8435d816d21cd04b632a889b1426086c1578929044a2034026888902be04c40968451104528667118d8891130bbc18c84571af636346498cd91afa101454b8d84904736ec45e88a91182222443d88c5104622fa509c89b067e0abc49489f582c2264e471897b9af636341818cd891c735ec6c68c9319b235f423790949047111c31088e28d4710c421986a3104515762ae8ac092eb1d4c190497388762b7a21ac1ff0d5e10d24a6c25d198d03d62bf8e6516ba2d5407a801a924303cc71c843491a3371c3308dc088ef187c0b6910108ed226e494805c90eb25ec4688a1312e921a66e48ce708ce374a183c3071fd9065e79b81971a012196203805c9087474c42d427584ea0132192c0191786134c192484189c23fea413c12f0be1017602e86b384de01321fccb3707f1021e043804c85c71b0c82042c1904e0b8c16041d990ea227a02ec05d03b209c4569434590b60da20ecc6b30d86076410984b9068a0dba0ecc05d0aea1acc0ec86c309d2147475389210a120dbc1b6850b07823d2c25c81f120660c1c925899683b313a459381d8904707cc25c46b384e2017229fc8b5118a253445f45378c3e28621a4c46f1b490b0643482c08163148c359405d8a6e0abc29f836f0a7e02c45ae89f509e625cc182857f0e4a0d240d182111fe2215c02e8459106619321a4c40506720db418d8349106a1e621a4d25b106611142d18c5b1c5e38ec41183491bad16b62f588328a7f086c05889f5053614fa2cecfff226514fe5878dd7189e36bc6ad8ca51b8e138457945378162435a217cda71b5e117c6d4411182221032170cbf31f2d02c6058836f01621b0c1b683c1081a0b842178671132510be29b840d0aea15f48e986c3085e12e40f891ce885f15d42be91d307821b0c25a86751e9616b4217851110820b646564537881a15f41558cae85c315d42be8f3d1136445c2d5892a83b307641b642df85be3ff2058c2af01610b7e230921c81631b0c2ba857d043609941b491d301624194895884281630b8410e821b06d209942ba857d23a6216c15586c306723dfc20682df0a7e02c429b859d126e316a16fcf7f0aea15f48e983c10d86126425a85ad1e9610bc42082df10662192170c57d0556086c17049938c1e264a0e4c6710cee183c0e44d1f846609347064c87990e274a687c0411c8a43840968380868b0d141b64d019e423cdc269915a99f7425c2064caf97c232ba65fc2651d8d32be41384d3109d0ebe1d784110bd61672656ceb7179e17c262dc8f318b51e666cf8cdb1b36363c6b584df0f320fa2643c365212d1b6e36d8bcc99033d34780812b066d316e14d8c951b36310c6a68d8f0122138434d4bfd83f207cc0e742e186de0da410e826520e20b825e0c8691c9125ce2798ed6815302a45fe485b802e058c5c9812f066d0b8641382c103fa0b844344411882225cc7a8885a88233d4420889729387139c57940f381e62f02450ca61132a0e5454c489b9e5a49ea244c6a1091107264e18eb6838707240e182008b5b19d47a585110b5910be571857d0aea1294495842f247d21d643a889b1426228200bc0171a3d286635d8a1912110d161e0857d068930d61c883c88bdb44b4753453f8afa2f3c341448b8bda4082058c82f06d20f048e9833703e207f4058923d091614fa579c0911d292b6e56d8af3087623025cec01f06492b367d790388c9b2ba455d8391154917ae782845b07060e042f5917a859319341c08c3105912a5600a8b9c905f116c782882e950f39f484e49938a223ada328c6511c1d15a660c85688a6b14d418c433b950e264c1a9833b152929465288c80950f264c5438341159929466438f49197d27fe4ff9241132927be1a38980932729cc531834714a11a06698909d1b41172e5e7868083071b040c185ca91e732546ca81051885224630092268a0f141c13b8815112122665f283349123)) (q (ReplayFast.packedGroup 6 0x1fbe38287b51f02464c81c47999b32374c6e88d7310a23552328c043045d193612e8dd687bf0f7c4ec464ba45a32f2314cc371886313c4288c3e8be3359c0488cbc8bb700d460945a78cfa02c20f5cc99194245a464b406380c609bc0f5454d89de0db226dc23f20191176872897e83d7136c277845d03d601a41b6445d83d6117226dc1eb0161117618980b085bb0e9c7da41eb80c614ec20682dd03d615dc0348231002a221a16ec06303d61b0429d8313060a2d8c341840d05ba17345f285f117be007c252845483d71b1403490ed00c614ec27981ea885b11a422e8dce80c7018c1b7436d9f4e1862031c31300c602c2195cc45020a325a09cd0ed13c9018e0348f7d009a018c09c852f0b820e1c1b6413980c61b042068bf505ba1734643836d167605cc5ef4063809a0dbc216840100c610b409c85c10b8614bc2748069241a15442a78e5511f23aba09cc063085a01a490685510a9e0db4328813880c710b42e185c100c601a49064063846609342a8854b0656018a216c42d081a01a436284b903e613cc2d385870a9e136a216c40d00d210b42798a8b1dae161c5fe854f09b6169a216c06906da43b41e0840d24ba13cc00c91350b0e153c2a684ab0d8a169c8ff842c8b4f2ed492e801507f915e60348584882b097469b42cd982a09746444289a22a235a0e4c925126906ce2308df880d324a414481b3059a01a40cdcf7f02c101a60e4806909de0a240cd81b3059a235430c85e30bca0d0c4cf42cd8aea15ec918419b92520a240e481b304360abc15580690aea13bc0cd879904e609a42f28efb184e0cfc6dd889d115222d416688ae868735a46bd82f719b1066e0d9821b00d20a2415582af03920d0c0cd85750cfa13bc30c85e51df6309c19f8f7f02c206bc5a6898a868719dc2ba867d09de18642f28343239240a20e4c2890af6226a0d9c2af051215ec0348edf082a06cc33e81af03aa19dc3388951069e17b466c8d89134a257a0d9cedf0cfa0abc0d7857b082a075402682ab0aea13bc0e4830d184e23a40d9880d24a22d344ae4415a31e0172144c28921ae01a2144c0690512105429d85c30b82169c49483c307821fbc2b9c40b0a0d105603484150c2d10d609185da882b086c4948289009a18a2162c3130c2d0a26144861700d10a26189806980d215ec0584109841a3dcc08440f187020a248914069858a01a410d804c80d30b1405885730af20aac87f8a8b044a01a428e852f0b86100420385c11cbe10541e091d312560b64944864b01e20c444198996882b018c07cc36d0a0d03c68df843501f203c2034c2c5016215cc87f806906da24a43144069858a02c42b990ff055615e449486c524e610340f5859f14ca01a45f08b3a858b0b141b780b10a760b142b98579043a0aac85082af125209945f2840d06d2221c421806918b60cdc417883306950b160588415069e01342b9857905562a2c494822f1daa141c00a8b8b0c9a2ff41628f63136e21ba314cbe516c626ac4374415816214ec10e82af12522224040840304ce2f945b184150c5205844c94629a25218a479b8826911302c4283840d00d6221e5ef927290eb37242318dd2904f209c0b1486f881a274c28343af82c20eba1c3c3c1070d215e88f8fa48f231e44549457f84b615fa1fcd09107f1214614f8b6887270e4c508483b83f22d9241bc575232d193e32789b28e370f4c38d43878d82484a147c28f070d1c7617d871c85bb44442e4428d85ba0a32411c58d0b1e1f2a3ccc4e90a6613620cbc197099a3c823c8c35d150905fe1af817e886b474c21a43ad871a2632163c2c7014e07e478f4393873e0e4c1d68aa08c9b36ec437888719f10b9609782e4891739646fe42e585d2122c1724629842221421a1ccfb04ed07666be8c931a9631046c689c31b0504e634b8eae81630764058834303b204e40588e431f4e16143618f7f152a10fc279901d24620c4472b8c07179e1c9434184990c9a18a42a58b850d2f27fc91d464d89e6301c91887250b0a3dfc069817113ae19344ff8d7b11e6322a326ca1b12ca48ec51588ff0372289221ac897066506762a8819d1f6d0766058843503b204e41b6831b0b0a3dfc2548bd11c863e9c22984f3060a2f747758583180e1c940158833126e1e6221ac92901623e9c0ec813906ca390c31485850952114c3618f7f01a60bbc2c286552462152c5c38b3d172a1a5c5d141d9827202c42c28655063207647758a8b0952116c54b888883b302c409c84f30b06153c2c28c07063207641348401080e10d20ecc929016204e427985830a9e1614603831903b2275c20184359d5e3dfc22b88331dc62892102c62d0c19076609c8221016213cc2c1854f1c8616145e791ad06323e9c361840d21d210d449082d71a1504e60ec813902c107662af80b1027241d432682050b0a3e9c0ec464d816213cc11880190b0a41d409c8fa709521164419882283b30764254c6c3094a1e420ecca7309520ce422980d303b22942102c979140e227c53b8a631c56081435f83a51edd12a62298fb11625076643a81d9016a28120e1c04116fa058a09cc0b11efe161207ac4a90b0902c644d883b151620ec09c880d0162068c14d84f3055624a402680f5095220da07ac80d01e904e641d8a8b107602c410881390536215c27982ab044a24a4326830b0386) (ReplayFast.packedGroup 6 0x86c4ed88151c46163c0cc8115066a05c455e81731d16303c0369162822b0f3c03e8697071614a44318a0f0436388c40a8aab13b6163c0cc8f1d0d7604545e38a99077214c41248a3f0b262af430f90992341092686d8249049506660cc84968b1f3c7435d84970406239c24086630eea202c8be43cf87161a5c10d83ce8a6314a4431863b091d0f3e24b83cf03330e3c0cc43cf93b63c7413188b51556413c55e41158a52218c2c0838b0d2e021c10d8225044e3cb419a8e6703e207f4061811483330e2c34b821b0a62066429488630e7a0f3a0ccc52910c61a1c24c8f1d15320d7424b838b0b1e22bc8ce8aab13321de43b784a9091e2aa449b863b03322a9a2c7cf1d15320d741c5869700fa086c50c43cf9c463c7454c835d0d7a125c10183cf0eea202c2c6d1a1154d14c678e8a9906ba125c101838b0a52218c34b855f0af62aac2988a3b0b2641e410d8e228a631a5c034838b0a52218c15590da895b1904256918c892f265478e893711b248dc4d1438b9142125c4c5838b12ed125e1c783a114b1098e78e899515320e54530852910c61a5c03e86c10c8622d449b8147092e14c428e89db102a01cc0bf87070e52098a240c8e702d63c7431090a3132a2a641dc884b109a14a443186bb12ca211455f893711be17fc2fa8f9f00421c1424e8641095a06241dc870f0f821f4c7f284810b2216342c7808d0dad259634b896380d2258c026928712c7265454c839514c2086c34b45298a5248144ca4529875214a24b0c67d21da43324afc25d00ed185603e816101963dfc30a82b092bb0c440b042058cbe0812415c30123d90a1601d8e768497089c11282851056092a1d5c10507551a3e136868e92a301f40344297852e01724a6c2711dc123762418bea8ad313942b446e981221cbc37487e314ce02f41ce8b72919b09bc041476b9c964a12398c07d080e018a1dad06f06e61cc43b583b48bb70f9c3fa85da90f3075c35845a589ca16dc2d24875812644ec7ea8fc490df032c08b48579c82397419a45818d4242322a8c1fb1bb511ee33c8673225a14f2066c0cd1eb90d16138834488ef2a941c68aba885f1a1c342889709ee2f3a216c6bb08ed0b6e217842d10e90b2662b8c510cbe3162163c4cd09922e745e142c18d8213ac33885710b82452468942ad8b6e15a2146c3d72069090e6f78df11be611ec6f6419983163d92053c4f30332476c05341998332012c023803d09e6090c283828d05920c64855860f18620b1a146c199009600f41218507061a02c2121c4f3060a09b4164419989e60b042a881990b42160a0ccc4f30582154492e8eab03320b6c78f90fe848313cc54590730086160442b82ad0aa2028c3248241227a0342120c24104860a3426c4581808613cc2c091270b0a01f406845818b42160242bc04320e613cc86d8b7d23b62f02135c48504d51efe2b8857702591e7e2ec81231e85198e1ac83ce8b97082c30f835d1645079630f863d088e40bc3d987b50f7e1f4c0f28f108b5b259c4b588cd12c648dc4b445658a9e2d6a2accf8f0a73013408b452b809a046a198c3310bca1362140c5470501124e271874b0e9a04743f184c70ff61594244c51f0c0d0d1613482730a0d0cde331856c852b0bec8a5426d855609b414a8eeb052f01f4031429585564752136c2ab09e6301c13282710aa20aac2e7829703f209b45b1914684db01f4155907500c508c650e89ba818f38146d640c1852a0a442ac91588107045c041807d0082172c118826d018216b45dc8585039a12241a240c1846246f47fb826d0106172c020879f1772215c10780c1039a455443e80c72236465409884930a720da402d83368463172c04180410f3e2ee4295820f237a215c88d8f3b0462219620687c389920ff23cfc5cb01061c7e06581608b970c4404145ad80fa2192041c27101050ebe36185ca82af2ba45128abb15ca290c0ab8aa4875716dc3e142db80460b6c3cf40f595f6158c57b4083822e020c1578ff7008601f41d580f516950eae8de895c8107045c041821b060a3fdc1d7919512520eaa1d7c21b04ca03b45eb871f0d52451a1d5cff701060c1410d826504ae0e041d783ab1efe23e21d7cff707021a5c1d5cb2912a1020e08b826504ae3fdc041868716960ebc83a83aa875f3fdc5a5868701fa0aa449483af1299020e08b804304ca095c43c886f20ea08c426583ab0182455414a808311f216b41a5408381fa25440418e4f1b36336c6978c431b3e00bc87143ab84ae0eac46e486f81fa032c15484ab12523c142088d8f19b621bc2378d9e90f346f408b804310f23dfc4aec2132401237603e89510106393c46e8cda90f309945078ff7022e095c06582a91e1e24a436184a510f22574419893692bb03f4419886e92a303f4437494da49621ba49ac4e309ba375a11dc503047524961328ef292431a4c31848ed99d2253461148e98a8e117246bcd971b32363c23d8d929177006445d4347951e2b9c1a38aba91ab01ac01448a99bf6199467f40ad815a107a44dc4f30b05225e264901691130e941c689ee8c5318a4626488795fa221c71984e31c61221e26e84df1c6921be6218d2f00a6363c621827f1b351176271856d1d263a3a1d5c3ab08b9210e02180d4833b0674855445d88ba258228bc32f0666145c7ab482786024312369c4e70da5))))) (q (q (q (ReplayFast.packedGroup 6 0x11ac552426385c213a416d853b180e3ab412b80fd010e09a44948345188234b46c08d4b1afa085402983d5013a098c01884e700ee363436e854d17e20c343638cd9024635a21a2c269010e428c7d8817104420cf6693924485c30b6c1708bd105b614bc2e08407070e102c79a850685c30b6c3988bd085b701a416ac087156909f662581051b850696090827d0349087e10f86bf0d722be210fcac10d6e2b120ffc033107206b4007814e838713840e141c7801645720e1d15d00161a6a0e0cfd51d2d065e1a285c882b7015484d906082af04148b340d1911a2fcc71440c596422d4a024c4070a0d007602480d30082007402480d0803b031400e804917e20c2c0e681c11f5224a40528817032e0b6c7bf815681b313241118250819b03342458e06819b033470184631bf5033672c845f1bf1025e4968a22803b012406281c701f207040ad8159039a0c2c5f8804104821a1c00e8d150052025c5e080a50d52125479b892911f2235a00ece4b003a255475540c58092070a04fcd6b1b3e0bd46bd4049818a087c10d809f05520abc07c80410166012440482d502c23fb47e89059038e03340ff8e8301b23dfc30b82db0f322a94170834b157622f4727904485c32c2453b83970cba367216ac0c504360b52024c2e10092031410d81659efe185a024c0c504360abc19e8d7b1b3a367c1aa8d6b05ea01240e686871b32197453a404980820aa4062833d06aa0d9c6cf8d7b1ad60bd46a6821f0436027c059813f02ca04c46cb837908c601246c7437994b6227c5318a7712f20de435f9267041a263a1b3c21b03fd0d56062821b1fa50cf6062821b00823fb4062821b05520cf404b8d0e867b12b4062821b055e0cf452d8a6307220e3c53c8979039a1a1a19ec0c5043e086c020833d08220734066905905b50cf6062821b055e1a1c16ac1cd079d07fe1c58380818b07dc188822706160b5406282a9055e01043d5843f03fd0cb67968ab3184d031602080c51a3e315216ac2e103ee0c2c1888edf05520abc0e680970d0e0b54406926a85ab0b545a68aae83ef3b7c15482af0ca2133419682e923d607340fb868706ce0cf493588e3169a297a196c65109923bdc76f82a9055e0dbc1a7848106aa03e402086a70b020cb41c191eb039a07040e380c524d6404c945905916d6090c1ef8a7489030d3c1b78eef009a3b7c04f82a9055e02cc928856f090236346c5865f0b0227da2b7ce4119010d560208fed17e60d52298cd751baa355c4288dd68a5330dc12f8d56895b238c17882ff1af112066218d7b1b36367c12f862d13fa278c44a8e4f0d7e3e6459f89c91ec227c204fc4ad013e14a4276853b0ca2013468f84808a530abc2e4409fa3d6086c02684ad05520abc7cb9091013e12047b18f85249e1b142e344ad855e202481d8041092f0c441b4836f04ca216a240c9290a0d10be35086a70d5a21e20ffc05b06a903e6059842f12522e1c11b80f903fe1ef424b8b17055e2e145d18b7f16de2e845c784e706e6197c5b341ff890207fc0fa849702c2086c2954497890247a207cc0b3125210bc58b8237170e03e425682af092d12b635286ab0d06161424bcb8517462dfc5cb8b6f174211a4428448183ea1a940e684b881f31abc35285cd0a76093411983c10816101c07c442f97e20c5c7f0861517e20abc18b86a50c2e10bc7bf83cf966e419a1dcc24d077e0f045bf8b85063a256c4ea439393222e121c5c3bf03de07e40ca8af286b70c2c0238fec866b00d486e42e5836211ac099426384ae09a48ae80531a59092e076852a84930e4c1248a6914120e3452f42498caa28041cd83a714ad08fe6b68cdd05f636ba0fbc19505ca0e020dfce271c6a119c688419981060dba0bfc087110904b61dc84ac822b0b642694021892e04541c7802112650456010892e80c31af41ad906c8043125c030838f0d2e05fc03488af022a0e2c096836511ce05ac1dd8f1d0672125c101852910c621145548937028e00843aa80df01c208cc551417f822a0e2c096836511ce05ac19c849700fa2aac2408937028e0f6a096c9db1e3a0f3c030817f025a1dd20bfc4970406198a096c9db1e3a018424b838f0e0a202c0cc88af025a05fa0ccc1151e3a018424b838f079e0ce403e8e230b1904b60a3893680c33c7408a89650672125c2948863108a24dc55f8abd0c3e018208ac697022a258c24b838f154a3c7429488630d2e04542bd8aab092e080c09689db087217cc0cc412d892e051c78e835d0a52218c34b81150af62aac1ed86970a52218c2ba857d071605a40b5812d11cd045678e83cf092e080c08a85f3126e051c0df838f06ba092a0dfc115092e3c742f98937079e237c473824904c62aac0df823f147e164c54c8497126e3c741e7852910c62af42988334837f098c5558a990d2e0e2c08a84971e3a17cc2948863126e0f3c46f88e704922614307861102e20fdc0df84990add06fe0df8fd703ed15be78e8abd092e24dc0a3852910c646cc2238335908a2afa0fbcabd066a07dc0fe8d1b147e164c2988abf0c8e2b442b745318772127425643cf8d761af41318aaa8493205424b8937028e3c742f9820304920e3c35e824ba1aa2a9a124c815092e24dc0a385f31e3a080c1318aab02e71aec86a8abc822b3c7424b8203071614a443186970b020f3c03e8aab0d76) (q (ReplayFast.packedGroup 6 0x122c27e88668b33013c04a86c6856f18841dd816b0246086401b83d10ec61d9c3b08753101607b43f590f322fa038c27e85b10a820adc2cc4217831219ac0dd8f0b1042085c02781ec8d1f1da414a468d823a0a52345c2a30a8a024c76c8fd510711a0e132868c8cff099473046639b8e190c2b08d3c8cbb371c0828ca48c8716dc6eb46158b6e495c5f145f58b6e35ba2edc29f06e60274140456da2661e24372877f1cd6140c12e805321862f344209037106a01da2b0c25d17ed077e868893c80df11bc0ef40139b46311464b83d5012615143d487010dda0534009806f016d1486151841c892725643cf802f188912362ec8f5889172d1c408917c8913305c1518c56884f32d40d68e0a883b197c2718fc8832306442468b611cb5063e0c784c508b9105e0d68033024617641b9874702a909b642884771c3d077e27381230bb22ec2072c3bf00422e12055c56110c21f2a02ec0e500ba09bc92f405d81ca0c4c1368eeb03be02c4072831304da3bac13280ab04ae3d0402e8003060a16bc6278c37188630fc6198c4b06e6140c26f829521721d22136c31304da077c031426d81ca13cc8e08062833b17641f840e5843601fe15780e480bb24a4031805d034624a4182831306220674545807f1199067602e806d06222cc202ec92909e609b40ce806300fa01748e043f18da60f620cec92900da0c4c0ce806287c706b45c2427589c20f8a136ca8b055e01b418980d303bf457c466419d9d722332055c271043613cc182868f04da02ac0ce8fb716c60e12072c53900d102be26f80e480070c4400180af19d503963308469057902be0578313062224a40318b53119902be041806300d23baa041ca8b0a71001e1548e2c80070c4c1888ced09c6020c244865f015e039401a8003183212f2001c0030622338a002d2152495000e189831119da02bc072803509c60f9c2d78313062233b424480af01ca00d4002808309c60c143bf87830d921ba40ef80af06260c4467682ef0912197c00380e5031e118c1f0800304e213b4440853d1e5a143413a8615139a334213accdf198e10742b541df8b6e0f841f8418f89c6182c7a38efc81cb0c440028c78815f24a41888cdc80eb3c340578b2d01c90026082802d0dca1bb403a800b1d39001e189831119da0c142ec8007125233ba003c4c501060c4c1888ced09c6122432f8305000a176463d80070ad9000e0028313062233b4244865f0106138c1828929000613142ec856d18f633bc003c7e7006a42ca001c311000a24a41898ced0912197c04184e305de000c30588030ffe1e1c3f1856d0a8a31fc77e8d0680070c44670818f06220c4c676855f0912197c0028929000e020c271913b0fce1e1c2ed8313062233b4244865f010615140ef800512520bbc13a80091052000c01a8c84831f0c441898ced0912197c00289290106138c63e8d071a122ef45bb84270fce34143759089080630a2003c49908d20754343832713510016494848b06260c44676848901060c1417780050c82335c32f84e30c8e333c666913b0fce1e1c13a87f5184100162fa849909160c4c1888ced0912197c04184e3060a0bbc0028643000e2dcc32387e719de1e1c89986b31849001e5a88ccb199e000c666400580860c1418982a90bfe18e451684cb1e3e4432001c3d10bb2086432f84e30a8a44ec2498e990fc21f9427e84ff0f161fb4305860708c618ac290851f0706000c0028007082e2fec1dd8377235e063a004c313062233b404184e3060a33cc67b8cef19ea15141568031001230942018cf08c8f197c271854716e61f8431dce79023a18ea321ccf71a3233541b98b668c8309c4761463b8bb22dd230accd308d233322fac3130622122449485f48bff0aa4527907b119a3b022fac63b19d9122e189831119da12242af89290c2a190424540a59d7a02940218f69019e086c07782130a55122e18285f50bfe24a4189831119da1224245883310a1122e4948ced199a3344231848a8c83422c26a89cc8c77157c30ac6872496197c57445ff86220c1466b448b8916335a2fac2a90ab6245c88645c787a642da244c31119b5020e188808319b50af63058f471031020e14d80831dd60c4c1888ced0cbe0a8c2e3830505de335c63c8cdd04321764501804312de3afc67484c9057a013461142bd8566028c5a9829b09c600c424485271e72331c67382bd00ce466406a408386260c4415185c704de2d4c63c8083149d171e188858f99b60a7c664448987a2138c2b091330efe1e143e587ed09111636633829f187115f66178c5718ee1df4638457b8b260aea2b7c0cb166115363458920892b0964663448b90a23322240c1230bb2412a23bc303024617643cb4449896e114a21fc1cb1cdd108e105866287bf1894908434b8d860d2a1e7c6c51d0d090615782408717088471e438389ba1e521bcc30108450d9e1ef897a86ab2a1c83e434b8c8e19fa170c21305c2092c7c882e0868b021c75c42e18e721562131c0ed0891029e13182e105b614ec90784e9180e14742af80b10a9a0d543928269014e0d141a5435585c214ec13180b105b60c342a643458cfa0b6c392892906aa008433e8bf1068a401c19790a286ab363c6cc8bf108d6336a1a5cabb15ca289452188bd08ee083478c4345925235f433e8bf1061a361c66c8725169a) (ReplayFast.packedGroup 6 0x388434181051a8e02dc02986ce82b70bbc44380af02320b0c0df81bb08ce38c45f48be7035a00bc091821907a601540ad86d50d961b443a7878d0dfa348414a8bd3029a38847ba816f06ea10a40bb9076837717c404988dd1c3d046605781ad024611bc09940af8bb200bc0918cc5197a11bc057813307d209ac0d5877f0cb606ec34640138396098c32f805d062624a4443812100060c441778013057a06b415182c9076a1a2c4ac8e250232359446e8e1c857b197c2ec826b1975004e0e582630cbe01741898929110e04842ec800305de004c15e826b1922192c1b985470c761a3c3f08ff90b6e109a15ec65f035a0a8c2aa82c9076a25642368d611ac60df43458d5e8027072c131865f00ba0c4c49488870242000c18882ef057a0b240098d0317d5004e49482bd0396098c32f8121000606b44ac82a3012a00bc09182190d660bbc00943b38fc23fe215ec1cb04c601741898929110e0484001809506220bbc19c82bd064f11bc64b42bd8cbe1764017812304321e7c240860b057a0c9c0ba87fb0ffe2d145a1811d0fc6348414a837707320ecc65b88dd19660f542a28ff90f9616d441184ff0a062f521d9c7a70bb208641eb844f20b611e45f58cb30a8a3fe43e585b51046140c3ab42e5922e3c32131c05d0626376449483131b5e098c0e58003012a00bc0908edd0efe39e417281a3035a32940218a4f01a6033c6ad829b01160dcc14042e592520c4c6d780951b8e000c0178edd0f121c04131812102460174177814d05ca375c2e486430cc6230c132807313d50b9604a80030242048c49483131b5e371c0178edd0f121c04177814d0622139409988330f021e8c3bf86c903960b946e983d104320ce428e827109da10046db80550d8e022c1d985af088601cc4f6926513b90ece6db853d156613ec8988f1307e9098e18983b31252098a1d9cba31199098e1898daf0826010c02e831304c6221c0e580950006048418882ef07e6032c75f84cb099a0eca1f9c413066e010c02e831304c6221c0e58003012a00bc0908dd707e6356c14d8547055a371a209c6b3022d0ece0918daf17460b946e983f3034604cc419908b087e36f451483b287e73da419b83f287670ecc6ad426380fa072c04a81210d660c4c13884ed0802220455991a31e5a10f46d78263022e2fbc75a83f39ab636f41d9d0d30e5a176a1bfc1ad17c5072e18981cb1b3d0ade12e86f2839701746ce892900062c1c090809500060bbc6c780a5907a138c2ec802f07e23a3c8fc86590cae1dfc15b8780812b0484359805d00060c4c04a8c7718d2029461d8373052a1d3c3c38e8f125231c2052c05d0d6602546348003060a0c4c18880a5125215f2052c1a3035a0cdc60e40958d66310c09086b300060bbc04a837f0bb2138c32f826b014a24a460d81ad05460b241da846d187231bc46e868b18d50296177800306fe04842ec865f04d6025435981cb034606c449480a518dd09ae01b846f07e1029619b8c390b1a11dc63584830149072e1bf865f012a0484359800305de1df44948b870766072c61c858d06e61a3a0e5c043060a0c4c2ff82a9149e001c19b84cb0c720e140e58e5314521aa413543b38cbe138c09086b300060bbc637846d09250dfe3598313189d0cde02182a920550256001812102461acc182831306220bbc2df837f066e31d404a8c1f006606b40aa86fd0f0a3bf44948c72812b1acc1898b351672000c090812305de0ce41d982d30ea21e243d6905b012a30f42ff84f9227e31ca04ac12305a61d2c397874f0dfe0a7c2a387330502054c0aa8bed012a080c42443b382421acc189837106e6001c61e433786220c4c359837f0242000c17784e30cbe0b2419b437f925230aa19bc65f09c60c4c35983050b7e048400182ef10a2182c3fd8803023a1e1c14a8e8f06e20cdc4948c1a866f1acc00389291871001e1898006859300cc0d6879e800f001c2ff41218d660174001830506260bbc20982710b32048462882c9080e35e4629803708de12241f8896f098a0a6c41441218826101c09083051ad904860018305062635e42cc841305de0ce4090833708022ea45d5846f005e138c1f4877f0d9214746ee805507e6417c2ca84c30a0a47e45d683f0866f000c18283131af211bc017859909c60fa43bf87a702423bb43c187e30f0a1fb4364841304e20bbc32f83f1098a130c1bf905f1bc21484653896f053624c489d83370b5e377c6f18ab321150dfe2008412824312bc18283131af2000c237802f0b32138c1f487850fda104c13882ef06720484245865f162a06c40d6860d0c3e0dfc1778305062635e4001846f07e217442cc84e307d21e0c3f1841304e237a46548de712de273414d913b1bc90dfe32f83f10baa138c1f487830fc61e143f6851d03be10742dc85b305362e9c4b78b408243000c01785990826147418283131af20bbc19c848b09c611bc099812117920fa43c487011d1a1db432f860d07e2187c81784c50baa1ecc3d88761100e242431b89310d7a0a7c1bf83b28b3301741828d76891311bc32f8489031e305a245c3051ad5104e2098305125235b2209c3050626000c02e8d770b9235e423784131bd6393457244138bea2b921becb570046104a15bc77d1e8a080c08e8295031234842ec8123043211bc01b83d1056e0df42a387cb0b32))) (q (q (ReplayFast.packedGroup 6 0x2c6a062c0c51746039418b8003219103961268003170603145d18b4f16fe0c7409080b3017a096c0fa81fb16a60bcc0e78b8501ca0ee410d8970818b2e1c01a8003170602f4270824d05a215fc5bf87dd2102242c3c380c507d104860018b83017a093414d819117460484168890b16fd064614d80b300062e0c12683bf03ea07ec1e08b4f17e22dfc0e78b8503760c744c1838d130104860598003170602f41df81f503f62e8c31681cf0725039605981f503f606fa001cb87000641aa05ec121170e09341df81f503f60f041e18b9b170a2dbc8588b8f017a3edc83d829305222e8459e84d500460a8c1768b7f01ca0c745c18809037d039615183bf0782282c506838f072221d205ec3c3077e42c45c78b85170e093414d819501f22cf401a809301ca068c05e86e70dda04743c587e9121606445978b7f17062e8418e82f10a8a4a3c76c8aff08f22e8c8288b94832b2e141df80210aa2032c527855082430efc0ca81c517362e145d08121170a2d4c0c88b83224a2c6c0bc890f078a072c47f824d056a2e141df829d054a24ba0e5c3bf078623d41c6890c82430abc09041c5832a242c07c824d077e0f045cd8b85167a2dfc5d08191068a0a741b98b83063a01a4505419584f2157c0ca80f905620a845f8890b17362e145d18b7f032212b432341bf839e16b40ddc3e316a506560ca8191173506565a98b85170606545bf9081046e2d3c5ca8555174506565c2824d077e0f041b9831d14f906461388b1e82df138439a416788de33f209bc123029904862a880208233143c58140f38d7e4a02071c2f520a50356316825f179502ae0bc8378813b001c0b3409581e610ca033c1f701963d3202ec047000e10bc24b4057994604146e2401384e20dbc003c05700ba000c0038dac8007098c0e58003012a00bc09082ef002311bc2738bb2800f048413185d90396000c177865f00ae09ac09081cb0006098c03387fb023a0a541bb83751a420eec40186eb0dfe1b24177800704e213b400985af00220254271802f0232176409182190672035404e84010a7a3cb427d8137015605bc65a84271a9238546a1868b029a0fd41e9831f02ee038c215416f86fe325a09bcec31a9d027603387fb05de000c09081cb04c6001c13884ed002616bc008809509c600bc08c85d90432208c1eb8401013903562d7851d0d7614f4435850d01aa208c1eb809c80cf0bbc00181210396098c003827109da004c2d78011012a138c32f802f023214742ec812304320ce458a860b0c0e11bc35d89290a7a2acc79684fb0a1a0274435813700ce15042d985911a921c6c70a413789c60ddc2a1871c80cf027427185d904320354884874d098e1514033805504320354884874f0f261b541fa905f0116109430f841f17b22e9a06ac3bb22ad02761e983d500cf019c6ae401189c60a7c1b98547052a1d2c3978281002214f427d871c8027098c0e5812105de004c14f85470c760eca009c2ef0006048413181cb0cbe176402b826b0025015e20380068027072c6a780130546015a033ce191c26237470b40578006098c090800704e2015c08e904d1a41015e13181cb0cbe1f8425e4013800e0bbc1888313000604840e58263012a138c32f864108022e1c01781190246017419c8cb9168a2d0c658806700aa068c3cf8a51002632cc2a2809d029a05dc0ba80570fc230242b3405787a617640918219023a1b1c02b87cb0b8e348404d87150a0a0c8a04ec4e30bb2086437b86fb023a171c3f18d21191a159c18d829b1e69019e0e5805d060a0c4c03384ab165a0082033c48f0c920082009c311026e2ff40c884b50401001e09082630bb2072c0018095005e0bbc009809d09c6197c49480d504d6019c003879f03460cdc6a740678cbe138c2ec829f06e6151c14a863b0e961f843fd872f0ace181c140851f00221c72003c0071252000c13182ef024217640e5809d0cbe09ac6a740078006098c233892905de025409085d90396027432f80d504d62e1c009830506260c4419b8a4f000e0aa42ff807d119a083c0ca901b15ba205c2648231201603b412e9199087e019c6a2415b83460cda06ac0d5015d046632f84e308da06c43cf40d58396098c04e865f0242176400182ef04d502be4948daa813b24a4131812100060274057829516b21d3a057c12104c617640e5800305de09ac1ce877c813b017418980130242098c001831102b60a543a780af058606fc04e837d0006025401781210246086402e8e1f07aa1b5402980551a8e1a0c70d409d86220c4c02e81bf04c6000c161808b01aa071402e830506fa387c571809d070a046206ac04301660352057c00304c60484009815b052a047402e8313110e072c04a82ef015d035673f80d482b7072c090805d06e20dcc08cc0071acd02be02180b30bb200bc09186f70ff6055430581a307620cdc6b3826d1cfe3da2009c12104c617640e58003012a00bc091821900ba0c4c1778929110e004c05781ad023238c40ad841702aa359c37b86c902de386c1e980550a022f4c5b687cb084a103c2b58e1e82df000c0e581ad012a00bc17781210246055437c86df04c6123418d805d0cfe38846a3810500a6257a0adc05d00260bbc0018121012a072c13189290626221c08c80af035a00bc091821906220b0c0df81bb02b6386c1be8e1f07aa) (ReplayFast.packedGroup 6 0x4d2123c0030c8908f6001882c846f000c741422580061ac2100c003040107fe001825282b3000c8e592888187086c02680c30552001c1128227101a2e4c0ff8159065e2f84118c929081907fe10d880d044a013416b833c83f7125461141f7989a05e467541f585ee0be46764199829606620e7c2071265072e307861109b10726109824a838b068c0b0814b161e185c676414b834607144a0814b123107160a2814714d506ee0348f8c8333058466d418fa14e457200cc257009a00620aec31b1d49055612b804c821b0c0c32f818e80cf001c77b401984ae00640dd9251000e3bdc77f810d02aa05746509073207a010c7798dd52456355c816829b0a8e0664298865f00ce1174476415d82aa006412b81bb24a2001c77b815d1baa0a5c7be415da45600640aa8d3900a6095c0dd9251000e3bdc77f810d006213941518efd0efe1e243c287831cd61c0437687ed0fc61ba40e288ed008e3b5476f84cd0332197c2908ed9097a0be426084c50a8235d430282e9025e1aec18d823d02ba041439d415d8dda02ec0d1815c838b07fc0d6900e82ab006412b81bb24a2001c77b8eff021a097427088190f0a1e0c3f687e302aa23b47c38f7b1dbe0a6c69d81992456197c76c84bd098a148c30241558032095c0dd9251000e3bdc77f810d10321e0c3f1825d02aa06640e28c8920e640f47798d3b245634a414d865f0606151c30685231ff107160aa81990032095c0dd9251000e3bdc77f810d245620643c486ed09c200c418181ad1fea2f2400790be82ab006412b81bb24a2001c77b8eff021a20643c4870104ba00c427b8651059a071469b8125245606b40aa82f7225634aa0e2c01903760244928410d803206ec92881c511da11bc2328199012204320e2c019037649440038257008e3b7c0cc846320b204320ddc25f04b234e2086c4151b95006612b8c331896096c92880071dee31140dd8c4f1dbe23b400c8465189202462f190f88033312c12b8c3304b649440dd8c4f205a010c16680071fd20a6c76f88ed1dee311427080190122313200ccc4b04ae30cc12d92510376313c8168043059a3b7c476922b04ae001c77b8c451dfa1e2437687010efe39ac3c18fe9053640b4015801909c2140c0d686e903fe20e405d82090016003c046813305ee30fc2f289df063608f40e2854105721d0c37a810d0b4a195477a41c589c22c941568fad1fc506ee0dd81c9189906ee62585f3037623b40e28043059a095c619825b24a2001c77b8c4508de13847be829b01230aac9158c37035a024419a41c9989617cc0dd88ed038a010c16682571866096c92880071dee31142378efd0f0a1e0c3f687e324560c0c29041c584ae30cc625825b24a2001c77b8c45045e08a4279829b189a071460a82a9186e48ac32f88e8838b095c6198c4b04b64944003822f09e63134114829b1dee31142378efd0f0a1e0c3f687e324560c0c20e41bb84ae30cc625825b24a2001c77b8c4503323e1c0238f7b038a31340e482cd1dfa1e143c187ed0fc606ec14d8c4b09be175c915865f0c0a148c25e41c99ef63e1c15480670c5107166228463037741646244199989e193469e4191800e0994163822e80bb000c02e40f78b3e407c07b417184d23cb20acc07d065a203204ec271013904f600390f4821f0bbc83940f18aa612e2077c54d0ccd03b6087804301d6349c0fe81f9027a43e2075c1710086349c09780eb01da07f40f980ef02b2064415480f10436145c010880d1af506460218d2701de05648ee40ef8e3e03ba0b8c00300ba043e0018007021e066202ec4f700b903be075810f01de41d47788fc710c9027e256809e82cf370c6c18dc7104e338a074cdc30a0236c202dc29b02ce03640218d2701d6043c07780ed01d203f40b881911b2a310c6a68e4f00b6425c6c8840d08821d146c940d984d225ba02dc1951af636746cd8e4f04be016c83a90551b1e367c0188edd0c5a448202dc1951af6097c02180d91a2e016c31383fd0e8a36448a78d8e83230a6c0b3819501da010c693817101d6043c07780e903fa06ec06c822d04d20644123847f07160ff43a2840c83230a6c07680431a4e059c0b88195214606420ddc10f01de3bcc83a826922fd06560038924832306546c5417183f240fc8ca82d71075059e14d80ed01d207e40c8816720aa302c0038171191d065614f8d4a82e3010c14d816720aa001c69381712145059e0e2810f03220a6c0ca80431a4e07e407480ef01d606ec11681670a661004076815918160e047b48eaf075e26220e2c191053606540dfc007063106ee26484f909da3b420cac10f1de63bc427681668323000c0218d27027603a4075887d05363c2408780ef01da07f40f981f9032206544b784ed119a3bc40b88ac90522101c41981bb1696129c75e8347139506ee14d8f6905363abc4e58ed3111226420cac1671665064602180eb05363c2408780ef0802059c3e18ebe82cf000c4668276824318b467640f996024462072c7910392253a062c4f91c8d02f67dd91610511000e494824d077e07d40fd83c1170e02f40018b83018a08dc59e8b7f01f22c5c18e8b5316de0bcc072816717462e141b98a4d14f6086c505921f074a0e9c4c08a810cfa0742072c04d018a2cf407c8b53049a000c5c1823716fe0c7405e825b0a3a08cc1e0827705ce)) (q (ReplayFast.packedGroup 6 0x13c0a686f70df2047436f8759059e01ec1b083910a1603f4866837d149e0cb2027c179005e0bcc09181ab034e06b402786dd0dc204743ad82cf06c627ec1b0404f80f201ec027805106b109b66b782f30246095c18e826d188e00bc0bc805305321b7403c426d84e6370c6b7826d05a2371a136c51d067208cc13b82071ade0c7412b90571b4a4044136420789ee415c6d284651b7e420c7bf8ec9040d09b62018db084ab225c19d8feb03ae0cc20b3c27304de04fc0b3425385fa36520b3c16709ee4062125c6611b29088604389d6808b011408785a6840f00846ca4045808a3dfc33d86750cfa15dc2b8892b107e3ec41ef8221067d043e279810f0aea084c0438f7f0ab246f40218290821f01f416a8582808b19ec33a8207008a021c1188213010e0a24032d2471f260ff2022c0691efe01941258fa7176e3c6c33e80d3176e28f40878087204a01141258e43040e2c4c254909314d610342898ee680cb092c33e80b10496390c1038087096a0194118424b80fa19f433a88531efe034c2b88577049616846bd8c93070200840d69141203a3362125c2070cf61732103c67b0cea19f432a8253040e101c42985c10ae22714205826d0ba2092c6208d7d1b1a3614471803108c60fc2103c67d01623dfc2af867b0a3a19d41298ea704aa0dfc10382e1080219f441b8269044215647b489ca840f05841d58cd9135a081c2c988cf00810eae0b0911319b1095628e867d0abe162c7bf80b10a26058466c9113135a081e83c820b2432081c29b88da817f058405f825519b10dd601684dd0755061e049802d09ba097410a850100aa0f4c2e387cf1d8a1f348028e990dba1b9c3cd87210d6a432c9469087251e08ec10481870c7a0dd20d9c8a90cca06ca0b8c4ed02e10efe91b8a6c8227044c76943bb9efe15e21dac5a70af10d3e0b580f8867f39dc22b81be82d305a44a442999cd6047414c901485b3001c4a642938d8a3a8210ec5d905f647e208ac339043608741338e67067d027e04b83850229025e04f807d10e6025c106820911f9025e04f8a1b1efe0f041dd82d90abe027c1ae88fb120e025c14942d98776157c03e809f10e63dfc1e08905146a288450b8b5f04120a4e31f866f1f6909262378daa813f027c1a78d9f0766027c124862d1b35027e1a783b3049204541da8f7f0782027c5c6807d05260efc14e9235003a06fc16c822313810e366ec862d1ba90a4e7db9063246a486c151862d1bb109261e08f7f0492025c1c68a9e8493092414943c599c6311c6e38dc31b6205e401784df1e2d0f0e36285f90b910a4e08a8f7f07660d3c1e0809f05de0ed418d82570b5e367c6cd8cdb09761f743ef87870eba3a3c1b18d8f02f210246214249822a3dfc1d9834f0782027c11183b5171a01f400e89c109aa0a4c2c382a0813f0ce41248d9f1b36209c3168cdb14e647bc04f43c1876a0ecc5b191b91f610efe6ab862d1ab50ed61d985c9067e04547bf83b50b3643fa1dccf7f02710d3e1d9834f24e50e361d3838d06ba2ada1a7cfa90b360ecc8bc85c8822b0ce41d9880d0772226419c880d069e0ee40268507077613c41d981fd0b9e04544e043b987723dfc1dd895124ba00545da825087770ecc2e443b98b420ed693983b38a7620521d6c9450612250a1c9c16d230d0e3e0c4827b1e0506ee47f8563070224cc1d881bb1f7e1dcc400866d128208d62fd8948837712844a041698d7a01f443d820d11fe06ec40a8a550eea202c0b483811efe252c4a0919f128505a636288ff00fa01a4750891102d223fc03e887b041a06ec40a8a550eea202c35e88ff00fa14740dd88152342250a0b4c07d10f6037c10681bb102a29543b88ebb0ef223ac03483b70d8a171481d891d0b1624fc40982350466248c8e7816903da250c0c581891282009c4a2892f034224621c5cadf15ae48dc56c435784060d5c81840f78e6203da1c2c07d03750e064ca88d9134e268c91b89a085bb158c16e40ef8d6e0e0440580ef0c62207c34c87f287031adc3f8881d0b750dfe1708f708583370c12f8c46800705841078002855719c433b82c105550de6436856c842f21b410b41e590da07921bbc86d12a50dd6436886686e721b48d8437190da411a1acc86d0e310d1e436871483db21b40f6434590da1b6219ec86d0e2d0cd6436869c865f21b43e842f185e20bf46b7835b19c50cb66dc8d951b4a371464d82a310e90c8e2db803107050c7e22a88bb08a50b7e16f85571ff90c662d084d324aa141a189c0690ac90c4627b8bba84db483c906852f0d8227142e0826c860b139c1ec8a530f02130c3ec42ed8b0a3dfc06942e9806a3b72173c96d14e10b5e12b8a8b1b8903de200840701ee15ca020c04114960104173807d05ae244c1ac8a4922ea1dd440586bf0a46468452341c9828a0e8466d40418082072216bc04105ae271a02dc05b0235044e50a83a5075901067c88a428007000c01d804102250b9e52082d7810e035a166c271231d0b1e43482c719ca117c67642c991ee234c43b42c790d211842368dce8007000c4dc42c180060b02161c00308f50af6001876a856b000c3c742ad800624e2155c0030bd90a9600191fe852f000c20d429180064802144c0030a210a06001854a84db000c9444263800649fa129c00322590936001885e8497000c2f441358006) (ReplayFast.packedGroup 6 0x2aa04ecdc7008e000c1ff8da508d204ac6e040679dbe371c17a85d90432370c316803d0582137c02380030262311c6d880e907a6035480287db0fda181c6ca88d10cbe2d5c6e28db90e0615246a94041807a0104671809d1b86061c03383ff1dbe3bdc6c180e91b8e0bbc18582c10c5a1ff42ec8d6e813b00f4623804119c6101c6d280311dbe3bbc6e382ef061601fc6ca8d6f1b8a197c0ce407f80fe1dea020c03d188e01040bc8d830192001c0c68067013a13b43288dc71b4a0a6c64d811700d237140868d94819300f4623804102f2360c6e180670045010602086fd007a311c01780030192178c27b861905de0c340a981231add032609f805d0006371c6d28f450157115c6b7406f8f6a0d1a02ecdc7007a0ffc03384071b06370c160862d078901063c2804080a341a430990cd03060b0a020c03d188e00bc49483e51b49000e02e8dc71b7e00f40378ce3008e24a46d284630046370c028800319363bf43bf87850f0604743f687e3008235bc1858fec8083010414d88091b060bd420e8d94808320246c184ed008e3b3480e82691ade400469a40039012360c00e80eb1b2a3fdc8de80410402000c159820f0616030c40b8113142901460378ce3007a24a46df805d1b8e369423180231b8620246c18dc5015600748398a8b055e090416b8ff705c20c2c134881700a235bc2858d35063a29fa055c05d1b8e01bc671803d125236fc6d284630046370c4048d831b2a0bfc2768c470062175c08b84011b620f64636877f0f120474372900915fe35bc034901c80df01740b18407015501766df806f00ba0324671846501e103267ad803d1b06059c1888d6f1dbe095c7e58d35080236c477c82f11b2901760378dbf00ba338c2328da509ea391c09e406f80de095c064818d80ba338c00384f70ca204f614c813c819301bc12b8dbf007a311c6c182c11dbe101c6718da502f2032418685e520d1032612b8edf19c6360c6b782f30bba211c18d80c880df01bc6718f5b00ba360c0c384eb1f960c5c12a4187807a059e0118dc280df01bc177816320d217946b782f71b29058e01e81159b8624a4011406f9b7e049401e8c47005e01bc6c1817902a61be436f81151b862dc486582731b49045601e84010522311a037c06f01e324a46d2406f807a0f8401180071b8609c44e8403d8d6610246c1806f19c636942058dc301e235bc01e8dc70c5a087201ecd8300de338c078840b1b8600f40268da5006e095c10382cc807b13dc01e822f21ee09b2078c06f19c603c46e390ef061a059a078cda500de338c2058dc3006e0b3c2378155059901be026806f1b8e01746c180a5862e2fc427b801703ae0452037c40b1b860134110826f1a6a360c1688d6f06160b52028cd351b4a311c018831b07b21dfc735909d080236c2011cda5188e00c428e83d1172210341f780511032008c3bf87890f0a04743d387010fda058c67180f10be6073424c81871ade2c1409185d905f608747a2829500de09ac052862b02ea080c10b418790321e24372877f0f4e39ac19c80310a3a0f441658cbf033634d400c8dbf042a061c02990c3024a1a44776827f0d8e01e406f82090319073628e840d07de01440118da5188e20643bf87a702c6338c07887890dca39ac19c80311b8207341658cbf033634d400c8dbf030e014c86186911dda09fc03c80df08fa082442e41cd9b82338c6d28d6f0bb20bec125826a8337001c7528cbf06362f3469a40f19b4a371c0488dbf09ee001c19c84e10a3a43e489585d11ade113407890651b2a172417b8a77127610b453940f1800e3fac27b912b01e20dbc1b481f11369058e028802302c601746e3416380a2008c6d28c4710321e0c3f187850f8a1fb4023895d060e068c6b781631b82092c2514163839a365464d811705f214840318dc480a336940288ce3008e04446e3846908c637040958dbe8277001c82c412b82621154253815e82230c5c0cd861680a314746238da508de11946e38dbf01220fdc6c1813b058235bc0d58051063a34d2011cda5188e00c46c1851d058220643c487010dca008c671817900f2094c00040238a3a10346c18c471b4a206458e8d350a3201ac3bf87a7058200c41668047065a371c5f88fd909ee36fc18881d71ade2de423c8163004604ac11e884f02220a1c210432d8c5a0c1417f8d9485ab0b3c7f78ce2859f209c6c142cd9b4a0b3467182ef000e360c1678dc7061a35bc0918b71188e0134110826d84da34d2167c62d06090b361778da509c20fa43c287ed06160c5c6b78dc70bb2001c48f8d82830f1b6c40c413d812236fc64d8c03022e04f46e0846109ee001c09f8d9503aa44ac4bc82f71add04f60488dbf1806311c27b80072256185c87c90651ade36547bf86790ba2098c6e282f71106162c151897901fe11946d2804b027a0b341f68d351b860ffc6dc8db10a8a061a14ccc9b035a3652055cdbf0816371c0558da509da001c138865119363a3c3c48701181a3652055cda51b7e11940928c470156360a148d0cb1b610a2612b826d1a6a09a449481aa84e70ffc6d841ab9b86311c0bc8d6f05e6048c09f8da509c22dc47a2846524c2371c6df85e300a20c6c0d58db100aa00920d5cf3d212e273473840519ade0bcc0918da516e204fc93081791e8a371c2328dbf0bc63654235802f1722)))) (q (q (q (ReplayFast.packedGroup 6 0x24a4031c08300c5039643b892708760392099cc010f121bb40d68839001e04ca0c6c8150b45043e00390748107020c087418788220182087d0730ab1020e087807d0b0a086c0414183933a3aca00ac00703220054192409d813a28ca0b4c63f186902765188903143e48dc517407f80fe02720b3cc79064e32920b1cdd7049233a20acc2951ad9054e1818cd6827b07d4175413b9a4a3c5425f41358062158206ac4df01a903de29d80f6825f080c0e740eb81d6007208cc6bf0845023e003917080cf023c0d2405f8936079201fc29f0dd100ee0188568805307f412640178052005c18b80b08053005c026853b062e088c0148285061638dc9394029823200fc026825708160eec2d7809f04ce00744cd8c92802f05842058069002e013401d81190faa017c09780291efe15e40339272825f00a411b821102c1046601f806281e702d44618563118d03be07a8a2a81bb494c31386250515036e06e80db0d8d013e077838101e6071407e894b009e251c40a821b037503f6077838101e625044a589490bf6128449983a907921a4c40240ef9282032440a812f023203f449980c911d603cc4a5804f128e2524291877720f203bc1d1820d11fe24640f3887a825f03f449980c911d6013c4a380f312961adc34c85910b2624fc488901f12860fbc4a488150872409c0ed90a5101d046607e893301e6252c02789470ac623fc097813b0232164c2d889111f1604d209dc0fd01e6252c02789470ac623fc0978933019216dc09a80cb0a7104d64a4926510f504be0648814823303cc4a5804f128e158c47f80fd12660324475812f026a21ec1068118826b021c06586171cda2a32097c933019204bc106887b010e032c7008a8d1cda0dba097c933019223ac027894702330f744a440fd81e608d44a540c99266013c4a380f312961adc08c88ff0ac60e9c097887b041a1fe43ba8773101620044a189491282187c8d485fb0192199c07e86950b7904be079811911fe013c2c28211010e016e02d81168233046443d808710dd046610d8919026a2522077c94901e6252c02789470ac624cc40a83a701dd03ce07988ff009e251c49986bf1efe1b0c1c083a51eee1dd43bc87b50e221dbc08c8213010e273c25c8943128a250424c885503160c2440d891916f6248c49780b31822461208cc0f311fe24cc02789471efe0e047bb87790e221dd440587b5074a073c4a481190d7e21ec06980b51286250430f812f01fa18bc09d88b9037a07842338474827711b422f81b503c211d2097c0b50e220e946618eb11982078c23681b48233250407988ff12663dfc1c083a5025e250c08c89cf128a498c470411982323dfc1c0812f1292013c4a389330be603cc47f8f770eea202c0e7843911d612c4491887b171a32aa097cf7f070203cc47f8933009e251c7bb877510160e944a089490be61afc4a1861f0c5e03f42db887b139e0b8c4b0894524c6111c7084119926603cc47f8919073e3dfc03040f381e617cc0278947025e23ac4a489331efe0e040e7843881e7046416d8687093204bc40a804f128e24cc35f8f7f069612441c08945125e008407983cb0ee204fc3af837b037d0466097881506de3dfc1c08161023104be10d8fb1025e3dfc1c0891905b625240e78933009e251c6c580030b6e22444a0412f825e04ec10d8368827721ec4a4893306ca246409ac941004e250a097c933009e251c19c8f7f070203cc3ba87b5139e25144a083c712320d941d6892280c306641c0404f925224cc0b48949009e0e0403e887b025e205447586bd00c249d449f80e10c3601b42068f3d003104be030812f24ea24fa097c92900fa21ec07084251266252435e806102d2013c1c080b5074a3e0c036840d1e7a141c0318196809f01f443d820d22523dfc7d48941128a252c24c83a70bf6013a030c53b11d6147403e887b126608344a4848700c103f647f89330d7e03f41c083a5041a16dc05a8f6e81fb03f42d785b7126623fc7bf85791f9a252a095c8151b7504660a58cd8822b3dfc0d78380822706bc0ea8380821b28ac5138a25143648dc47f40979efe025c2c2404988160122078c08707f103a68bb8ac712360d4c4ab40c986ba18bc4a585fb128102ae0b683da813b056422c407fa31604d2033c5a10b3e462a02ec03109ca20c2028c5d9006a0f4417d87c9024609ac747877d043a3d143bf81a90d6a05d408e82170529013e35c83cd0cd100f62188095025e0e22011c5010b6e2d22001c929000610040c3400392523694001804f1fb2371c0208d83004600f46238db100a209a469a850901550146001804f1fb2371c4948da5007a311c0208d830046095c6e180e90c5a2e92027c03d0006338c011804f1b06115c144404f804600f413881148083011c09d40238046010403f804f00462204001804f0bde2a240208023080e00f4404850705260462027c0031e42010601184071b4a01040018ce324c211bc6e385e309d60142011c04f1b8600f41ff8022809f019c6e18003007a311c02e8091009e097c6c1405d99c601046e3805d0691013e04e8067007a311c6e18db119c600bc0018b91012213dc6c181791a4a1b841fb84570dfa047c6b7814d1b2a06b40d88c9b009e391c18e81ab1a69027601e8dc305de3bdc01140678006011c09d8edf0082000c6c1809d00ce) (ReplayFast.packedGroup 6 0x19443840c380ca22fa05ec065113902ae03288ca810f019445a40839182019604381170426019404380ed023501f66cd825f1885019604381171252021c03e806502e21034035924702590196494808700ca084c206811b01d601bc04181bf08ae06ba041c083010e084c4948065081a046c075804301ae13b403780bd045e40fc0658533075e02ac2f58186815701bc49481ae80cb010c109808702fe02ac032822e815705fc10980870156032c75f806589920192055c0430426021c055822723c902ae109817f010624a40c18043033602ac2008003045a030c07b40ab8086021c0da80aa83370cfc2f1926309ee273c309418381d60ad20a7c037029e1bf43c28f5507d6375202cc31d00b208ea09bd1031bb104560e981d11f661a2442b40fb9afa36246c58323188103de00c8e7b1afa36246968d8b0b6e09d205ec4ed1de21562054c1791055029e00b8f8c813f317c1fb80bc812f0bbc30b4085802e1722024c30d105d00561328014808b005c2c2401f8c7e3cca00dcf7f070219c433e806f05b6005c8d68565086224a4041840d03360bb40408085033e000c0418017180e016c56d849d026e043200bc4f300360b6c00b8f7f21da064403e883f24e614ec2058097009e168c6208d8d00e6462200dc2db0772005e16d807d01a606cc00d85c10b3624a42068017003e011427983c2808b06cc0cd825703220b6c02d809f008a492a00fc2db09de45e408a858680373f7493982db014e2ed487680a9032213a42e18407241a012400d828104a2007c0378183152a06ba053c1910d82029c2e640a985b601f4069819103f207cc05486c101ee17347d0852f00920e1c15e40f781ee07f40d9807d0b82168407d819d1252066a0cec57705b606cc03e85af0322095c7ae840d002e027c0c587bf1f6102a616d90ed015213cc41f40a985b62ed487680f7015207cc0fc81911fba1b147dc8e63125204e42558119102a193c73d40f785b606cc2cf819d01ee173436084f30b0d062e6498d7d006a062a0d9c2db032206cc5da81bb08060ffc283806b07f906ee3628514836706442bb86c10ae20ffc0d9859f0806141c03591170eca07fa0d9c3ff03223cf4201850683370134206409f80fa16bc202818b013e0b240f5418b9afe36248b48d7c83071a84152401185ee004205dc59d017505ce09490ae82d30ccc8148fd7146d04b628c83fc81fb021c00b40e789ca04ca05ec1b319b102ae29591bd1fee450a037c0ab067202f40c1840b080213ac7c88fb1214601bc30991bd08fd01be7d8805b009e17cc1718f7f0d86273c28984990ce60e0421e8225025e051c30e80fd076e0d741c58aef148a2bd4073816d031601bc1c940fd95862af48f08abe815702f402781830a76102c27585f30a3a3e4402d80fd05c63dfc4e78499070204bc0a380ab244e22ac23840fd80b6013c309819b15ee2b0c57d80ab148a082c8e3813f0b260e0483c856f01dd02f60c1853b0be6147409681691efe03f402d8381017a051c055922702e62b02055caf715de02ac5614169825a060c29d82570006100427585f30a3a087c07e805b0c2e184c0cd8af715de2bec4628ac3087645d48e3838b0eea1dc41c0901f1d762b745228aad01be164c0b482bb06e211cc3118354833717cc31a880f0f721c2486c8abd02da187c1c98f9f157e0e0425385e0825b060c299853b00061004275851d025a087c19c85f3009e3ec48518613146e177c23f8901066207f4119819b06ba2af445a8ac1147e187c06f862f0a5a15ea0cdc04f15ee2bec4628ac3148a10ec06f838b0af610dc75d87710e1a229c556412d830614cc29d8003080213ac28e804f1efe3ec485183810c1e072c02d81470a7e04b457b8ac308761afc1c584d113d210640fc8af5230a062c24e8021137d04b61ae8abd0aba2b0480f84d113d2106435d8a3f03f22afc2c99185093a04b454c41838336060c009840b0a3a0b8c7bf81bb00b5066e0c18013081614740cd805b00fa3dfc0ddc04f102a06341c08c41028e01cc29f41838026102c20384eb0306184c88786c50632098a0d7c83300b50606281816e80b7016c08c821b035e3dfc55d8ae7161e060402741af957629ac1c083a100c106062e58ae080b72b9c027805b035e22f45728ae102da082430f86bb1576490c1ae877503521c1440583ef030218dc036851d046106be55d8ae115ce06bc1ae804e835f016c45e820d1252046429d8a550eea1fbc027405b80fa2b94512805b0702000c2ac8abb1eee1dcc39b87751016013c573835d1dc602cc35d8ae1234216dc153405b8106021c512820f00b5054621d88f08233046403e88bd15ce279c026804f06be01cc6208151032217220a8c11900fa22f44f38ae7009e14745708f6b0d7a2aea08ccacb13ce2b9c027835f15ca1aec55d81190eea202c8d08ae0826f355464f829d1b31047e3808151006e04dc0d784651ae200dc380813702a2053408f81af08de0fdc6bc41af835e179427b830d0c3106d627b830d0ca106c612e8078835f1c040a88457027e0f8441940698a76018e031808300d2029c2c24063880e018a08cc119009d06ae47789f313c227b491b89f88353082c5668a54834b4934625419d899613542a789e880ff12cc25a8225090a01fa0cdc4eb0586060a0ccc0830769065e29d836e8323)) (q (ReplayFast.packedGroup 6 0x4400e8ca317e20a6c02b81c280b324a46d68011003a328c01680470096375402c8dd91dbe43ec12b81811a750166494804b1baa36b489987810d9a1e143f690a700220adc69d80151aee17640208dcd08c61824028c2f91b39012e00184071b5a00c428e801100de10046ec8db509ce015405383e704ae1dfc3c4811d0dda0074009835b1dde1dec65180571b1635dc177829b104a176405c91048023012c00880131ba900460288929214e016428e8dad07a2012c6758c4d005e30043bf8e6b016a031c00380111aee005469d8019042a014c0c08bcd2186021481b831b0566037c6518177015240fc1bb86c701323562008c9291b5a33ac00880b580b201440258c4d016a095c0eb8056816b17cc49490a700b236b46758c010f121b943bf8e6b00a20f440258339189a00bc5cf8007016a34ec10a8053030204d45e690c3010a06c435d831b0c420acc06f8ca302ea05dc0548633207e1b1c4078d59013207b205ac04b00b2014462690fd00ad01464948dad009633ac05a801504ca35dc0288ca303ae00466ec80111b3901460258059189a24a405a80151aee09946d68ceb173e014409b829b017606b46ce40518022014205ac929214e016428e8dad189a34ec00c9166815304940918dcd1d4a35da025c01700b231346c5804b04be09646ea81711a7501ee0d18bb707ed012e6758059189a362c0bc802f009636b405a87890dca01e403d800d015237640378dd5214e015c6ce82fd1276047c6e681a303060fda025c04b080e3752025c04b19d601646268179005e0ffc6da90cb0dca1f7c06a879d1bb10166026840904ae36b4675840b1baa429c0708dd904de099c6c58d3b0806000c6da80590e461e1c05a40598a0600dc02c909d1aee0c6c1868ea51b9a11941f4877f0f021b24366907d22ca3c1c21d8341069a2392070ce8f0f021b34026826f04ce362c2bf8d3a816b36b467580371d1e37640378dd5214e0f9a053cdd500aa36b4036806f1bb2139c012915d0026362c0fb801d00ad021628180ff020604140168053042a2e7c8538dad07a205bc3fa8bf7004a1aec3bf8e6b179a08e40b590490fe21fdc3a981ed0642049c5ed4017816a24a4053808500de005c73d805a814f029c40a40c983821f1a022c29b008902b66be84091881021e4b980ea80e708048998dd480bf1afc4df401f809e007c7bf805f0701007e0568abd02da021c00f89dd00e608245628ac30c3e1ad41fd8bbe80bf021c02f8ab901c22af40b6801f13ba01cc104804d163202b406486f10dde1c141a2817b034e310a064c087003e2774039804d015a310402f8ab90412054456080b5831a0212056c01f1029017e043801f13ba2af40cb8ac1209e2b0a00fc01f1efe0e0455e8ac3009e05b405687bb0e160d5c530812f010e017c02d8f9f2146136c51f811b030a06248c28a9880bf007c7bf8381157a2b0c027816d015a1eec385835714c21edc2c4805f025e021c55c81cb01c2042c05a821b143502b65618abd009e007c30f902f088a02b42288abf0726016a056c05b03de2af40278ac3003e1b0c30f8393157e129425c405f809e007c55e8ac30c3e14ec93a8be500b6091c02f902f0726111455f87a5015a114202fc087157a013c29d927515720e1450d801f0d863e8c51f859701be05b47bf8381025e1ecc3db87bb0ec21d0408d81eb0572061454c82791e1d007e02f8381003e14ec93a8ab90d8a3e8c51f8ac3158a1ad455e861f070a2f945b1804f143605b43298a9900b60fec0e291d7137a2a0c19c88a480bf007c3628fa3147e14ec93a8ab90b2e2b145618abd019244a402d805f157d007e1fd801f070203245608ac3158a2af402d8145157e12dc00e8ff0828b1ad430f839300be135c93e87b10b62343200fc1a3158a2b0c55e805b07f612840e2820d009e051c8d98447157e068454c81450e26007a106cac300b62b1454191d7009d05161c0812f153200847984067828e05d40a28067068904660a5838080b3096c02c401f873a007a008c0370021005e00b8118840f005c44d41d3802e074a034c0690555073e00b81ce840306446d641ff802e301a0fec017235900a60f8802883f3005c7d341df89ce077a0c7c3e1031d07d6018837883d70e641c740678066019a02fc6b500bd079e2378bc8819b317c79080cc83cb0794032c01700c9006e277801b0271079627782db002e0db20f1c381145602d407541db85b601120ccc017033106a694b8842825b16ac8f94089811233a2090c12119b1046e1de80df0679032e065811b035204b20cbc017079d030e07580c3010e1fbc7f9418d800e065a08cc80903b60ecc29d840b080e04fc037851d0d8a408c0278119031a3cdc0e68073049d076e29d840b080e141c29786c5152a3a8412840898112000a0ebc043205907567bf80d2816334cc03c406580ca02c20e9c06505d9039603280e480ff019403f40f380ca03ca0e8c0651c7d073e032831281a30194068401d80ca00720e6c0650a7d072e032855c837b019415641bb80ca21ca0dac065048906ce0328a4e835f01948b9419f80ca22b20cec06522a5066e0328bfe830f01941a8418380ca2cda067c065019d034e03280d282ff019443f412d80ca224a08dc065111d045e03288b081ef019446440ed80ca22da075c0651189035e03288a28197) (ReplayFast.packedGroup 6 0xdc316846f06020c12015c4dd00520274021801d1e124154177802b1886308c61f80371802048c5a483830efe130c1cd914c80570bbc27b85f309ba44cc018877f0f120e0c08e8655210600ac66d8e8519ca0e6c0b9402b82f224ec08f83b11b2d005600e8029189636ac6c48ce909ca1fd40bc80250f1200344158dd720aa366c177829f023e056c6ab400f8022010c00e80290012000c05081a5011216dc01781791b563b742728789004a00344158dd71e12394449d811f00f6372a005c009000609dc00b800b1dd6003c5458aed003a004405081a5011216dc0bc8dab1a72058c81b400f801209dc0058eeb001e10341f789ed036a032a007c00904ee04aa005c00904ee005c00180291252002c2db82db0021002e14d80171b560b6c00740098012002c4948c44801706440088003005616dc26e8009000e002c12b80191dee005420689d3006a325c19580c900ea353c01d829b0506363c0458395072e185201dc0071dee45147f4823e806b00a40ca400b8322004426e80030b6e001c00b8265006a0124014801d1a62027482a8ef119ba45942938daf09961f5c159811d21d6353c13d800b02b100d60c88011000616dc00b8265125234c41ba8c96805702bc004c1910022000c27280090076010462587f50efe047402b802b04ca00d400b40578006064400884e50fea1e143f687890e0200c45cc83e1000e415400e81951bae058c6748d3922ce40dc083810102ea015c2d985b91b360c0c5f6865f07e20cf42ea85d30669015e00e8ce907c2058c6eb81910022366c02b830303bd010600181910022001c2db801704ca010482a801d00c230cc56a8c2280c300c409a83831a7a197c6974041800616dc2728041026a32240828ee48077064400884e500060a6c014800f002e0994015803b008330cc5fc8c14807700c401d84c1169100ae6258ca102ae34e2007c01109ca000c2db81a5194209f40e38e948013064400884e507a2001c19c800304ae0064119801500563b743bf8789023a1bb400785b7034a39345cc826104321c9c01a829b005232840048be31d2a01c40d18203011a019c0b08088806b00540c880031c9a00442db80071d0208ac7f48089063634846eb400f800e095c0158019001e00d47408fe91de60014627865d00e900d600382570056003c0c8801100063b743c187e309ca0a6c01484bd0caa00d41628c4f0cba3b9201ac029000e185c652402b805600d4018822900523052007c5f300320054119825700060644008800706723b743bf87890f061e9c37687e300c2003c625826102fa35d43958041003a3e1c3b78dcb19420a6c2318b7921122f8c24f84bc80c3001c030400f8322004476e87830fc617cc1f0801901760a6c740800e817715a425e84c10bfa149200bc017035502e600b80e4813b005c04e40b5802e03ca055c01701e902a600b82e6814f005c0b840a5802e087a04dc0171535026600b82be812b005c0bf408b802e045a042c01701ed01fe00b80ec80eb005c06b4073802e02aa031c01715ed018600b8a7080af375c32f8d9a809300a4087403f8b6e0042007c017001e0044028800505de000c02d883302c6180430185b7063e2c4468187a4801f0bbc0f2400b8a0639ac1468bcd02ba369a002c9291b5e01446eb84e119da00dc1e880570a6a01246cf8191002a0b2c0088d3d042a00140148043011e06bc6278dbd00a6434c0c780250efe08240a081490d8e026c0fa40058022375c6768daf006e140c2708ca505d20a8c0d6888b03021dfc3c18bc50b6239ac01f800b001e022c049808d223a356c11d8dbd0572156c002873f12ea053a02bc04900a2006400a853480a3004c29a404985d604f40a98d788053016c02b84f7055e00a49349082805300a400e892905bd00a600b82af0022015c021801d210a01bc00180490d660134040819b005247344d785b701d1012600b8057210a13dc1548043055e007414d8049005201644d7800702ca01444be806080b3005c074821b0bcd00a625a85e3089200a40de404980de000c00881dd011206942db91cd1b56355c04885eb00921394600854701423944267878902f23a4408f405780ae24a47bf82a9003a12dc02d8b291066116c2f581bf06cd015e02d82a900860abc00e80570d0e283c2c080c50306033c5e0801710664a5c03f405792520074154805700422ca202bc5eb1e0a12ac16340519df6186201ec03d003a011c16c851d027e007c02780511b760732028cb0d0436205201ec04b003a101c008800309da011c16c840100de3b3480e8533007a01d415089b103b100f60288095026200f2028c017003e0ebc0e8810d01de0d745d7404b802e018a016c5b7000500460168c4d044200b46268409002200746518dad006a1acc6c58d3b081601346ea8019030202941c6402d802204440538d77005a00440258dd9071a362c00380411b9a04a4494807300ae1dfc132811d06d60c6c028910880af012c00c8d3b002200746518dd51b5a429c0429166805b00b40538d76805b02646ec8929009637546d691330f021b3402c8d8b04be41746da8011003a328c016816f09863ef469d87850fda429c02382f501c6181c54e84630caa37446e681311e6e2354001805716ae2cac6ce808b033e3a52053c35b002102660258dd5125236b402c8d8b04be))) (q (q (ReplayFast.packedGroup 6 0x1400a800c80433dfc36184b9094a126400a806f0922008200ac00703223dfc16d8001017d001e00a8007001d008602d8021009d001e012802b0ce6016c7bf83810932008c361804f025e0084017803101ba001c4524031803e018c35f805b009e051c851834f152100be00f81470c22183c2f9835d14aa1af459187790ee2237c07c861d0d321c4475d81e903c208940db8e390b5202cc158827901320ae48c18a38804300841c0402b804a016c7bf83810932008c248804f0043051c00f80210372018c0758a5d00bd009601186c31efe12e40f881f31f9e1a1c3428fd70c222f3c2259263052e013c1c0805b0042051c66d830f1eb60c540b490a30485008e42287a5039e12a200dc073012a021491b807e802f000401f809c800b01341378004802b0b6c0074005800a3ec4026821b001f00040864005809a095c001800508061024205800f0142062a007c05b03320b6c00d81f90199001600180050052034a002c00f01a2013c00f820b0816102400286b300b602cc0368f7f014a00540568cd91e7e030c1e88acf180200dc0a188590212036c3bf4015801e129c7bf804d0932013c00f820b06ba3ec40318afb15ea18f416e821b1361003e00f840b000a1acc0268081009e00e4036800f027e00540c98f7f0422029425c8b0b0d421a7c851835d1f622294031811511f2077200ac18302bd003e00f840908061acc02d804f001e03c40c186a3013e0d740438062801f0134040803903263f7a000c29b00022fc4494802b00220074018805a8003008c494800f0002016c73d803103220042007c025053641cc00880231252005c0078cdd1b5e363c18180a8801f009400a800f04ca0a6c0478ef109da132c12b90730022008c019802f184633a4663858f00a6017488e82b3207d00ce14d8c4f1bae34f46cf805300ba447414f82b321d6356a017ce8f0f021b343bf83d1004a0054007826505363bc4276825720e6004400b81b301520c0c6cd8d2f1a9a140c37985f72159003e14d802520e600440218023000236346bd800f191d009601280230002001c032802e804b0004011800700ca2eba011c0010046001c0128baf005f06cc647402d99b235a40918d7d1fea420c4d74025802e0a6c09c4023802e185a000c02b000200b402180110536008c037896f01b244942038257000600940178cdb0b1e33b4007d02b0cbe003a017c179005e02c436e86e50d9239ac3c48edd1b4234c4340907d0636109405c40258536310c627829f0cbe30dc007902a804700b40218011053600cc14f8023004a095c775801515da0bbc49a8035007a312c6228205189d00f614d817904be36ac6ab8dd72056068c0f340359846097c674402580460044019829f000200b449481b30b1e353c61b8d5109ca01540bc802480470044019829f000200b4021829b0812000c0aa819d0b1e353c6ab8d51006e008a019c00100220a6c66d8d911b36140401984091b1e077401b8525009245a2019cd9b09ba310c03e805502f224a40128d8e800300b42018033080201f40004033805a004414f840300860a6c2008001033a14a2016c011007a011c0168041080600d40228179005e00cc6508c9509ba0bf41ff8003181216dc3fa83830f120ec408f40338022100c01a80450546366c26e8011006a0ffc4798329181100b60088047007a0a6c01680330546486c60a85010812101460480030b6e45a42928257171248d2019c02d053632546cd8c43006614042048c0903ba222c292804984ae18b45c48d9e805b0044022802d1b3613743d7813a805b0114008921b09ba00b409d404799b60a8c63c404580da382403e403d80220a6c8928401080e101460484e5006a01041f387890dca029c2008d33000600f40bc90c1104a0964644404199320a8c6c8403d80da029c20081fb18c634cc03b403b881600f2018c55f0062005c02780350d662ebc02080aa8063157c6048031008a118c01d801700da0d6c0238049192a327432f800f1ced01262af82a105360b9415180b51b260ba404987890dda23cc05b4045994a0a8c6cf404186ba026a01acc150546310a015c045002f00d4015829b116600d400b81128077059c1518b28806b12647bf829b01a6013c1c0805b003e0e940dc81e3192900ae03280690536002c201801a803303f4025800a802f0a6c0ea401580523bca007cf7f15f6007c0278af1246e016a005c1990016002449484f304ee103479e82db03b6081c0fe86c30a9e1e82005c4f31252002c16d840d03fe2f82005c019001500360048929110e000c7d880a1122a324c7728d7c80030004002c02903a500064948011003a00a400580090006003c00b809d081a01ac28c8015000235f46228cdd005e05e40028daf0c5a0c0469187dd0fbe3cf437f86e30eba01e41b1800d0636053409681a3035100166228d7d003a33740bc804300523c2482a8d8f053e353c19b80a31efe03040c9828f1259000600480110052003c04e801500860074001800118822e0466c8ab101f644cc5a4877f0f0213fc27e811d0d9a12ec35a80051b1a18cc78488071ad20d0c21a832e800b197c6bd400189ba00740158035226600c43bf87890f022d241c1811d0e021b3426184ff09fa12ec35a862d024200140bc80251276047c000800d1b9e12841b9845705a635e201acc23189e) (ReplayFast.packedGroup 3 0x22000c03b000a00240018d8900020074650800b04fa061c10d81b48007000c00c803f00b6005c01d8009003a01646dd801a802b086c006400b800602740058009002e146c650827d037500365308a73009e0efc02d4007801a001c7bf8381025e007c0c18e45009e052c7d880150eea07243828edb14d9005652a923900c50036003800d1efe05841c0814b00b6007c25a81ef000a00547d88cd900460084228809106950086010801e80470f1c24e80bd190630b40828d1c8043020c5758af5004e29ba006c6c30972129424c805b1efe0e04003804f0232058400685f3003e07245378a7323c229b2006c021000e)) (q (ReplayFast.packedGroup 2 0x1400c8a12800b000c00a88148007000c003813f0009001e003800300123362003c0010006002c16d80291926004414d8cd9002e00346bd81ad1252001c016401799b224a473d80168033001c04b40179b1213744948d7d026635ea006c30d0019002e113800c8013016c0a4804e800b000466c4003800a) (ReplayFast.packedGroup 1 0x1e0004001806f00060144001806f00020054001800500520b6c14d8815080e33640088d7d192635ec73d80e6800b004c001c0010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26079 : (runProg 6 (evenMask 217) (s26079,get4 s26079 0) p26079).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 24] [30] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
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
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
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
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h82 h88 h94 h96 h100 h102 h104 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u112 (R u108 (R u100 Z2273 100) 108) 112)
  have u106 := (R u112 (R u108 (R u100 Z2279 100) 108) 112)
  have u124 := (R u112 (R u108 (R u100 Z2285 100) 108) 112)
  have u76 := (R u112 (R u108 (R u100 Z2286 100) 108) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s26079 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3847,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R u79 Z757 79) u111 111),Z5328,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z6663,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2981,(R Z7672 u104 104),Z2981,Z2981⟩⟩,⟨⟨(R u100 Z177 100),(R (R Z4749 u76 76) u124 124),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1048,Z5597,Z1048,Z1048⟩,⟨Z2319,Z6895,Z2319,Z2319⟩,(R Z3225 u94 94)⟩,⟨⟨Z360,(R (R Z4945 u76 76) u106 106),Z360,Z360⟩,⟨Z1304,(R Z5827 u107 107),Z1304,Z1304⟩,⟨(R u49 Z2597 49),Z7117,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3420⟩,⟨⟨(R Z590 u44 44),Z5115,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1494 u94 94),(R (R Z6353 u24 24) u88 88),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2801,(R (R Z7504 u24 24) u88 88),Z2801,Z2801⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3878,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u82 Z904 82),(R (R Z5371 u96 96) u124 124),(R u82 Z904 82),(R u82 Z904 82)⟩,⟨(R Z1922 u102 102),Z6733,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z3025 63),(R Z7752 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4820 u107 107),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1086,(R Z5662 u96 96),Z1086,Z1086⟩,⟨Z2367,(R (R Z6956 u24 24) u88 88),Z2367,Z2367⟩,(R u127 Z3249 127)⟩,⟨⟨(R u1 Z411 1),(R (R Z4980 u76 76) u96 96),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1364,Z5982,Z1364,Z1364⟩,⟨Z2656,Z7162,Z2656,Z2656⟩,Z3500⟩,⟨⟨(R u79 Z660 79),(R (R (R Z5158 u38 38) u102 102) u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1512,(R (R Z6394 u24 24) u88 88),Z1512,Z1512⟩,⟨(R u127 Z2841 127),(R (R Z7522 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4248 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z949,(R (R Z5457 u96 96) u106 106),Z949,Z949⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z6794 u24 24) u88 88),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u63 Z3140 63),Z7852,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z275,(R (R Z4871 u38 38) u102 102),Z275,Z275⟩,⟨(R Z1176 u88 88),(R (R (R Z5722 u38 38) u96 96) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u49 Z2514 49),(R Z7021 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u127 Z3292 127)⟩,⟨⟨Z462,(R (R (R (R Z5022 u38 38) u76 76) u102 102) u106 106),Z462,Z462⟩,⟨Z1398,Z6049,Z1398,Z1398⟩,⟨(R u49 Z2701 49),(R Z7336 u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3540⟩,⟨⟨Z702,Z5203,Z702,Z702⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6470,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2886,(R (R (R Z7548 u24 24) u88 88) u104 104),Z2886,Z2886⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4615 u38 38) u102 102) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z992 u18 18) u24 24),(R (R (R Z5533 u38 38) u96 96) u102 102),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨Z2143,Z6823,Z2143,Z2143⟩,Z3196⟩,⟨⟨(R u15 Z309 15),(R Z4920 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1277,(R (R (R (R Z5796 u38 38) u102 102) u106 106) u107 107),Z1277,Z1277⟩,⟨(R u49 Z2544 49),(R (R Z7087 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3355⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z5074,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1415,Z6147,Z1415,Z1415⟩,⟨Z2757,Z7447,Z2757,Z2757⟩,Z3591⟩,⟨⟨(R u15 Z731 15),(R Z5265 u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1712,Z6555,Z1712,Z1712⟩,⟨(R u113 Z2943 113),Z7599,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3859,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u15 Z763 15),Z5339,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z6691,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2989,Z7685,Z2989,Z2989⟩⟩,⟨⟨(R Z188 u76 76),(R (R Z4759 u38 38) u102 102),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1057,(R Z5605 u96 96),Z1057,Z1057⟩,⟨Z2331,(R (R Z6918 u24 24) u88 88),Z2331,Z2331⟩,(R Z3229 u94 94)⟩,⟨⟨(R Z374 u24 24),(R Z4952 u76 76),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1318,(R Z5851 u106 106),Z1318,Z1318⟩,⟨(R u113 Z2621 113),(R Z7130 u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3437⟩,⟨⟨(R u15 Z621 15),(R Z5127 u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1499,(R (R Z6363 u24 24) u88 88),Z1499,Z1499⟩,⟨(R Z2805 u102 102),(R (R Z7509 u24 24) u88 88),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3641⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3882,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u82 (R Z911 u81 81) 82),(R (R Z5387 u38 38) u102 102),(R u82 (R Z911 u81 81) 82),(R u82 (R Z911 u81 81) 82)⟩,⟨Z1984,Z6738,Z1984,Z1984⟩,⟨(R (R Z3068 u107 107) u124 124),Z7758,(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4829 u38 38) u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u82 Z1108 82),(R (R Z5675 u38 38) u102 102),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u112 Z2390 112),(R Z6964 u104 104),(R u112 Z2390 112),(R u112 Z2390 112)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u1 Z426 1),(R (R Z4989 u76 76) u124 124),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1375,Z5995,Z1375,Z1375⟩,⟨(R Z2671 u36 36),(R (R Z7293 u24 24) u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3512⟩,⟨⟨Z682,(R (R Z5164 u38 38) u102 102),Z682,Z682⟩,⟨Z1516,(R Z6405 u94 94),Z1516,Z1516⟩,⟨(R u127 Z2850 127),(R (R Z7527 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3699⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4480 u38 38) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z960,(R Z5491 u106 106),Z960,Z960⟩,⟨Z2099,(R (R Z6800 u24 24) u88 88),Z2099,Z2099⟩,(R u127 Z3154 127)⟩,⟨⟨Z285,(R Z4891 u107 107),Z285,Z285⟩,⟨Z1181,(R (R Z5730 u96 96) u124 124),Z1181,Z1181⟩,⟨(R u113 Z2525 113),(R (R Z7068 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3318⟩,⟨⟨Z475,(R (R (R (R Z5027 u38 38) u76 76) u102 102) u124 124),Z475,Z475⟩,⟨Z1402,Z6071,Z1402,Z1402⟩,⟨(R u49 Z2719 49),(R Z7363 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3555⟩,⟨⟨Z710,(R Z5220 u124 124),Z710,Z710⟩,⟨(R Z1628 u24 24),Z6487,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R Z7553 u24 24) u88 88),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4672 u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u82 Z1000 82),(R Z5541 u96 96),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2153,(R Z6837 u94 94),Z2153,Z2153⟩,Z3200⟩,⟨⟨(R u79 Z328 79),(R (R Z4926 u76 76) u96 96),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1285 u81 81),(R (R (R Z5801 u38 38) u102 102) u106 106),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u113 Z2568 113),(R (R Z7092 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3375⟩,⟨⟨Z512,(R Z5082 u107 107),Z512,Z512⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),Z6163,(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,⟨(R Z2776 u38 38),(R (R Z7489 u24 24) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3598⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5279 u38 38) u102 102) u107 107),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1736 u36 36),Z6563,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2953 113),(R Z7614 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3864,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u112 (R u79 Z788 79) 112),(R Z5352 u96 96),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R Z1892 u38 38),Z6706,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z3009,(R Z7721 u94 94),Z3009,Z3009⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4775 u38 38) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1070 u81 81),(R (R (R Z5623 u38 38) u102 102) u124 124),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R Z2343 u111 111),Z6936,(R Z2343 u111 111),(R Z2343 u111 111)⟩,(R u63 Z3235 63)⟩,⟨⟨Z390,(R (R (R Z4957 u38 38) u76 76) u102 102),Z390,Z390⟩,⟨(R u82 Z1328 82),(R Z5872 u124 124),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R u113 Z2632 113),Z7135,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3456⟩,⟨⟨(R u79 Z645 79),(R Z5136 u124 124),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1504,(R (R (R Z6373 u24 24) u88 88) u104 104),Z1504,Z1504⟩,⟨(R u63 Z2814 63),(R (R (R Z7513 u24 24) u88 88) u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4016 u38 38) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u82 (R Z915 u81 81) 82),(R Z5405 u107 107),(R u82 (R Z915 u81 81) 82),(R u82 (R Z915 u81 81) 82)⟩,⟨(R (R Z2024 u104 104) u111 111),Z6747,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z3093,Z7766,Z3093,Z3093⟩⟩,⟨⟨Z244,Z4846,Z244,Z244⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z5692 u106 106),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6992,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨(R u65 Z441 65),(R Z5001 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1389,Z6019,Z1389,Z1389⟩,⟨Z2680,(R (R Z7310 u24 24) u88 88),Z2680,Z2680⟩,Z3522⟩,⟨⟨Z690,(R Z5178 u107 107),Z690,Z690⟩,⟨Z1520,Z6418,Z1520,Z1520⟩,⟨Z2860,(R (R (R Z7532 u24 24) u88 88) u104 104),Z2860,Z2860⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4532 u96 96) u107 107),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z966 u81 81),(R Z5514 u106 106),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2128,(R Z6807 u94 94),Z2128,Z2128⟩,(R u127 Z3165 127)⟩,⟨⟨(R Z296 u102 102),(R Z4907 u76 76),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1259,(R (R Z5738 u96 96) u107 107),Z1259,Z1259⟩,⟨(R u113 Z2530 113),Z7076,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3323⟩,⟨⟨Z482,(R (R Z5039 u76 76) u106 106),Z482,Z482⟩,⟨Z1406,Z6111,Z1406,Z1406⟩,⟨(R u113 Z2733 113),(R (R Z7402 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3561⟩,⟨⟨(R Z720 u94 94),(R Z5228 u106 106),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6522 u94 94),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2912,(R (R Z7562 u24 24) u88 88),Z2912,Z2912⟩,Z3771⟩⟩,⟨⟨⟨Z149,(R Z4734 u76 76),Z149,Z149⟩,⟨(R u82 Z1011 82),(R (R Z5556 u38 38) u102 102),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R Z2159 u44 44),Z6846,(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3208⟩,⟨⟨(R u79 Z340 79),(R (R Z4935 u76 76) u124 124),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1289,(R (R (R Z5806 u38 38) u102 102) u107 107),Z1289,Z1289⟩,⟨(R u113 Z2573 113),Z7098,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3394⟩,⟨⟨(R u79 Z550 79),Z5102,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1447,Z6298,Z1447,Z1447⟩,⟨Z2781,(R (R Z7495 u24 24) u88 88),Z2781,Z2781⟩,Z3614⟩,⟨⟨(R u79 Z743 79),(R Z5290 u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1786 u36 36),Z6590,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2961,(R Z7637 u94 94),Z2961,Z2961⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3874,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5362,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1911,Z6719,Z1911,Z1911⟩,⟨(R (R Z3015 u106 106) u124 124),Z7737,(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4797 u124 124),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1075 u81 81),(R (R (R Z5654 u38 38) u96 96) u102 102),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2348,(R (R Z6950 u24 24) u88 88),Z2348,Z2348⟩,(R u63 Z3241 63)⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R (R Z4970 u38 38) u76 76) u102 102),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1337 u94 94),(R (R Z5973 u24 24) u88 88),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u113 Z2636 113),Z7149,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3464⟩,⟨⟨(R u79 Z656 79),(R Z5145 u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1508,(R (R Z6389 u24 24) u88 88),Z1508,Z1508⟩,⟨Z2829,(R (R (R Z7518 u24 24) u88 88) u94 94),Z2829,Z2829⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4116 u76 76) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z940,(R (R Z5434 u38 38) u102 102),Z940,Z940⟩,⟨(R Z2029 u111 111),Z6783,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z3097 u44 44),Z7807,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4857 u96 96) u124 124),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1153 u24 24),(R (R (R Z5717 u38 38) u96 96) u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),Z6997,(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u65 Z450 65),(R (R Z5009 u76 76) u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1394,Z6027,Z1394,Z1394⟩,⟨(R u100 Z2689 100),(R (R Z7317 u24 24) u88 88),(R u100 Z2689 100),(R u100 Z2689 100)⟩,Z3531⟩,⟨⟨Z694,(R Z5197 u96 96),Z694,Z694⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6450 u94 94),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2873,(R (R (R Z7539 u24 24) u88 88) u104 104),Z2873,Z2873⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4597 u38 38) u102 102) u107 107),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z978,(R (R Z5523 u38 38) u102 102),Z978,Z978⟩,⟨(R Z2134 u106 106),Z6817,(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3188⟩,⟨⟨Z300,(R (R (R Z4912 u38 38) u76 76) u102 102),Z300,Z300⟩,⟨Z1265,(R (R (R Z5790 u38 38) u102 102) u107 107),Z1265,Z1265⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z7083 u24 24) u88 88),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3327⟩,⟨⟨Z491,Z5057,Z491,Z491⟩,⟨Z1411,Z6130,Z1411,Z1411⟩,⟨(R u113 Z2744 113),(R (R Z7409 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3582⟩,⟨⟨(R u15 Z726 15),Z5246,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6537,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2921 49),(R (R Z7566 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3794⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4740 u76 76) u96 96),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1023,(R Z5571 u106 106),Z1023,Z1023⟩,⟨Z2295,(R (R Z6887 u24 24) u88 88),Z2295,Z2295⟩,Z3215⟩,⟨⟨(R u79 Z346 79),(R Z4939 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1295,(R (R Z5815 u38 38) u102 102),Z1295,Z1295⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z7107 u94 94),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3413⟩,⟨⟨Z579,(R Z5108 u106 106),Z579,Z579⟩,⟨Z1464,Z6326,Z1464,Z1464⟩,⟨Z2792,(R (R Z7500 u24 24) u88 88),Z2792,Z2792⟩,Z3618⟩,⟨⟨(R u79 Z748 79),(R Z5300 u107 107),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1797 100),Z6615,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2976,Z7646,Z2976,Z2976⟩,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3848,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z759 15),(R Z5329 u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z6667,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2984,Z7674,Z2984,Z2984⟩⟩,⟨⟨(R u100 Z180 100),Z4754,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1051,(R (R (R Z5599 u38 38) u96 96) u102 102),Z1051,Z1051⟩,⟨Z2326,Z6897,Z2326,Z2326⟩,(R Z3226 u94 94)⟩,⟨⟨Z364,(R Z4949 u76 76),Z364,Z364⟩,⟨Z1307,(R (R Z5838 u106 106) u107 107),Z1307,Z1307⟩,⟨(R u49 Z2598 49),(R (R Z7121 u94 94) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3432⟩,⟨⟨(R Z591 u44 44),(R Z5116 u96 96),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1495 u94 94),(R (R Z6354 u24 24) u88 88),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2802 u102 102),(R (R (R Z7505 u24 24) u88 88) u104 104),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3879,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u82 Z905 82),(R Z5372 u96 96),(R u82 Z905 82),(R u82 Z905 82)⟩,⟨Z1923,(R (R Z6734 u24 24) u88 88),Z1923,Z1923⟩,⟨(R u63 Z3037 63),Z7755,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z226 65),Z4823,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1096,(R (R Z5672 u38 38) u102 102),Z1096,Z1096⟩,⟨(R (R Z2374 u38 38) u48 48),(R (R Z6957 u24 24) u88 88),(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4982 u38 38) u76 76) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1366,(R Z5986 u94 94),Z1366,Z1366⟩,⟨Z2665,Z7167,Z2665,Z2665⟩,Z3505⟩,⟨⟨Z671,(R (R (R Z5159 u38 38) u102 102) u107 107),Z671,Z671⟩,⟨Z1513,(R (R Z6398 u24 24) u88 88),Z1513,Z1513⟩,⟨(R u127 Z2846 127),(R (R Z7523 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3690⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z4336 u38 38) u102 102),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z950,(R (R (R Z5474 u38 38) u102 102) u106 106),Z950,Z950⟩,⟨(R (R (R Z2056 u36 36) u38 38) u48 48),(R (R (R Z6795 u24 24) u88 88) u94 94),(R (R (R Z2056 u36 36) u38 38) u48 48),(R (R (R Z2056 u36 36) u38 38) u48 48)⟩,(R u127 Z3151 127)⟩,⟨⟨Z276,(R (R Z4873 u38 38) u102 102),Z276,Z276⟩,⟨(R Z1177 u88 88),(R (R (R (R Z5723 u38 38) u96 96) u102 102) u124 124),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u49 Z2515 49),Z7026,(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u127 (R u112 Z3293 112) 127)⟩,⟨⟨Z463,(R (R (R (R Z5023 u38 38) u76 76) u102 102) u107 107),Z463,Z463⟩,⟨Z1399,Z6061,Z1399,Z1399⟩,⟨(R u49 Z2705 49),(R Z7355 u104 104),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3542⟩,⟨⟨Z704,(R Z5206 u124 124),Z704,Z704⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6478,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2896,(R (R (R Z7549 u24 24) u88 88) u104 104),Z2896,Z2896⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4616 u38 38) u102 102) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z996 u18 18) u24 24),(R (R Z5535 u96 96) u106 106),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z2144,Z6826,Z2144,Z2144⟩,Z3197⟩,⟨⟨(R u15 Z315 15),(R Z4921 u76 76),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1280,(R (R (R Z5797 u38 38) u102 102) u106 106),Z1280,Z1280⟩,⟨(R u49 Z2546 49),(R (R (R Z7088 u24 24) u88 88) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3357⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z5077 u96 96),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1418,Z6155,Z1418,Z1418⟩,⟨Z2768,Z7449,Z2768,Z2768⟩,Z3593⟩,⟨⟨(R u15 Z732 15),(R (R Z5266 u96 96) u124 124),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1733 u36 36) u38 38),Z6558,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2946 113),Z7601,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3860,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z764 15),Z5340,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z6695,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2990,(R (R Z7690 u94 94) u104 104),Z2990,Z2990⟩⟩,⟨⟨Z194,(R Z4761 u106 106),Z194,Z194⟩,⟨Z1058,(R (R Z5606 u96 96) u124 124),Z1058,Z1058⟩,⟨Z2338,Z6920,Z2338,Z2338⟩,(R u63 Z3232 63)⟩,⟨⟨(R Z377 u24 24),(R Z4953 u76 76),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u82 Z1322 82),(R Z5854 u107 107),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u113 Z2622 113),Z7131,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3439⟩,⟨⟨(R u15 Z622 15),(R (R Z5129 u38 38) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1501,(R (R Z6366 u24 24) u88 88),Z1501,Z1501⟩,⟨Z2806,(R (R Z7510 u24 24) u88 88),Z2806,Z2806⟩,Z3642⟩⟩,⟨⟨⟨Z35,Z3883,Z35,Z35⟩,⟨(R u82 (R Z912 u81 81) 82),(R (R (R Z5388 u38 38) u102 102) u124 124),(R u82 (R Z912 u81 81) 82),(R u82 (R Z912 u81 81) 82)⟩,⟨Z2001,Z6742,Z2001,Z2001⟩,⟨Z3082,Z7763,Z3082,Z3082⟩⟩,⟨⟨(R u65 Z237 65),(R Z4836 u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u82 Z1109 82),(R (R Z5677 u38 38) u102 102),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R (R Z2399 u102 102) u106 106),Z6972,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u65 Z434 65),(R Z4990 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1376,Z6007,Z1376,Z1376⟩,⟨(R Z2672 u36 36),(R (R Z7307 u24 24) u88 88),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3514⟩,⟨⟨Z683,(R Z5166 u107 107),Z683,Z683⟩,⟨Z1517,(R Z6407 u94 94),Z1517,Z1517⟩,⟨(R u127 Z2852 127),(R (R Z7528 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3703⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R (R Z4517 u38 38) u96 96) u102 102),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z961,(R (R Z5492 u106 106) u124 124),Z961,Z961⟩,⟨Z2104,(R (R Z6803 u24 24) u88 88),Z2104,Z2104⟩,(R u127 Z3162 127)⟩,⟨⟨Z287,(R Z4901 u124 124),Z287,Z287⟩,⟨Z1235,(R (R Z5735 u96 96) u106 106),Z1235,Z1235⟩,⟨(R u113 Z2526 113),Z7069,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3319⟩,⟨⟨Z478,(R (R (R Z5028 u38 38) u76 76) u102 102),Z478,Z478⟩,⟨Z1403,Z6079,Z1403,Z1403⟩,⟨(R u113 Z2727 113),(R (R Z7399 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3557⟩,⟨⟨Z712,Z5222,Z712,Z712⟩,⟨Z1629,Z6490,Z1629,Z1629⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z7554 u24 24) u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4676 u107 107),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1004,(R (R (R Z5552 u38 38) u102 102) u106 106),Z1004,Z1004⟩,⟨Z2154,Z6840,Z2154,Z2154⟩,Z3201⟩,⟨⟨(R u79 Z331 79),(R (R (R Z4928 u38 38) u76 76) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1286 u81 81),(R (R (R Z5802 u38 38) u102 102) u107 107),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R u113 Z2569 113),(R (R Z7093 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3378⟩,⟨⟨(R u15 Z518 15),(R Z5086 u124 124),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1444 u76 76) u124 124),Z6166,(R (R Z1444 u76 76) u124 124),(R (R Z1444 u76 76) u124 124)⟩,⟨(R Z2777 u38 38),(R (R (R Z7490 u24 24) u88 88) u94 94),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3602⟩,⟨⟨(R u15 Z737 15),(R (R Z5282 u38 38) u102 102),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1737 u38 38),Z6566,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2955 113),(R Z7615 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3866,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u112 (R u79 Z793 79) 112),(R (R Z5354 u38 38) u102 102),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R Z1893 u38 38),Z6713,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z3012 u106 106) u124 124),Z7733,(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4778 u107 107),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1071 u81 81),(R Z5630 u124 124),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R Z2344 u111 111),(R (R Z6947 u24 24) u88 88),(R Z2344 u111 111),(R Z2344 u111 111)⟩,(R u63 Z3237 63)⟩,⟨⟨(R Z400 u88 88),(R (R Z4959 u76 76) u106 106),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u82 Z1329 82),Z5955,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u113 Z2633 113),Z7136,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3458⟩,⟨⟨(R u79 Z646 79),Z5137,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1505,(R (R (R Z6375 u24 24) u88 88) u104 104),Z1505,Z1505⟩,⟨(R u63 Z2815 63),(R (R (R Z7514 u24 24) u88 88) u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4056 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z917,(R Z5415 u124 124),Z917,Z917⟩,⟨(R (R Z2025 u104 104) u111 111),(R (R Z6765 u24 24) u88 88),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R Z3094 u44 44),Z7767,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z247,Z4848,Z247,Z247⟩,⟨Z1129,(R Z5693 u107 107),Z1129,Z1129⟩,⟨(R u112 (R u108 Z2492 108) 112),Z6993,(R u112 (R u108 Z2492 108) 112),(R u112 (R u108 Z2492 108) 112)⟩,Z3264⟩,⟨⟨(R u65 Z446 65),(R (R (R (R Z5003 u38 38) u76 76) u96 96) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1390,Z6023,Z1390,Z1390⟩,⟨(R u100 Z2683 100),(R (R Z7311 u24 24) u88 88),(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3525⟩,⟨⟨Z691,Z5194,Z691,Z691⟩,⟨Z1523,Z6426,Z1523,Z1523⟩,⟨Z2862,(R (R Z7536 u24 24) u88 88),Z2862,Z2862⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4548 u96 96) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z967 u81 81),(R Z5519 u124 124),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R (R Z2130 u106 106) u107 107),Z6808,(R (R Z2130 u106 106) u107 107),(R (R Z2130 u106 106) u107 107)⟩,(R u127 Z3166 127)⟩,⟨⟨(R Z297 u102 102),(R Z4908 u76 76),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1260,(R (R Z5750 u96 96) u124 124),Z1260,Z1260⟩,⟨(R u113 Z2531 113),Z7078,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3324⟩,⟨⟨Z483,(R (R (R Z5040 u76 76) u106 106) u124 124),Z483,Z483⟩,⟨Z1407,(R (R Z6114 u24 24) u88 88),Z1407,Z1407⟩,⟨(R u113 Z2738 113),(R (R (R Z7404 u24 24) u88 88) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3575⟩,⟨⟨(R Z721 u94 94),Z5235,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6530 u94 94),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2914 49),(R (R Z7563 u24 24) u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3773⟩⟩,⟨⟨⟨Z158,(R Z4735 u76 76),Z158,Z158⟩,⟨(R u82 Z1012 82),(R (R (R Z5557 u38 38) u102 102) u124 124),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R Z2211 u44 44),Z6847,(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3209⟩,⟨⟨(R u79 Z341 79),(R Z4936 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1291,(R (R Z5808 u38 38) u102 102),Z1291,Z1291⟩,⟨(R u113 (R u82 Z2574 82) 113),Z7099,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3395⟩,⟨⟨(R u79 Z555 79),Z5103,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1452,Z6302,Z1452,Z1452⟩,⟨Z2783,(R (R Z7497 u24 24) u88 88),Z2783,Z2783⟩,Z3615⟩,⟨⟨(R u79 Z744 79),(R Z5295 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1787 u36 36),Z6591,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2965,(R Z7639 u94 94),Z2965,Z2965⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u82 Z901 82),(R (R (R Z5364 u38 38) u96 96) u102 102),(R u82 Z901 82),(R u82 Z901 82)⟩,⟨(R Z1918 u102 102),Z6721,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z3017 u106 106) u124 124),Z7739,(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩⟩,⟨⟨(R u1 Z212 1),(R Z4815 u96 96),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1076,(R (R Z5656 u96 96) u106 106),Z1076,Z1076⟩,⟨Z2354,(R (R (R Z6952 u24 24) u88 88) u104 104),Z2354,Z2354⟩,(R u63 Z3242 63)⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4976 u76 76),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1341,(R (R Z5974 u24 24) u88 88),Z1341,Z1341⟩,⟨Z2645,(R Z7152 u104 104),Z2645,Z2645⟩,Z3465⟩,⟨⟨(R u79 Z657 79),(R (R Z5146 u96 96) u124 124),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1509,(R (R Z6390 u24 24) u88 88),Z1509,Z1509⟩,⟨(R u127 Z2834 127),(R (R (R Z7519 u24 24) u88 88) u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4120 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z941,(R (R Z5445 u38 38) u102 102),Z941,Z941⟩,⟨Z2040,Z6791,Z2040,Z2040⟩,⟨Z3124,(R Z7822 u104 104),Z3124,Z3124⟩⟩,⟨⟨(R Z271 u38 38),(R Z4858 u96 96),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R Z1154 u24 24),(R (R (R (R Z5718 u38 38) u96 96) u102 102) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u49 Z2509 49),Z6998,(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u65 Z452 65),(R (R (R Z5010 u76 76) u96 96) u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1395,Z6031,Z1395,Z1395⟩,⟨(R u100 Z2692 100),(R (R Z7318 u24 24) u88 88),(R u100 Z2692 100),(R u100 Z2692 100)⟩,Z3536⟩,⟨⟨Z695,(R (R Z5199 u38 38) u102 102),Z695,Z695⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6454,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2881 u24 24),(R (R Z7543 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4600 u38 38) u102 102) u107 107),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z979,(R Z5525 u106 106),Z979,Z979⟩,⟨(R Z2135 u107 107),(R Z6818 u94 94),(R Z2135 u107 107),(R Z2135 u107 107)⟩,Z3190⟩,⟨⟨(R u15 Z302 15),(R (R Z4915 u76 76) u107 107),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1267,(R (R Z5791 u38 38) u102 102),Z1267,Z1267⟩,⟨Z2541,(R (R (R Z7084 u24 24) u88 88) u94 94),Z2541,Z2541⟩,Z3328⟩,⟨⟨Z502,Z5060,Z502,Z502⟩,⟨Z1412,Z6135,Z1412,Z1412⟩,⟨(R u113 Z2745 113),(R (R Z7410 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3585⟩,⟨⟨(R u15 Z727 15),(R (R Z5249 u38 38) u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6538,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2930 49),(R Z7567 u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3797⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R (R Z4742 u38 38) u76 76) u102 102),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1025,(R Z5587 u96 96),Z1025,Z1025⟩,⟨Z2300,Z6888,Z2300,Z2300⟩,Z3217⟩,⟨⟨Z349,(R Z4940 u76 76),Z349,Z349⟩,⟨Z1298,(R (R (R Z5816 u38 38) u102 102) u124 124),Z1298,Z1298⟩,⟨Z2594,Z7108,Z2594,Z2594⟩,Z3415⟩,⟨⟨Z586,(R Z5109 u107 107),Z586,Z586⟩,⟨Z1470,Z6338,Z1470,Z1470⟩,⟨Z2794,(R (R (R Z7501 u24 24) u88 88) u94 94),Z2794,Z2794⟩,Z3619⟩,⟨⟨(R u79 Z749 79),(R Z5302 u107 107),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 Z1798 100),Z6623,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2977,Z7648,Z2977,Z2977⟩,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z760 15),(R (R Z5331 u38 38) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 Z1854 100),Z6669,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2986,Z7677,Z2986,Z2986⟩⟩,⟨⟨(R u100 Z183 100),Z4756,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1052,(R Z5600 u96 96),Z1052,Z1052⟩,⟨Z2327,Z6898,Z2327,Z2327⟩,(R Z3227 u94 94)⟩,⟨⟨Z366,(R (R Z4950 u76 76) u124 124),Z366,Z366⟩,⟨(R u82 Z1316 82),(R (R Z5840 u106 106) u107 107),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u49 Z2608 49),Z7128,(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3434⟩,⟨⟨Z618,(R (R Z5118 u38 38) u102 102),Z618,Z618⟩,⟨(R Z1496 u94 94),(R (R (R Z6358 u24 24) u88 88) u94 94),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2803 u102 102),(R (R Z7506 u24 24) u88 88),(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3880,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u82 Z907 82),(R (R (R Z5383 u38 38) u102 102) u106 106),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1977,Z6735,Z1977,Z1977⟩,⟨(R u127 Z3057 127),Z7756,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z227 65),Z4825,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1100 u24 24),(R (R (R Z5673 u38 38) u102 102) u106 106),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u112 Z2377 112),(R (R Z6958 u24 24) u88 88),(R u112 Z2377 112),(R u112 Z2377 112)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u1 Z415 1),(R Z4983 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1369,Z5990,Z1369,Z1369⟩,⟨(R Z2668 u36 36),Z7169,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3506⟩,⟨⟨Z676,(R (R Z5162 u38 38) u102 102),Z676,Z676⟩,⟨Z1514,(R (R Z6399 u24 24) u88 88),Z1514,Z1514⟩,⟨(R u127 Z2847 127),(R (R (R Z7524 u24 24) u88 88) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4368,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z951,(R (R (R Z5479 u38 38) u102 102) u124 124),Z951,Z951⟩,⟨Z2083,(R (R Z6796 u24 24) u88 88),Z2083,Z2083⟩,(R u127 Z3152 127)⟩,⟨⟨Z281,(R (R (R Z4874 u38 38) u102 102) u124 124),Z281,Z281⟩,⟨(R Z1179 u88 88),(R (R (R Z5724 u38 38) u96 96) u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u49 Z2518 49),Z7034,(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 (R u112 Z3298 112) 127)⟩,⟨⟨Z471,(R (R (R Z5024 u38 38) u76 76) u102 102),Z471,Z471⟩,⟨Z1400,Z6063,Z1400,Z1400⟩,⟨(R u49 Z2706 49),Z7356,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3543⟩,⟨⟨Z706,Z5207,Z706,Z706⟩,⟨Z1618,Z6482,Z1618,Z1618⟩,⟨(R Z2906 u104 104),(R (R (R Z7550 u24 24) u88 88) u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4620 u38 38) u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u82 Z998 82),(R Z5539 u96 96),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2145,Z6828,Z2145,Z2145⟩,Z3198⟩,⟨⟨(R u15 Z318 15),(R Z4923 u76 76),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1282 u81 81),(R (R (R Z5799 u38 38) u102 102) u106 106),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u49 Z2547 49),(R (R Z7089 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3359⟩,⟨⟨(R Z510 u106 106),(R (R Z5079 u38 38) u102 102),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1422,Z6158,Z1422,Z1422⟩,⟨(R Z2774 u38 38),Z7450,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3594⟩,⟨⟨(R u15 Z733 15),(R Z5267 u96 96),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R (R Z1734 u36 36) u38 38),Z6559,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2947 113),(R Z7605 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3861,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z766 15),(R Z5341 u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R u100 Z1867 100) u104 104),Z6698,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2991,(R (R Z7712 u94 94) u104 104),Z2991,Z2991⟩⟩,⟨⟨(R u1 Z195 1),Z4767,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1063,(R Z5607 u96 96),Z1063,Z1063⟩,⟨Z2339,Z6922,Z2339,Z2339⟩,(R u63 Z3233 63)⟩,⟨⟨(R Z378 u24 24),(R Z4954 u76 76),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u82 Z1323 82),(R (R Z5855 u107 107) u124 124),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u113 Z2623 113),Z7133,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3452⟩,⟨⟨(R u15 Z633 15),(R Z5131 u106 106),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1502,(R (R Z6367 u24 24) u88 88),Z1502,Z1502⟩,⟨(R u63 Z2808 63),(R (R Z7511 u24 24) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3885,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 (R Z913 u81 81) 82),(R (R Z5389 u38 38) u102 102),(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,⟨Z2016,Z6744,Z2016,Z2016⟩,⟨Z3086,Z7764,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z238 65),(R Z4838 u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1112,(R (R (R Z5678 u38 38) u102 102) u124 124),Z1112,Z1112⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6975 u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u65 Z437 65),(R (R Z4991 u76 76) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1382,Z6015,Z1382,Z1382⟩,⟨(R Z2673 u36 36),(R (R Z7308 u24 24) u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3517⟩,⟨⟨Z688,(R Z5175 u106 106),Z688,Z688⟩,⟨Z1518,Z6410,Z1518,Z1518⟩,⟨Z2855,(R (R Z7529 u24 24) u88 88),Z2855,Z2855⟩,Z3706⟩⟩,⟨⟨⟨Z88,(R (R (R Z4519 u38 38) u96 96) u102 102),Z88,Z88⟩,⟨(R Z964 u81 81),Z5509,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2107,(R (R Z6804 u24 24) u88 88),Z2107,Z2107⟩,(R u127 Z3163 127)⟩,⟨⟨Z290,(R Z4905 u76 76),Z290,Z290⟩,⟨Z1236,(R (R (R Z5736 u96 96) u106 106) u124 124),Z1236,Z1236⟩,⟨(R u113 Z2527 113),Z7072,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3320⟩,⟨⟨Z480,(R (R Z5030 u76 76) u107 107),Z480,Z480⟩,⟨Z1404,Z6095,Z1404,Z1404⟩,⟨(R u113 Z2731 113),(R (R (R Z7400 u24 24) u88 88) u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3559⟩,⟨⟨Z715,(R Z5224 u96 96),Z715,Z715⟩,⟨(R Z1630 u24 24),(R Z6494 u94 94),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R Z7555 u24 24) u88 88),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,Z3767⟩⟩,⟨⟨⟨Z141,(R Z4692 u107 107),Z141,Z141⟩,⟨Z1005,(R (R (R Z5553 u38 38) u102 102) u107 107),Z1005,Z1005⟩,⟨Z2155,Z6842,Z2155,Z2155⟩,Z3202⟩,⟨⟨(R u79 Z334 79),(R (R Z4930 u76 76) u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1287 u81 81),(R (R (R Z5804 u38 38) u102 102) u107 107),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R (R Z7094 u24 24) u88 88),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3380⟩,⟨⟨(R u15 Z519 15),Z5087,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R Z6238 u24 24) u88 88),(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩,⟨(R Z2778 u38 38),(R (R Z7491 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3604⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5283 u38 38) u102 102) u124 124),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1763 u102 102) u106 106),Z6579,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2956 113),(R Z7633 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3868,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5356 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1894 u38 38),(R (R Z6717 u24 24) u88 88),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z3013 u124 124),(R Z7734 u104 104),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4782 u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1072 u81 81),(R (R Z5636 u106 106) u124 124),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R Z2345 u111 111),(R (R (R Z6948 u24 24) u88 88) u94 94),(R Z2345 u111 111),(R Z2345 u111 111)⟩,(R u63 Z3238 63)⟩,⟨⟨(R Z401 u104 104),(R Z4966 u76 76),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1330,Z5958,Z1330,Z1330⟩,⟨(R u113 Z2634 113),Z7139,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3460⟩,⟨⟨(R u79 Z647 79),(R (R (R Z5139 u38 38) u96 96) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1506,(R (R Z6378 u24 24) u88 88),Z1506,Z1506⟩,⟨(R u63 Z2823 63),(R (R (R (R Z7515 u24 24) u88 88) u94 94) u104 104),(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4080 u76 76) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z922,(R Z5417 u124 124),Z922,Z922⟩,⟨(R (R Z2027 u104 104) u111 111),Z6767,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R Z3095 u44 44),Z7768,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z261,(R (R (R Z4850 u38 38) u96 96) u102 102),Z261,Z261⟩,⟨Z1141,(R Z5700 u124 124),Z1141,Z1141⟩,⟨(R u112 (R u108 Z2493 108) 112),(R Z6994 u104 104),(R u112 (R u108 Z2493 108) 112),(R u112 (R u108 Z2493 108) 112)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u65 Z447 65),(R (R Z5004 u76 76) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1392,Z6025,Z1392,Z1392⟩,⟨(R u100 Z2685 100),(R (R (R Z7313 u24 24) u88 88) u104 104),(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3527⟩,⟨⟨Z692,Z5195,Z692,Z692⟩,⟨Z1525,Z6438,Z1525,Z1525⟩,⟨Z2870,(R (R Z7537 u24 24) u88 88),Z2870,Z2870⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4592 u38 38) u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z969 u81 81),Z5520,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6812,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3177⟩,⟨⟨(R Z298 u102 102),(R Z4909 u76 76),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1262,(R (R Z5752 u96 96) u124 124),Z1262,Z1262⟩,⟨(R u113 Z2534 113),Z7079,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3325⟩,⟨⟨Z484,(R (R Z5042 u76 76) u107 107),Z484,Z484⟩,⟨Z1409,Z6118,Z1409,Z1409⟩,⟨(R u113 Z2739 113),(R (R Z7407 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3578⟩,⟨⟨(R Z722 u94 94),(R Z5236 u96 96),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6534,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2917 49),(R (R Z7564 u24 24) u88 88),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3774⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4737 u76 76),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1016,(R (R Z5558 u38 38) u102 102),Z1016,Z1016⟩,⟨(R Z2212 u44 44),Z6873,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3211⟩,⟨⟨(R u79 Z343 79),(R Z4937 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1292,(R (R (R Z5809 u38 38) u102 102) u124 124),Z1292,Z1292⟩,⟨(R u113 Z2575 113),(R Z7100 u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3397⟩,⟨⟨Z567,(R Z5104 u96 96),Z567,Z567⟩,⟨Z1453,(R Z6306 u94 94),Z1453,Z1453⟩,⟨Z2788,(R (R Z7498 u24 24) u88 88),Z2788,Z2788⟩,Z3616⟩,⟨⟨(R u79 Z745 79),(R (R Z5296 u106 106) u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1788 u36 36),Z6595,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2968,(R Z7640 u94 94),Z2968,Z2968⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3876,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u82 Z902 82),(R (R Z5366 u96 96) u106 106),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨(R Z1919 u102 102),Z6729,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z3018,Z7745,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4817 u38 38) u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1084,(R Z5660 u96 96),Z1084,Z1084⟩,⟨Z2355,(R (R Z6953 u24 24) u88 88),Z2355,Z2355⟩,(R u63 Z3247 63)⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z4977 u76 76) u124 124),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1343,(R (R Z5975 u24 24) u88 88),Z1343,Z1343⟩,⟨Z2647,(R Z7154 u104 104),Z2647,Z2647⟩,Z3467⟩,⟨⟨(R u79 Z658 79),(R Z5147 u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1510,(R (R Z6391 u24 24) u88 88),Z1510,Z1510⟩,⟨(R u127 Z2837 127),(R (R (R Z7520 u24 24) u88 88) u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3668⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z4156 u38 38) u102 102),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z943,(R Z5452 u124 124),Z943,Z943⟩,⟨(R (R (R Z2051 u36 36) u38 38) u48 48),Z6792,(R (R (R Z2051 u36 36) u38 38) u48 48),(R (R (R Z2051 u36 36) u38 38) u48 48)⟩,⟨(R u63 Z3127 63),Z7839,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z272 u38 38),(R (R (R Z4869 u38 38) u102 102) u106 106),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1167,(R (R (R (R Z5719 u38 38) u96 96) u102 102) u107 107),Z1167,Z1167⟩,⟨(R u49 Z2510 49),Z6999,(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u63 Z3271 63)⟩,⟨⟨Z455,(R (R Z5011 u76 76) u96 96),Z455,Z455⟩,⟨Z1396,(R (R Z6046 u24 24) u88 88),Z1396,Z1396⟩,⟨(R Z2695 u124 124),(R (R Z7319 u24 24) u88 88),(R Z2695 u124 124),(R Z2695 u124 124)⟩,Z3538⟩,⟨⟨Z696,(R Z5201 u106 106),Z696,Z696⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6458,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2883 u24 24),(R (R Z7545 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4604 u38 38) u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z980,Z5529,Z980,Z980⟩,⟨Z2141,Z6819,Z2141,Z2141⟩,Z3194⟩,⟨⟨(R u15 Z305 15),(R Z4918 u76 76),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1268,(R (R Z5793 u38 38) u102 102),Z1268,Z1268⟩,⟨(R u49 Z2542 49),(R (R Z7085 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3351⟩,⟨⟨(R Z506 u76 76),Z5061,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1413,Z6139,Z1413,Z1413⟩,⟨Z2750,Z7444,Z2750,Z2750⟩,Z3587⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5259 u38 38) u96 96) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6543 u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2932 49),(R Z7579 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3799⟩⟩,⟨⟨⟨(R Z167 u36 36),(R (R Z4744 u76 76) u106 106),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1026,(R (R Z5589 u38 38) u102 102),Z1026,Z1026⟩,⟨Z2302,Z6891,Z2302,Z2302⟩,Z3220⟩,⟨⟨Z353,(R (R Z4941 u76 76) u96 96),Z353,Z353⟩,⟨Z1300,(R (R Z5817 u106 106) u107 107),Z1300,Z1300⟩,⟨(R u49 Z2595 49),Z7112,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3417⟩,⟨⟨(R Z588 u44 44),Z5112,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1471,Z6346,Z1471,Z1471⟩,⟨Z2797,(R (R Z7502 u24 24) u88 88),Z2797,Z2797⟩,Z3620⟩,⟨⟨(R u79 Z751 79),(R Z5310 u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1817 u107 107),Z6626,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2978,Z7651,Z2978,Z2978⟩,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3858,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u15 Z761 15),(R Z5333 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z6670,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2987,Z7684,Z2987,Z2987⟩⟩,⟨⟨(R u100 Z186 100),(R Z4757 u96 96),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1053,(R (R Z5601 u96 96) u106 106),Z1053,Z1053⟩,⟨Z2330,Z6900,Z2330,Z2330⟩,(R Z3228 u94 94)⟩,⟨⟨Z371,(R Z4951 u76 76),Z371,Z371⟩,⟨Z1317,(R (R Z5850 u106 106) u124 124),Z1317,Z1317⟩,⟨(R u49 Z2610 49),Z7129,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3436⟩,⟨⟨(R u15 Z619 15),(R Z5125 u124 124),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1497 u94 94),(R (R Z6362 u24 24) u88 88),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2804 u102 102),(R (R Z7508 u24 24) u88 88),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u82 Z908 82),(R (R (R Z5384 u38 38) u102 102) u107 107),(R u82 Z908 82),(R u82 Z908 82)⟩,⟨Z1978,Z6736,Z1978,Z1978⟩,⟨(R u127 Z3062 127),Z7757,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4827 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1102 u18 18) u24 24),(R (R (R Z5674 u38 38) u102 102) u107 107),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R u112 Z2378 112),Z6962,(R u112 Z2378 112),(R u112 Z2378 112)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u1 Z423 1),(R Z4988 u76 76),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1370,Z5991,Z1370,Z1370⟩,⟨(R Z2670 u36 36),Z7171,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3508⟩,⟨⟨Z677,(R (R (R Z5163 u38 38) u102 102) u124 124),Z677,Z677⟩,⟨Z1515,Z6402,Z1515,Z1515⟩,⟨(R u127 Z2849 127),(R (R Z7525 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3697⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4419,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z952,(R (R Z5488 u106 106) u107 107),Z952,Z952⟩,⟨Z2084,(R (R (R Z6799 u24 24) u88 88) u104 104),Z2084,Z2084⟩,(R u127 Z3153 127)⟩,⟨⟨Z284,(R (R Z4875 u38 38) u102 102),Z284,Z284⟩,⟨(R Z1180 u88 88),(R (R Z5726 u96 96) u107 107),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u49 Z2524 49),(R (R Z7054 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3317⟩,⟨⟨Z472,(R (R (R Z5026 u38 38) u76 76) u102 102),Z472,Z472⟩,⟨Z1401,Z6067,Z1401,Z1401⟩,⟨(R u49 Z2707 49),Z7360,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3553⟩,⟨⟨Z708,(R Z5215 u106 106),Z708,Z708⟩,⟨(R Z1627 u24 24),Z6483,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2907 u88 88),(R (R (R Z7551 u24 24) u88 88) u104 104),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4648,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u82 Z999 82),(R (R Z5540 u96 96) u124 124),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2146,(R Z6829 u94 94),Z2146,Z2146⟩,Z3199⟩,⟨⟨(R u15 Z320 15),(R Z4924 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1283 u81 81),(R (R (R (R Z5800 u38 38) u102 102) u106 106) u124 124),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R u49 Z2549 49),(R (R Z7091 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3372⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z5081 u106 106),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R (R Z1441 u76 76) u96 96),Z6159,(R (R Z1441 u76 76) u96 96),(R (R Z1441 u76 76) u96 96)⟩,⟨Z2775,Z7451,Z2775,Z2775⟩,Z3595⟩,⟨⟨(R u15 Z734 15),(R (R (R Z5278 u38 38) u102 102) u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6561,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2952 113),(R Z7612 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3863,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z786 79),(R Z5350 u124 124),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1887,Z6702,Z1887,Z1887⟩,⟨Z2998,(R (R Z7717 u94 94) u104 104),Z2998,Z2998⟩⟩,⟨⟨(R u1 Z199 1),(R Z4773 u96 96),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1064,(R (R (R Z5618 u38 38) u102 102) u106 106),Z1064,Z1064⟩,⟨(R Z2342 u111 111),(R (R Z6932 u24 24) u88 88),(R Z2342 u111 111),(R Z2342 u111 111)⟩,(R u63 Z3234 63)⟩,⟨⟨Z380,(R (R Z4955 u76 76) u96 96),Z380,Z380⟩,⟨Z1324,(R Z5856 u107 107),Z1324,Z1324⟩,⟨(R u113 Z2624 113),Z7134,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3454⟩,⟨⟨(R u15 Z634 15),Z5135,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1503,(R (R Z6370 u24 24) u88 88),Z1503,Z1503⟩,⟨(R u63 Z2811 63),(R (R (R Z7512 u24 24) u88 88) u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3886,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u82 (R Z914 u81 81) 82),(R Z5400 u106 106),(R u82 (R Z914 u81 81) 82),(R u82 (R Z914 u81 81) 82)⟩,⟨Z2022,Z6746,Z2022,Z2022⟩,⟨(R Z3092 u44 44),Z7765,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4840 u38 38) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u82 Z1121 82),(R (R Z5679 u38 38) u102 102),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6979,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4993 u38 38) u76 76) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1388,Z6018,Z1388,Z1388⟩,⟨(R u100 Z2679 100),(R (R (R Z7309 u24 24) u88 88) u94 94),(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3521⟩,⟨⟨Z689,(R Z5177 u106 106),Z689,Z689⟩,⟨Z1519,Z6414,Z1519,Z1519⟩,⟨Z2859,(R (R Z7530 u24 24) u88 88),Z2859,Z2859⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4520 u38 38) u96 96) u102 102),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z965 u81 81),(R Z5510 u96 96),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2108,(R (R Z6805 u24 24) u88 88),Z2108,Z2108⟩,(R u127 Z3164 127)⟩,⟨⟨(R Z295 u102 102),(R Z4906 u76 76),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1256,(R (R Z5737 u96 96) u106 106),Z1256,Z1256⟩,⟨(R u113 Z2528 113),Z7074,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3321⟩,⟨⟨Z481,(R (R Z5034 u76 76) u124 124),Z481,Z481⟩,⟨Z1405,Z6110,Z1405,Z1405⟩,⟨(R u113 Z2732 113),(R (R Z7401 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3560⟩,⟨⟨(R Z718 u94 94),(R (R Z5226 u38 38) u102 102),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1631 u24 24),(R (R Z6507 u94 94) u104 104),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R Z7556 u24 24) u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,Z3769⟩⟩,⟨⟨⟨Z146,(R Z4733 u76 76),Z146,Z146⟩,⟨(R u82 Z1010 82),(R (R Z5554 u38 38) u102 102),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2156,Z6844,Z2156,Z2156⟩,Z3203⟩,⟨⟨(R u79 Z335 79),(R Z4934 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1288,(R (R (R (R Z5805 u38 38) u102 102) u107 107) u124 124),Z1288,Z1288⟩,⟨(R u113 Z2572 113),Z7097,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3392⟩,⟨⟨(R u15 Z531 15),Z5088,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R (R Z1446 u76 76) u96 96) u124 124),(R (R Z6294 u24 24) u88 88),(R (R (R Z1446 u76 76) u96 96) u124 124),(R (R (R Z1446 u76 76) u96 96) u124 124)⟩,⟨(R Z2779 u38 38),(R (R (R Z7494 u24 24) u88 88) u104 104),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3613⟩,⟨⟨(R u79 Z742 79),(R (R Z5284 u38 38) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1765,Z6587,Z1765,Z1765⟩,⟨(R u113 Z2958 113),(R Z7635 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3873,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5361 u124 124),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1896 u38 38),Z6718,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z3014 u106 106) u124 124),Z7735,(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4788 u96 96),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1074 u81 81),(R Z5650 u124 124),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R Z2347 u111 111),(R (R Z6949 u24 24) u88 88),(R Z2347 u111 111),(R Z2347 u111 111)⟩,(R u63 Z3239 63)⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4968 u76 76) u96 96),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u82 Z1334 82),Z5970,(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨(R u113 Z2635 113),Z7146,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3463⟩,⟨⟨(R u79 Z648 79),(R (R Z5141 u96 96) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1507,(R (R Z6386 u24 24) u88 88),Z1507,Z1507⟩,⟨(R u63 Z2826 63),(R (R (R Z7516 u24 24) u88 88) u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4088 u38 38) u76 76) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z935,Z5430,Z935,Z935⟩,⟨(R (R Z2028 u104 104) u111 111),(R (R Z6779 u24 24) u88 88),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R Z3096 u44 44),Z7786,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4856 u96 96),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1148,(R Z5707 u124 124),Z1148,Z1148⟩,⟨(R u112 (R u108 Z2499 108) 112),Z6995,(R u112 (R u108 Z2499 108) 112),(R u112 (R u108 Z2499 108) 112)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5005 u76 76) u96 96) u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1393,Z6026,Z1393,Z1393⟩,⟨Z2686,(R (R Z7314 u24 24) u88 88),Z2686,Z2686⟩,Z3528⟩,⟨⟨Z693,Z5196,Z693,Z693⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6446,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2871,(R (R Z7538 u24 24) u88 88),Z2871,Z2871⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z4596 u38 38) u102 102) u106 106),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z970,(R Z5521 u96 96),Z970,Z970⟩,⟨(R (R Z2133 u106 106) u107 107),Z6816,(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,Z3182⟩,⟨⟨(R Z299 u102 102),(R (R Z4910 u76 76) u96 96),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1264,(R (R (R Z5789 u38 38) u102 102) u106 106),Z1264,Z1264⟩,⟨(R u113 Z2537 113),(R (R Z7082 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3326⟩,⟨⟨Z485,(R (R Z5054 u76 76) u124 124),Z485,Z485⟩,⟨Z1410,Z6122,Z1410,Z1410⟩,⟨(R u113 Z2743 113),(R (R Z7408 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3579⟩,⟨⟨(R Z723 u94 94),(R Z5245 u124 124),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6535,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2920 49),(R (R Z7565 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3793⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4738 u76 76),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1021 u88 88),(R Z5569 u106 106),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R Z2214 u44 44),Z6883,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3214⟩,⟨⟨(R u79 Z344 79),(R Z4938 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1294,(R (R (R Z5814 u38 38) u102 102) u124 124),Z1294,Z1294⟩,⟨(R u113 (R u82 Z2576 82) 113),Z7104,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3412⟩,⟨⟨Z576,(R (R Z5106 u38 38) u102 102),Z576,Z576⟩,⟨Z1454,Z6310,Z1454,Z1454⟩,⟨Z2790,(R (R Z7499 u24 24) u88 88),Z2790,Z2790⟩,Z3617⟩,⟨⟨(R u79 Z747 79),(R Z5297 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1789 u36 36),Z6607,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2969,(R Z7645 u104 104),Z2969,Z2969⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3877,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z903 82),(R Z5370 u96 96),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R Z1920 u102 102),Z6730,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z3024 63),Z7746,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4819 u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1085,(R (R Z5661 u96 96) u124 124),Z1085,Z1085⟩,⟨Z2358,(R (R Z6955 u24 24) u88 88),Z2358,Z2358⟩,(R u127 Z3248 127)⟩,⟨⟨Z406,(R Z4979 u76 76),Z406,Z406⟩,⟨Z1355,Z5978,Z1355,Z1355⟩,⟨Z2652,Z7159,Z2652,Z2652⟩,Z3498⟩,⟨⟨(R u79 Z659 79),(R (R Z5157 u38 38) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1511,(R (R Z6393 u24 24) u88 88),Z1511,Z1511⟩,⟨(R u127 Z2840 127),(R (R (R Z7521 u24 24) u88 88) u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4212 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z948,(R (R (R Z5455 u38 38) u96 96) u102 102),Z948,Z948⟩,⟨(R (R (R Z2052 u36 36) u38 38) u48 48),(R (R Z6793 u24 24) u88 88),(R (R (R Z2052 u36 36) u38 38) u48 48),(R (R (R Z2052 u36 36) u38 38) u48 48)⟩,⟨(R u63 Z3128 63),Z7850,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z273 u38 38),(R (R (R Z4870 u38 38) u102 102) u107 107),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1168,(R (R (R Z5720 u38 38) u96 96) u102 102),Z1168,Z1168⟩,⟨(R u49 Z2511 49),Z7000,(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u63 Z3273 63)⟩,⟨⟨Z459,(R (R (R Z5021 u38 38) u76 76) u102 102),Z459,Z459⟩,⟨Z1397,(R (R Z6047 u24 24) u88 88),Z1397,Z1397⟩,⟨Z2700,(R Z7332 u94 94),Z2700,Z2700⟩,Z3539⟩,⟨⟨Z697,(R Z5202 u107 107),Z697,Z697⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6462,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2884 u24 24),(R (R (R Z7546 u24 24) u88 88) u104 104),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4612 u38 38) u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z990,Z5531,Z990,Z990⟩,⟨Z2142,(R Z6822 u104 104),Z2142,Z2142⟩,Z3195⟩,⟨⟨(R u15 Z308 15),(R (R Z4919 u76 76) u124 124),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1274,(R (R (R Z5794 u38 38) u102 102) u124 124),Z1274,Z1274⟩,⟨(R u49 Z2543 49),(R (R Z7086 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3352⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z5064 u38 38) u102 102),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1414,(R Z6143 u104 104),Z1414,Z1414⟩,⟨Z2753,Z7445,Z2753,Z2753⟩,Z3589⟩,⟨⟨(R u15 Z730 15),(R (R Z5261 u96 96) u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6547,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2940 113),Z7597,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4748 u76 76),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1027,(R Z5591 u106 106),Z1027,Z1027⟩,⟨Z2318,Z6893,Z2318,Z2318⟩,Z3224⟩,⟨⟨Z354,(R (R (R Z4943 u38 38) u76 76) u102 102),Z354,Z354⟩,⟨Z1301,(R Z5823 u107 107),Z1301,Z1301⟩,⟨(R u49 Z2596 49),Z7114,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3418⟩,⟨⟨(R Z589 u44 44),Z5114,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1473,(R (R Z6350 u24 24) u88 88),Z1473,Z1473⟩,⟨(R Z2800 u102 102),(R (R Z7503 u24 24) u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3632⟩,⟨⟨(R u79 Z754 79),(R Z5312 u124 124),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6659,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2979,(R Z7670 u104 104),Z2979,Z2979⟩,Z3845⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26079 ok26079)
