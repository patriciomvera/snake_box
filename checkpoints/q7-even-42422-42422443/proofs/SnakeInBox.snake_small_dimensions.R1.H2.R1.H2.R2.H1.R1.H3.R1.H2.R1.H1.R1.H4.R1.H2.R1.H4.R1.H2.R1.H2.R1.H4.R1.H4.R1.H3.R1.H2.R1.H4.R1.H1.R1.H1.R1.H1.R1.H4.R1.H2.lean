import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s14548 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 122607895248952) (lf 90117) (lf 90117)) (node (lf 1089973376486105234) (lf 108857557385286) (lf 1089973376486105234) (lf 1089973376486105234)) (lf 942183) (lf 3441023)) (node (node (lf 702640716170477700) (lf 7231790284410349322248) (lf 702640716170477700) (lf 702640716170477700)) (lf 9224227824150619963546) (lf 16175194319) (lf 1134992876326158364)) (node (node (lf 14429905047) (lf 666609716570521612) (lf 14429905047) (lf 14429905047)) (lf 5436383241) (lf 8389615731) (lf 9298077846437966217268)) (node (node (lf 1826959) (lf 7305793452179133595690) (lf 1826959) (lf 1826959)) (lf 16443400389) (lf 3490073) (lf 9298240000213807661152))) (node (node (node (lf 4630683653) (lf 1044957722250641476) (lf 4630683653) (lf 4630683653)) (lf 12685058197) (lf 7852564549) (lf 8264843990133075312664)) (node (node (lf 13892968591) (lf 7231925392399170682888) (lf 13892968591) (lf 13892968591)) (lf 103916399665309) (lf 16443662515) (lf 7896125283639350624284)) (node (node (lf 828750302635278484) (lf 8560172032700990390284) (lf 828750302635278484) (lf 828750302635278484)) (lf 8043708269824413548682) (lf 68727329366077) (lf 918836583665762362)) (node (node (lf 15100813457) (lf 7305793459875714990136) (lf 15100813457) (lf 15100813457)) (lf 1108007568553951382) (lf 3440955) (lf 1004413776973873164))) (node (node (node (lf 7305658333200028598407) (lf 14966030416) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 66524279136309) (lf 62129454243881) (lf 8264952076524132401176)) (node (node (lf 14161207443) (lf 846751503984590856) (lf 14161207443) (lf 14161207443)) (lf 96718788228421268288241696) (lf 16712114405) (lf 100059853537320)) (node (node (lf 15944730714125) (lf 8560054943508725055508) (lf 15944730714125) (lf 15944730714125)) (lf 51132458639373) (lf 2105567) (lf 9298086866831360507980)) (node (node (lf 31338833174537) (lf 8560172059089269456956) (lf 31338833174537) (lf 31338833174537)) (lf 138003407855819) (lf 3162443) (lf 1044957719029415956))) (node (node (node (lf 11476770955) (lf 1099005867393450088) (lf 11476770955) (lf 11476770955)) (lf 66524279021593) (lf 16040943787) (lf 8043699234030272217112)) (node (node (lf 12147957909) (lf 1044909887320621064) (lf 12147957909) (lf 12147957909)) (lf 963883583311200390) (lf 66528306077753) (lf 1135026961187029032)) (node (node (lf 270359) (lf 81371108933652) (lf 270359) (lf 270359)) (lf 53331750412365) (lf 8657969249) (lf 8855401038958056620110)) (node (node (lf 11745452199) (lf 8560181070686570725444) (lf 11745452199) (lf 11745452199)) (lf 778327) (lf 3178869) (lf 1044957720505810986)))) (node (node (node (node (lf 1106053) (lf 1099000916973879352) (lf 1106053) (lf 1106053)) (node (lf 64325524332597) (lf 1044943972449714246) (lf 64325524332597) (lf 64325524332597)) (lf 1925349) (lf 1117012567442522202)) (node (node (lf 918820095555379332) (lf 666607518889443336) (lf 918820095555379332) (lf 918820095555379332)) (lf 35738222026781) (lf 62129722695761) (lf 7527082315773431414812)) (node (node (lf 48932092846101) (lf 765688908372852748) (lf 48932092846101) (lf 48932092846101)) (lf 7047159889) (lf 8255135803) (lf 9150566944242804670516)) (node (node (lf 4362346525) (lf 1044928579018293290) (lf 4362346525) (lf 4362346525)) (lf 14094467220) (lf 3490077) (lf 846751500964691976))) (node (node (node (lf 1155205) (lf 122608834773062) (lf 1155205) (lf 1155205)) (lf 1499191) (lf 16443547845) (lf 819738698689347608)) (node (node (lf 9731956877) (lf 801715507710803976) (lf 9731956877) (lf 9731956877)) (lf 103916332548252) (lf 2007157) (lf 9150503880653881835548)) (node (node (lf 3959660571) (lf 909804096717406220) (lf 3959660571) (lf 3959660571)) (lf 44535388921925) (lf 114852675792886373586534460) (lf 9298077849736501100602)) (node (node (lf 417827) (lf 882806689282687032) (lf 417827) (lf 417827)) (lf 8120901719) (lf 3375425) (lf 1044957718492545036))) (node (node (node (lf 2751602697) (lf 122609640079442) (lf 2751602697) (lf 2751602697)) (lf 31339772715033) (lf 8121032745) (lf 8043600154838469885976)) (node (node (lf 1220629) (lf 882780299661443080) (lf 1220629) (lf 1220629)) (lf 614467) (lf 16980549813) (lf 1135007169977434152)) (node (node (lf 51131384569877) (lf 7231970434992514236436) (lf 51131384569877) (lf 51131384569877)) (lf 13758972100) (lf 2056415) (lf 9298122895628379537484)) (node (node (lf 102266259726474) (lf 8560181066288524214332) (lf 102266259726474) (lf 102266259726474)) (lf 53332555817037) (lf 3318163) (lf 1004410480183771174))) (node (node (node (lf 13624369291) (lf 6789032397843495747592) (lf 13624369291) (lf 13624369291)) (lf 101717040857240) (lf 8389501035) (lf 8265069170114444247064)) (node (node (lf 1237015) (lf 74774039166984) (lf 1237015) (lf 1237015)) (lf 5436399685) (lf 113643749955258445145505848) (lf 8265060175009817395246)) (node (node (lf 86441664369572614215221262) (lf 801731999043043366) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 53331750412305) (lf 17249050865) (lf 9150593980134220103758)) (node (node (lf 1425552) (lf 107758045757508) (lf 1425552) (lf 1425552)) (lf 1827031) (lf 3252619) (lf 122607492595762)))) (node (node (node (node (lf 1138823) (lf 122608163717180) (lf 1138823) (lf 1138823)) (node (lf 134702859460787) (lf 134148203937872) (lf 134702859460787) (lf 134702859460787)) (lf 1990887) (lf 927820693310341136)) (node (node (lf 3154255887) (lf 7231889363602151653384) (lf 3154255887) (lf 3154255887)) (lf 68723570860061) (lf 17248952553) (lf 7527109337371195686940)) (node (node (lf 84628054252200188107210760) (lf 828739303156154380) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1663051) (lf 16980598971) (lf 9298276004821570879540)) (node (node (lf 4362346513) (lf 882803388868755506) (lf 4362346513) (lf 4362346513)) (lf 16376168596) (lf 3457325) (lf 122604673957896))) (node (node (node (lf 2617319431) (lf 1099000917913403462) (lf 2617319431) (lf 2617319431)) (lf 7010591510958326464662) (lf 7047274535) (lf 1008889885857480728)) (node (node (lf 10805715081) (lf 8560117987306438590472) (lf 10805715081) (lf 10805715081)) (lf 532543) (lf 13724918087124272316468) (lf 8265105201110486532124)) (node (node (lf 10537361547) (lf 1044912086343942156) (lf 10537361547) (lf 10537361547)) (lf 42336231399437) (lf 140754468946108) (lf 1135019264605519936)) (node (node (lf 15302295684) (lf 1044936275599687736) (lf 15302295684) (lf 15302295684)) (lf 6510288921) (lf 3506497) (lf 1004406080929234964))) (node (node (node (lf 684626317392527492) (lf 14966030424) (lf 684626317392527492) (lf 684626317392527492)) (lf 35737953542169) (lf 136355080093924) (lf 9150422813661565763608)) (node (node (lf 99516071190675) (lf 9002893888271801679880) (lf 99516071190675) (lf 99516071190675)) (lf 1728707) (lf 16712130803) (lf 138546787123240)) (node (node (lf 103914386137229) (lf 846758101054357524) (lf 103914386137229) (lf 103914386137229)) (lf 112713499443340) (lf 1958079) (lf 9298140910026889052236)) (node (node (lf 4093992973) (lf 1098981670956695612) (lf 4093992973) (lf 4093992973)) (lf 68725718605853) (lf 3539297) (lf 122606687322150))) (node (node (node (lf 1946296333) (lf 630578719991365640) (lf 1946296333) (lf 1946296333)) (lf 1531963) (lf 7584194637) (lf 9150548914451132366872)) (node (node (lf 10268893331) (lf 9003056017858387312648) (lf 10268893331) (lf 10268893331)) (lf 5973352519) (lf 136905641238713) (lf 9150422829054728552500)) (node (node (lf 1564833) (lf 91266713583654) (lf 1564833) (lf 1564833)) (lf 53331750395921) (lf 1157563659344281824) (lf 9150566962934502342742)) (node (node (lf 1466419) (lf 1098986069003206724) (lf 1466419) (lf 1466419)) (lf 106390194929471084095537184) (lf 3506553) (lf 1099000916571226162)))) (node (node (node (node (lf 1409359877) (lf 1004411581708681284) (lf 1409359877) (lf 1409359877)) (node (lf 134702859493557) (lf 127550597431384) (lf 134702859493557) (lf 134702859493557)) (lf 7852597349) (lf 702645107438092312)) (node (node (lf 9731956871) (lf 8560054936911655288840) (lf 9731956871) (lf 9731956871)) (lf 68723839311901) (lf 7852679219) (lf 1008892084880932892)) (node (node (lf 101715094446217) (lf 7305793435686459179020) (lf 101715094446217) (lf 101715094446217)) (lf 99740291233316286277107722) (lf 9298289549712696230074) (lf 8265060179407863906358)) (node (node (lf 10805813393) (lf 1044932977064804402) (lf 10805813393) (lf 10805813393)) (lf 103367511432038939215151126) (lf 3309875) (lf 1044957718224109576))) (node (node (node (lf 13355786375) (lf 122609103372362) (lf 13355786375) (lf 13355786375)) (lf 9076653868811560468630) (lf 16040911047) (lf 6715425574329711493144)) (node (node (lf 10134659219) (lf 7453331357280361742344) (lf 10134659219) (lf 10134659219)) (lf 1564859) (lf 136905641320629) (lf 918829986595848232)) (node (node (lf 14698111123) (lf 7231871355800711905300) (lf 14698111123) (lf 14698111123)) (lf 59928820162629) (lf 115457138689183988937637950) (lf 1135039055815114816)) (node (node (lf 88859811084653856798556166) (lf 1098979471933669432) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 67626206978131) (lf 3227973) (lf 122605479264276))) (node (node (node (lf 2885787659) (lf 127558314950748) (lf 2885787659) (lf 2885787659)) (lf 66524279119897) (lf 7449976939) (lf 1116976278525181976)) (node (node (lf 99516339658901) (lf 891787500258377736) (lf 99516339658901) (lf 99516339658901)) (lf 1026932878448541828) (lf 16577781943) (lf 1008918473160097832)) (node (node (lf 846764701413228684) (lf 891794097328144404) (lf 846764701413228684) (lf 846764701413228684)) (lf 43435743043599) (lf 8658067553) (lf 9298239989218691383372)) (node (node (lf 1351139265865924620) (lf 1044938474891575356) (lf 1351139265865924620) (lf 1351139265865924620)) (lf 68725718491165) (lf 3285391) (lf 1004410480452206634))) (node (node (node (lf 112709673787531) (lf 9002641686692668473352) (lf 112709673787531) (lf 112709673787531)) (lf 94905178124558541550600218) (lf 7584210991) (lf 9150593950447406153752)) (node (node (lf 12282159251) (lf 6567707499954620760076) (lf 12282159251) (lf 12282159251)) (lf 5973270537) (lf 1121531563521933496) (lf 1135006070465888308)) (node (node (lf 1826971) (lf 828755795293700138) (lf 1826971) (lf 1826971)) (lf 62128917192721) (lf 3490065) (lf 9150593986731289870426)) (node (node (lf 100617462112403) (lf 107759388033092) (lf 100617462112403) (lf 100617462112403)) (lf 15101313184) (lf 3416479) (lf 1004413779926663224))))) (node (node (node (node (node (lf 155653) (lf 122607895281720) (lf 155653) (lf 155653)) (node (lf 1482805) (lf 1044943972181082182) (lf 1482805) (lf 1482805)) (lf 942187) (lf 1116991671687872547)) (node (node (lf 918813498284261508) (lf 666607517010395144) (lf 918813498284261508) (lf 918813498284261508)) (lf 9224227823600260169882) (lf 16175194287) (lf 7527055294175667142684)) (node (node (lf 1253401) (lf 8559955859918876213260) (lf 1253401) (lf 1253401)) (lf 7047159877) (lf 8389615723) (lf 9150512901047276126260)) (node (node (lf 8191210140627507527822) (lf 882798990822244394) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 14161584277) (lf 3375389) (lf 9298276029010826690656))) (node (node (node (lf 10000343173) (lf 1099000917779185732) (lf 10000343173) (lf 10000343173)) (lf 16443220149) (lf 16443580645) (lf 9150287705672744402968)) (node (node (lf 10035389081661512728588) (lf 801715505831755784) (lf 10035389081661512728588) (lf 10035389081661512728588)) (lf 139100906021045) (lf 16577880275) (lf 8043699236229295472668)) (node (node (lf 828746454143238280) (lf 882782500026875916) (lf 828746454143238280) (lf 828746454143238280)) (lf 8634058123378647646346) (lf 68727329235005) (lf 1116994970222854202)) (node (node (lf 1008894837687255184) (lf 882806687403638840) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 6510288983) (lf 3473723) (lf 122604942393356))) (node (node (node (lf 1122313) (lf 127558314950736) (lf 1122313) (lf 1122313)) (lf 35737953558569) (lf 66527500738601) (lf 9150395792063801491480)) (node (node (lf 12013756563) (lf 9002857859474782650376) (lf 12013756563) (lf 12013756563)) (lf 11806492703664705601568) (lf 136905641205941) (lf 918834384642424872)) (node (node (lf 51129237069845) (lf 6936777493816350752788) (lf 51129237069845) (lf 51129237069845)) (lf 59928551661581) (lf 2105535) (lf 8043744298613848326220)) (node (node (lf 57727112241161) (lf 882808888305942588) (lf 57727112241161) (lf 57727112241161)) (lf 1126021967331868874) (lf 3424599) (lf 122605479493652))) (node (node (node (lf 13624254603) (lf 134155384815724) (lf 13624254603) (lf 13624254603)) (lf 101717107974297) (lf 16846250187) (lf 8265060162915189489688)) (node (node (lf 12147990677) (lf 74774039101448) (lf 12147990677) (lf 12147990677)) (lf 1035941177349128326) (lf 66528305946681) (lf 1117015860944044072)) (node (node (lf 270351) (lf 1098959680724205588) (lf 270351) (lf 270351)) (lf 6510223439) (lf 8657969217) (lf 9150548944137946316878)) (node (node (lf 11745452175) (lf 891820485607211076) (lf 11745452175) (lf 11745452175)) (lf 778319) (lf 3228021) (lf 1099000916034355242)))) (node (node (node (node (lf 1138821) (lf 1004413780195098684) (lf 1138821) (lf 1138821)) (node (lf 64325255864341) (lf 111057922916426) (lf 64325255864341) (lf 64325255864341)) (lf 1990885) (lf 9297843639466133225488)) (node (node (lf 1171471) (lf 9002677715489687502856) (lf 1171471) (lf 1171471)) (lf 4094124085) (lf 13577380161132323242088) (lf 9150395794262824747036)) (node (node (lf 48932092846089) (lf 6936804511016068513804) (lf 48932092846089) (lf 48932092846089)) (lf 5973352457) (lf 16980599027) (lf 9298140896832749518900)) (node (node (lf 6509830173) (lf 93465736839210) (lf 6509830173) (lf 6509830173)) (lf 16376283284) (lf 3490079) (lf 846751503112175624))) (node (node (node (lf 13221601413) (lf 122608834805830) (lf 13221601413) (lf 13221601413)) (lf 31339772796967) (lf 2007269) (lf 83567179005976)) (node (node (lf 9731956873) (lf 7231952413996934955016) (lf 9731956873) (lf 9731956873)) (lf 138551150198964) (lf 68727597867061) (lf 9298077833243826683932)) (node (node (lf 6107144219) (lf 909804097791148044) (lf 6107144219) (lf 6107144219)) (lf 51132727140427) (lf 140754468946164) (lf 981896874993221696)) (node (node (lf 1474692) (lf 891813886658396216) (lf 1474692) (lf 1474692)) (lf 5973401625) (lf 3408193) (lf 122604942622732))) (node (node (node (lf 2751668233) (lf 1044957723190165586) (lf 2751668233) (lf 2751668233)) (lf 66524279136297) (lf 136905372803303) (lf 8264961083723387158552)) (node (node (lf 15944596496403) (lf 882780299929878536) (lf 15944596496403) (lf 15944596496403)) (lf 1614019) (lf 8121147479) (lf 112155286831144)) (node (node (lf 85835946946058649289785356) (lf 846758099175309332) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 112713499443340) (lf 2023663) (lf 8265123241897275113548)) (node (node (lf 128655344124075) (lf 103360267681852) (lf 128655344124075) (lf 128655344124075)) (lf 68725987057755) (lf 3440993) (lf 1004411579695415334))) (node (node (node (lf 13624500363) (lf 6936606350433440595976) (lf 13624500363) (lf 13624500363)) (lf 136351858475188) (lf 7315742797) (lf 9150512885654113337368)) (node (node (lf 3691192343) (lf 1098953083654438920) (lf 3691192343) (lf 3691192343)) (lf 5973270597) (lf 136905775554793) (lf 819754092523339828)) (node (node (lf 1319067) (lf 828753596270444582) (lf 1319067) (lf 1319067)) (lf 6510223437) (lf 17249050849) (lf 9298276019115222040654)) (node (node (lf 1966254) (lf 107758314192964) (lf 1966254) (lf 1966254)) (lf 1827023) (lf 3375481) (lf 122607492628530)))) (node (node (node (node (lf 1204363) (lf 1044957721713770556) (lf 1204363) (lf 1204363)) (node (lf 12148170901) (lf 127550597431376) (lf 12148170901) (lf 12148170901)) (lf 1990891) (lf 9150395787665754980368)) (node (node (lf 5301739535) (lf 7305676339897124077576) (lf 5301739535) (lf 5301739535)) (lf 4362575925) (lf 140753663541480) (lf 9150422815860589019164)) (node (node (lf 84628054252200188107194376) (lf 846753701128798220) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 50033081294923) (lf 16846315707) (lf 918834384642506806)) (node (node (lf 6509830161) (lf 882803389405626418) (lf 6509830161) (lf 6509830161)) (lf 1761367) (lf 3359023) (lf 1004418174752014344))) (node (node (node (lf 9597689991) (lf 122609103142986) (lf 9597689991) (lf 9597689991)) (lf 9076653869361651925158) (lf 7449927719) (lf 1080947480969150488)) (node (node (lf 720655664502898824) (lf 828737105475076104) (lf 720655664502898824) (lf 720655664502898824)) (lf 516155) (lf 13724936101522781798452) (lf 9298140883638609985564)) (node (node (lf 12550643867) (lf 76973062422540) (lf 12550643867) (lf 12550643867)) (lf 59929625469003) (lf 139105000128700) (lf 1135026961187029056)) (node (node (lf 15302295684) (lf 101162318168120) (lf 15302295684) (lf 15302295684)) (lf 66526963769369) (lf 3522881) (lf 1004410478975811604))) (node (node (node (lf 79174032212100) (lf 127558314950744) (lf 79174032212100) (lf 79174032212100)) (lf 66524816023605) (lf 136355549880550) (lf 918817891968090136)) (node (node (lf 10268876947) (lf 891787498379329544) (lf 10268876947) (lf 10268876947)) (lf 1613893) (lf 16712130791) (lf 927853678659469352)) (node (node (lf 6936696433977169445004) (lf 8560172037099036901396) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 13758922892) (lf 9445859000902036996286) (lf 8855446073854818779212)) (node (node (lf 7315365931) (lf 103361341489212) (lf 7315365931) (lf 7315365931)) (lf 68725987057741) (lf 3162467) (lf 122606687453222))) (node (node (node (lf 5167521805) (lf 630578720528236552) (lf 5167521805) (lf 5167521805)) (lf 33539064487979) (lf 8389501005) (lf 8265123213309972791320)) (node (node (lf 10268893319) (lf 1098953083654602760) (lf 10268893319) (lf 10268893319)) (lf 7047094343) (lf 1153058410315284712) (lf 9297996781644673400884)) (node (node (lf 1826977) (lf 1098969576328855590) (lf 1826977) (lf 1826977)) (lf 7584096337) (lf 3162371) (lf 8855446079352376918102)) (node (node (lf 92487031301390908245950482) (lf 1044942872669519940) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 106390194929471084095471648) (lf 3539321) (lf 1004406083345154104)))) (node (node (node (node (lf 4630585349) (lf 1004413780731969604) (lf 4630585349) (lf 4630585349)) (node (lf 12416622741) (lf 134148204101720) (lf 12416622741) (lf 12416622741)) (lf 7047258181) (lf 702645109048705048)) (node (node (lf 11745239183) (lf 765686710691774472) (lf 11745239183) (lf 11745239183)) (lf 4094074909) (lf 16577896691) (lf 1116978477548437532)) (node (node (lf 101715631349897) (lf 7453367388276404027404) (lf 101715631349897) (lf 101715631349897)) (lf 120410416455883) (lf 68727732084845) (lf 9150503894947532996662)) (node (node (lf 15100813469) (lf 1044932977064869938) (lf 15100813469) (lf 15100813469)) (lf 103367511432038389123694614) (lf 3424567) (lf 1004393985764278284))) (node (node (node (lf 13355835527) (lf 1099000918181838922) (lf 13355835527) (lf 13355835527)) (lf 1515577) (lf 16577781959) (lf 810731500105793560)) (node (node (lf 10403094675) (lf 846751502105542664) (lf 10403094675) (lf 10403094675)) (lf 1564855) (lf 16980549875) (lf 98960341893160)) (node (node (lf 14698111115) (lf 747678907909849108) (lf 14698111115) (lf 14698111115)) (lf 59929625501773) (lf 2105595) (lf 8043708269816829296716)) (node (node (lf 100617059360903) (lf 7305793462074738245692) (lf 100617059360903) (lf 100617059360903)) (lf 67626072694811) (lf 3260741) (lf 1004418175557320724))) (node (node (node (lf 5033271307) (lf 14966161500) (lf 5033271307) (lf 5033271307)) (lf 35737953443865) (lf 7315742795) (lf 1134990677303099416)) (node (node (lf 10537345173) (lf 909801896888844296) (lf 10537345173) (lf 10537345173)) (lf 56630687948871) (lf 16577650871) (lf 1117004865827602472)) (node (node (lf 846763051944411276) (lf 9002902902068126203924) (lf 846763051944411276) (lf 846763051944411276)) (lf 1071978770998050958) (lf 8658067521) (lf 9298276018015710412876)) (node (node (lf 164933992415244) (lf 1098981670956924988) (lf 164933992415244) (lf 164933992415244)) (lf 1826911) (lf 3457393) (lf 122606955659306))) (node (node (node (lf 86321394720901) (lf 6272559592575707807752) (lf 86321394720901) (lf 86321394720901)) (lf 7010609527555859234970) (lf 7449731119) (lf 9298167903037351002136)) (node (node (lf 14429642899) (lf 6789068428839538032652) (lf 14429642899) (lf 14429642899)) (lf 7047012361) (lf 1153058410315186360) (lf 8043699249423435006004)) (node (node (lf 1237135) (lf 828755797172748330) (lf 1237135) (lf 1237135)) (lf 1728595) (lf 3293461) (lf 9298167939321234718810)) (node (node (lf 102816485367955) (lf 1044942872938086468) (lf 102816485367955) (lf 102816485367955)) (lf 140752589668512) (lf 3359103) (lf 122607895183416))))) (node (node (node (node (node (lf 548869) (lf 1044957721445335096) (lf 548869) (lf 548869)) (node (lf 31339638579221) (lf 1044943972181147718) (lf 31339638579221) (lf 31339638579221)) (lf 106994141370981130044981282) (lf 1116991671687995444)) (node (node (lf 918820095555379338) (lf 666607517547266056) (lf 918820095555379338) (lf 918820095555379338)) (lf 1548349) (lf 16040714415) (lf 6862999529118679597084)) (node (node (lf 31337759285257) (lf 747674509863337996) (lf 31337759285257) (lf 31337759285257)) (lf 5973254153) (lf 8389615707) (lf 9150548929844295155764)) (node (node (lf 2214830105) (lf 8560172049193664806954) (lf 2214830105) (lf 2214830105)) (lf 16443285653) (lf 3391773) (lf 1004384089891045384))) (node (node (node (lf 1122437) (lf 122608834707526) (lf 1122437) (lf 1122437)) (lf 16443154581) (lf 15638241477) (lf 9297861658262689251352)) (node (node (lf 10035389081661512728584) (lf 801715506368626696) (lf 10035389081661512728584) (lf 10035389081661512728584)) (lf 139100906021021) (lf 16846315731) (lf 8265060165114212745244)) (node (node (lf 828750302635262088) (lf 9002893890470824935436) (lf 828750302635262088) (lf 828750302635262088)) (lf 8634058124478159274122) (lf 68726792364093) (lf 1135009369000771642)) (node (node (lf 319523) (lf 882806687940509752) (lf 319523) (lf 319523)) (lf 66526963769431) (lf 3506491) (lf 1004418175020449804))) (node (node (node (lf 1677795335) (lf 14966161488) (lf 1677795335) (lf 1677795335)) (lf 35737953558553) (lf 8121098345) (lf 9297969744653746339864)) (node (node (lf 14161240211) (lf 7305793433487435923464) (lf 14161240211) (lf 14161240211)) (lf 11806492703664705568800) (lf 16712114357) (lf 1080963973643681832)) (node (node (lf 33537050976269) (lf 7231925398996240449556) (lf 33537050976269) (lf 33537050976269)) (lf 59929625468941) (lf 2056439) (lf 8265105227498765598796)) (node (node (lf 1400875) (lf 9002893916859104002108) (lf 1400875) (lf 1400875)) (lf 1126021967331868826) (lf 3490135) (lf 1004400584578973734))) (node (node (node (lf 11476787339) (lf 5460866824533992112136) (lf 11476787339) (lf 11476787339)) (lf 136901614297241) (lf 16846250155) (lf 9150503878454858579992)) (node (node (lf 12147925125) (lf 1098953083654373384) (lf 12147925125) (lf 12147925125)) (lf 1035945575395639430) (lf 66527500640313) (lf 9150395804158429397038)) (node (node (lf 516129) (lf 1044916484390486036) (lf 516129) (lf 516129)) (lf 7583965263) (lf 8657838145) (lf 9150566958536455831630)) (node (node (lf 8781505959233624260750) (lf 909834883042984004) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1843423) (lf 3277173) (lf 1004410480989077554)))) (node (node (node (node (lf 1204357) (lf 122608163618876) (lf 1204357) (lf 1204357)) (node (lf 12416622771) (lf 127550328864848) (lf 12416622771) (lf 12416622771)) (lf 1876163) (lf 7526974222785304559632)) (node (node (lf 1140973579) (lf 6789167505832317108232) (lf 1140973579) (lf 1140973579)) (lf 4094124061) (lf 13577380161132323209296) (lf 9297969746852769595420)) (node (node (lf 84626873552489231146975240) (lf 7231952416195958210572) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 7047094281) (lf 16980599019) (lf 9150593965840568942644)) (node (node (lf 4362346521) (lf 846774592386596914) (lf 4362346521) (lf 4362346521)) (lf 134154513055892) (lf 3260711) (lf 1004410478170505224))) (node (node (node (lf 1220741) (lf 1044957722384859206) (lf 1220741) (lf 1220741)) (lf 93696104730989123407757334) (lf 1876165) (lf 918817891967893528)) (node (node (lf 9731940489) (lf 828737103596027912) (lf 9731940489) (lf 9731940489)) (lf 138551150198940) (lf 13724936103172250681444) (lf 9150512887853136592924)) (node (node (lf 6107389979) (lf 1044912086343876620) (lf 6107389979) (lf 6107389979)) (lf 51132458688581) (lf 1153060609606975676) (lf 1008918473160097856)) (node (node (lf 1867956) (lf 891813887195267128) (lf 1867956) (lf 1867956)) (lf 66526426882073) (lf 3440961) (lf 1099000914021089292))) (node (node (node (lf 84122371432583) (lf 122609640243282) (lf 84122371432583) (lf 84122371432583)) (lf 66524279136281) (lf 136905372803301) (lf 9150404799263056248856)) (node (node (lf 10182836929063844724740) (lf 8560172030501967134728) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 1630403) (lf 8121147447) (lf 131948912050216)) (node (node (lf 85837127663781805736280076) (lf 846758099712180244) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 112713499443340) (lf 2023647) (lf 8855419052257054507084)) (node (node (lf 128654538793098) (lf 1044938474622943292) (lf 128654538793098) (lf 128654538793098)) (lf 53332555816989) (lf 3490145) (lf 1004418176765280294))) (node (node (node (lf 7453250302387237781643) (lf 7231754255613330292744) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 136351858475160) (lf 68727060930637) (lf 9298086838244058185752)) (node (node (lf 5838675991) (lf 74774039199752) (lf 5838675991) (lf 5838675991)) (lf 7047012421) (lf 136905775456441) (lf 9150404814656219037748)) (node (node (lf 1319063) (lf 846767995316830246) (lf 1319063) (lf 1319063)) (lf 7583965261) (lf 17249018097) (lf 8265123247394833252438)) (node (node (lf 16107552912) (lf 1044942872669454404) (lf 16107552912) (lf 16107552912)) (lf 1843297) (lf 3424633) (lf 1044957721042681906)))) (node (node (node (node (lf 873778601320824964) (lf 122608163848252) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 16443154611) (lf 1099005860212703312) (lf 16443154611) (lf 16443154611)) (lf 1089999768121016514) (lf 8043699229632225706000)) (node (node (lf 5301985295) (lf 765686708812726280) (lf 5301985295) (lf 5301985295)) (lf 4362575901) (lf 1990771) (lf 9297996768450533867548)) (node (node (lf 101715094462613) (lf 846753701665669132) (lf 101715094462613) (lf 101715094462613)) (lf 58829979639883) (lf 16846250171) (lf 1116992771199598646)) (node (node (lf 6510092321) (lf 8560172053591711318066) (lf 6510092321) (lf 6510092321)) (lf 48934106587207) (lf 3408175) (lf 122604674023432))) (node (node (node (lf 10134560903) (lf 122609103208522) (lf 10134560903) (lf 10134560903)) (lf 9076653869361651925142) (lf 15638257863) (lf 1116976278524985368)) (node (node (lf 3422724115) (lf 7231970428395444469768) (lf 3422724115) (lf 3422724115)) (lf 516151) (lf 13724936103172250566708) (lf 9150593952646429409308)) (node (node (lf 14698127515) (lf 76973062455308) (lf 14698127515) (lf 14698127515)) (lf 51132458688525) (lf 140754468896956) (lf 1117015860944044096)) (node (node (lf 1368103) (lf 1044936275599753272) (lf 1368103) (lf 1368103)) (lf 8120901657) (lf 3547567) (lf 1004411578487455764))) (node (node (node (lf 83572078723204) (lf 14966161496) (lf 83572078723204) (lf 83572078723204)) (lf 31339638497305) (lf 136355549880548) (lf 981868287690801176)) (node (node (lf 99516339626131) (lf 891787498916200456) (lf 99516339626131) (lf 99516339626131)) (lf 11953940561512599404548) (lf 16712130775) (lf 963882476215304232)) (node (node (lf 720662262378037388) (lf 882786898073387028) (lf 720662262378037388) (lf 720662262378037388)) (lf 44535523139655) (lf 2105473) (lf 9150593979034708475980)) (node (node (lf 7315218445) (lf 1098981670956761148) (lf 7315218445) (lf 7315218445)) (lf 53332555702301) (lf 3260771) (lf 1099000915765919782))) (node (node (node (lf 5167620109) (lf 8559919828922833928200) (lf 5167620109) (lf 5167620109)) (lf 32439015923739) (lf 110016824881924623630630988) (lf 9150566928849641881624)) (node (node (lf 12282175639) (lf 6124985642184786214924) (lf 12282175639) (lf 12282175639)) (lf 5436399625) (lf 9445854497302812360888) (lf 918833285130879028)) (node (node (lf 1269911) (lf 6936804527508742930474) (lf 1269911) (lf 1269911)) (lf 6510223377) (lf 3285391) (lf 9150593984532266614870)) (node (node (lf 92487031319405306755432466) (lf 107759388000324) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 106390194929471083827036192) (lf 3187075) (lf 1004410481391730744)))) (node (node (node (node (lf 1409392645) (lf 1004418178778546244) (lf 1409392645) (lf 1409392645)) (node (lf 16443187381) (lf 1099005860212736104) (lf 16443187381) (lf 16443187381)) (lf 7852630117) (lf 7526974227183351070744)) (node (node (lf 13892722831) (lf 9002776794681489833992) (lf 13892722831) (lf 13892722831)) (lf 8389107765) (lf 16846332147) (lf 1134992876326354972)) (node (node (lf 6789122479188201341064) (lf 882782498684698636) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 113813212455051) (lf 70926889558125) (lf 9150566945342316298294)) (node (node (lf 10805780625) (lf 97863783350322) (lf 10805780625) (lf 10805780625)) (lf 135804116164807) (lf 3359035) (lf 1004403881369075724))) (node (node (node (lf 13355901063) (lf 122609640030288) (lf 13355901063) (lf 13355901063)) (lf 35737953558581) (lf 15503777959) (lf 7527082313574408159256)) (node (node (lf 12013707411) (lf 846751502642413576) (lf 12013707411) (lf 12013707411)) (lf 1564847) (lf 16980582645) (lf 918833285130780712)) (node (node (lf 14698373275) (lf 6936741465019331723284) (lf 14698373275) (lf 14698373275)) (lf 51132727140365) (lf 2105591) (lf 8265069198701746569292)) (node (node (lf 126455515504774) (lf 882808886426894396) (lf 126455515504774) (lf 126455515504774)) (lf 104576584825608357357895706) (lf 3293509) (lf 122605479329812))) (node (node (node (lf 9597722763) (lf 134155384815708) (lf 9597722763) (lf 9597722763)) (lf 66524816023593) (lf 7315742763) (lf 7600977376260437671960)) (node (node (lf 99516071190661) (lf 909801898767892488) (lf 99516071190661) (lf 99516071190661)) (lf 118211393151111) (lf 2039929) (lf 1135019264605519912)) (node (node (lf 846764701413179532) (lf 81371108868116) (lf 846764701413179532) (lf 846764701413179532)) (lf 1071978770998018190) (lf 8658034785) (lf 8043744299713359953998)) (node (node (lf 1433647) (lf 891820483728162884) (lf 1433647) (lf 1433647)) (lf 794719) (lf 3482023) (lf 122606955724842))) (node (node (node (lf 112709673787525) (lf 6567707497755597504520) (lf 112709673787525) (lf 112709673787525)) (lf 9224227824150620029098) (lf 16175194347) (lf 9298275989428408090648)) (node (node (lf 12282159239) (lf 6936642381429482881036) (lf 12282159239) (lf 12282159239)) (lf 5973352517) (lf 1153058410180968632) (lf 8265060178308352278580)) (node (node (lf 1826967) (lf 846770193803214890) (lf 1826967) (lf 1826967)) (lf 14698602707) (lf 3326229) (lf 9298276025712291807322)) (node (node (lf 102816619585683) (lf 9003056050843736145988) (lf 102816619585683) (lf 102816619585683)) (lf 942181) (lf 3383707) (lf 1004418177973239864))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 122607895412792) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 64324987412501) (lf 108858899628102) (lf 64324987412501) (lf 64324987412501)) (lf 1892581) (lf 1116999922052169780)) (node (node (lf 918820095354028164) (lf 8559955857719852957704) (lf 918820095354028164) (lf 918820095354028164)) (lf 4362575931) (lf 1974385) (lf 810733699129049116)) (node (node (lf 48929945329673) (lf 6789167508031340363788) (lf 48929945329673) (lf 48929945329673)) (lf 7046995977) (lf 8389615675) (lf 8265123228703135580212)) (node (node (lf 2214830097) (lf 8560181056392919564330) (lf 2214830097) (lf 2214830097)) (lf 16376283332) (lf 3440925) (lf 1004393985495842824))) (node (node (node (lf 13221568645) (lf 1004418178912763974) (lf 13221568645) (lf 13221568645)) (lf 9002857885867424759956) (lf 1908965) (lf 810731499300388888)) (node (node (lf 10035389081661512712200) (lf 8560090965708674318344) (lf 10035389081661512712200) (lf 10035389081661512712200)) (lf 139100905971869) (lf 16309182643) (lf 8855355975473992138780)) (node (node (lf 1269787) (lf 8560181039900245147660) (lf 1269787) (lf 1269787)) (lf 1679437) (lf 114852675792889672121417788) (lf 8265060181606887161914)) (node (node (lf 352291) (lf 8560172056890246201400) (lf 352291) (lf 352291)) (lf 53332287348761) (lf 3350935) (lf 122604942491660))) (node (node (node (lf 22541666164741) (lf 134155384815696) (lf 22541666164741) (lf 22541666164741)) (lf 66524816023607) (lf 7584161833) (lf 819738699360550936)) (node (node (lf 14161436819) (lf 882780299124572168) (lf 14161436819) (lf 14161436819)) (lf 565315) (lf 16980549861) (lf 1116992771199516712)) (node (node (lf 51129237020685) (lf 8560090972305744085012) (lf 51129237020685) (lf 51129237020685)) (lf 112713566560397) (lf 2056431) (lf 9150548943038434689100)) (node (node (lf 3959808043) (lf 891816085681651772) (lf 3959808043) (lf 3959808043)) (lf 1126021967331803290) (lf 3490139) (lf 1004403883113906214))) (node (node (node (lf 11476885643) (lf 6567671468958578475016) (lf 11476885643) (lf 11476885643)) (lf 136901614280857) (lf 15772246187) (lf 9298077831044803428376)) (node (node (lf 6641530511650192507012) (lf 1044909887320686600) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8486466157489704943750) (lf 113643749955258445950812216) (lf 8043699246124900122670)) (node (node (lf 221199) (lf 9003056024455457079316) (lf 221199) (lf 221199)) (lf 62128917192783) (lf 17249050873) (lf 8855446074954330406990)) (node (node (lf 16174669969) (lf 909834884116725828) (lf 16174669969) (lf 16174669969)) (lf 1827035) (lf 3309941) (lf 1004411580500721714)))) (node (node (node (node (lf 1597573) (lf 1004418178241675324) (lf 1597573) (lf 1597573)) (node (lf 12685058227) (lf 7248478288) (lf 12685058227) (lf 12685058227)) (lf 1925351) (lf 918813493921382416)) (node (node (lf 1140973575) (lf 6936741458422261956616) (lf 1140973575) (lf 1140973575)) (lf 8389107771) (lf 16175194345) (lf 837755296893321244)) (node (node (lf 84628054252200188107210772) (lf 828739302619283468) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 7047159817) (lf 16980599003) (lf 9150666023434607001652)) (node (node (lf 6509830169) (lf 846774593728774194) (lf 6509830169) (lf 6509830169)) (lf 134154513055892) (lf 3391789) (lf 1004411577682149384))) (node (node (node (lf 1613957) (lf 122608834936902) (lf 1613957) (lf 1613957)) (lf 101717107957927) (lf 7047274567) (lf 981868287690604568)) (node (node (lf 10805715085) (lf 828737104132898824) (lf 10805715085) (lf 10805715085)) (lf 138551150149788) (lf 13724936103172250681396) (lf 8043744272225569259548)) (node (node (lf 10537361555) (lf 1098955282677628940) (lf 10537361555) (lf 10537361555)) (lf 59928551710789) (lf 1153060609606975676) (lf 1117004865827602496)) (node (node (lf 1867908) (lf 101160975990840) (lf 1867908) (lf 1867908)) (lf 8120967257) (lf 3473729) (lf 860280997248581652))) (node (node (node (lf 84122371432581) (lf 1099000918718709842) (lf 84122371432581) (lf 84122371432581)) (lf 35737953542185) (lf 131957033582820) (lf 9297978751853001097240)) (node (node (lf 10182836931262867980292) (lf 882780301003620360) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1663171) (lf 7986798647) (lf 136347495432232)) (node (node (lf 103914386186381) (lf 8560136008302017871892) (lf 103914386186381) (lf 103914386186381)) (lf 13758972044) (lf 1958111) (lf 9150566957436944203852)) (node (node (lf 128655344099466) (lf 103361341423676) (lf 128655344099466) (lf 128655344099466)) (lf 68725718605901) (lf 3514795) (lf 122606687289382))) (node (node (node (lf 1155085) (lf 7305541231908302716936) (lf 1155085) (lf 1155085)) (lf 136351858458776) (lf 8389533805) (lf 8265105198911463276568)) (node (node (lf 5838921751) (lf 1044909887589253128) (lf 5838921751) (lf 5838921751)) (lf 4765294601) (lf 141303956283625) (lf 837768491032854580)) (node (node (lf 1319055) (lf 882796792335859750) (lf 1319055) (lf 1319055)) (lf 62128917192781) (lf 17248952545) (lf 8855419057754612645974)) (node (node (lf 1966224) (lf 107759387934788) (lf 1966224) (lf 1966224)) (lf 53332555800657) (lf 3449251) (lf 122607492759602)))) (node (node (node (node (lf 1089541) (lf 1099000917242314812) (lf 1089541) (lf 1089541)) (node (lf 12685090997) (lf 134148204101712) (lf 12685090997) (lf 12685090997)) (lf 7315726437) (lf 9298275985030361579536)) (node (node (lf 9731956875) (lf 765686709618032648) (lf 9731956875) (lf 9731956875)) (lf 8389140541) (lf 7852679251) (lf 918820090991345692)) (node (node (lf 101715094462601) (lf 846753703007846412) (lf 101715094462601) (lf 101715094462601)) (lf 99740291179273090748661770) (lf 16846119099) (lf 1135007169977516086)) (node (node (lf 10805813401) (lf 97862441107506) (lf 10805813401) (lf 10805813401)) (lf 103366625961301253300994070) (lf 3162419) (lf 122604674056200))) (node (node (node (lf 11208302727) (lf 1044957722653294666) (lf 11208302727) (lf 11208302727)) (lf 9076653869361651826838) (lf 15638257831) (lf 1134990677302902808)) (node (node (lf 5570207763) (lf 7305757404690416893960) (lf 5570207763) (lf 5570207763)) (lf 516143) (lf 16712114419) (lf 9298275991627431346204)) (node (node (lf 12550627475) (lf 6936723450620822208532) (lf 12550627475) (lf 12550627475)) (lf 59928551710733) (lf 1007727) (lf 1135030259721961536)) (node (node (lf 56628540137479) (lf 1044936275868319800) (lf 56628540137479) (lf 56628540137479)) (lf 51133398278219) (lf 3178821) (lf 1004413777510744084))) (node (node (node (lf 1006739467) (lf 134155384815704) (lf 1006739467) (lf 1006739467)) (lf 66524279119913) (lf 1925227) (lf 1008889885857677336)) (node (node (lf 10537312403) (lf 8560181037701221892104) (lf 10537312403) (lf 10537312403)) (lf 15369609413) (lf 16712130743) (lf 981896874993221672)) (node (node (lf 846764701413228692) (lf 9002893894868871446548) (lf 846764701413228692) (lf 846764701413228692)) (lf 61028197556295) (lf 8658067577) (lf 9298167931624653324364)) (node (node (lf 7315365901) (lf 103361341521980) (lf 7315365901) (lf 7315365901)) (lf 68725987057693) (lf 3244397) (lf 1004403883382341674))) (node (node (node (lf 86321394720907) (lf 630578721870413832) (lf 86321394720907) (lf 86321394720907)) (lf 67623924949035) (lf 7584211023) (lf 9298140881439586730008)) (node (node (lf 14429659287) (lf 6272559594774731063308) (lf 14429659287) (lf 14429659287)) (lf 7047159879) (lf 1153058410315284664) (lf 1116991671687970868)) (node (node (lf 1269903) (lf 7231952432688632627242) (lf 1269903) (lf 1269903)) (lf 7583965201) (lf 3457297) (lf 9298167937122211463254)) (node (node (lf 102816619602099) (lf 1098986069003272260) (lf 102816619602099) (lf 102816619602099)) (lf 17181712606) (lf 3391869) (lf 1004411580903374904)))) (node (node (node (node (lf 4630618117) (lf 122608700555332) (lf 4630618117) (lf 4630618117)) (lf 134702591025301) (lf 7315693637) (lf 8043483061248158040088)) (node (node (lf 13892706439) (lf 6936777487219280986120) (lf 13892706439) (lf 13892706439)) (lf 8389107741) (lf 16443662547) (lf 7600977378459460927516)) (node (node (lf 720660063086346376) (lf 882782498953134092) (lf 720660063086346376) (lf 720660063086346376)) (lf 120410416439435) (lf 68727329366109) (lf 9298276005921082507318)) (node (node (lf 15100813465) (lf 846777892263657528) (lf 15100813465) (lf 15100813465)) (lf 135804116066455) (lf 3391803) (lf 1004411577950584844))) (node (node (node (lf 13356032135) (lf 14965997648) (lf 13356032135) (lf 13356032135)) (lf 31339772813337) (lf 1908841) (lf 8043591147639215128600)) (node (node (lf 14161191059) (lf 8560136001704948105224) (lf 14161191059) (lf 14161191059)) (lf 11806492703664705601592) (lf 139104933028021) (lf 1116991671687872552)) (node (node (lf 1286173) (lf 7231889370199221420052) (lf 1286173) (lf 1286173)) (lf 59929625468997) (lf 2105583) (lf 8855365009061525962828)) (node (node (lf 126456052375686) (lf 882808886963765308) (lf 126456052375686) (lf 126456052375686)) (lf 104576584825607806998102042) (lf 3342661) (lf 122605479362580))) (node (node (node (lf 10403029131) (lf 127558314983528) (lf 10403029131) (lf 10403029131)) (lf 66524816023577) (lf 16040943819) (lf 7896125281440327368728)) (node (node (lf 10268876933) (lf 74772696924168) (lf 10268876933) (lf 10268876933)) (lf 1035945575865442498) (lf 66528306077785) (lf 1008923970718318632)) (node (node (lf 270363) (lf 1098959680724140052) (lf 270363) (lf 270363)) (lf 5436465229) (lf 8658034753) (lf 8265105228598277226574)) (node (node (lf 11142328850567594852366) (lf 891820484265033796) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 778331) (lf 3539313) (lf 122606955757610))) (node (node (node (lf 112710479126669) (lf 6936642379230459625480) (lf 112710479126669) (lf 112710479126669)) (lf 9224227824150620029082) (lf 16175194343) (lf 918820090991149084)) (node (node (lf 14429642887) (lf 7231790286609372577804) (lf 14429642887) (lf 14429642887)) (lf 7047094341) (lf 2056315) (lf 9150503893848021368884)) (node (node (lf 1564815) (lf 846770194340085802) (lf 1564815) (lf 1564815)) (lf 8929206034056095482002) (lf 3424537) (lf 9150666047623862812768)) (node (node (lf 1089971177462849682) (lf 1098986069003436100) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 876647) (lf 3408255) (lf 105015709204536))))))
set_option maxRecDepth 524288 in
private def p14548 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x68429941138d7e0a1438882af07e217fc386855907a60f2c37f8709026a044c321819701b60554037807f0c2601240c98375014e15dc2d7823f0ded044e2ac8285031e0ec4089861306ea18a41fa41138762063c0258285033201fc0aa80c90dee096c2f281130b0316042d843f1855e1c4414283f1032e1bdc2ad82ab057204cc2ff870d032a0b0c36085b10746173438282b501b60fa407b8375023e060c055861287e3190c38886bf050a17fc3868559031e0ec41f886298ba216cc37b860184b616d22ffc929055d17f6212843508a1176e38483110bb517e624082410bf228e201ac1350e1100ce019803503051106240835c80a300440284405883212c422085d3080917ee24084928bf31c2418885050bb517de01281aa81fb0aec07e4485835212122fac41d148d0cde1588a5682770f9c09d4331866e0cc22e4c3430b9117be314864c8bcb0ac453442d5858e0b522eec02114e1176e1ef8a588b9f008451f43f38ace292a0efc2b703bd0f760c88a28856b0f741f9422d856a08b20dcc1a5037107d60d481f48b6b0ac450f42c185620b0215fc2b1057d0ef61ef83bc8b6716d42d941698b9e05a22c4c5cf0b11171e2e785c68af3173c2bc45818b9e16022ecc5dd0bb516462ee85908b8717bc2e145d58bf217da2cfc5f90b3d163e2fc858e8ae717f42b9459d8bfa16722e9c5d90bc90f862fa83e0800f17d400345398bfe14e22c5c6010a7115ce2fd8538880b175420243e18ba610120b4c58b02d1001e2b9800684f30acc13c43bf87be0efa1ccc3e107310e6e1f0839a872f0f841cb436d86da288218cc2c906310fc61ee83f087f70f941fd49f987d227e2488c2b9122124d61678a5e894f0b3c53040c7894e031a495c2c7147924a60cd853280570b2c01543c3805a28ca0f2c2bd03c90b6616582d886ff0f9c1e14325859e0c92190c2cf06410d761f5835c84670aec1194237857608da11cc2bb04710a0e15c828284fb0ae413e427b857209ea172c2d106fd0b3616682e487430fa41d04231857608c211ac2bb04690b9e16682e685c70b3417142df859a0b7a170c2cd05c10c8e16783228483120412043c587ce0f121e3c3e7078d0fe61f283f887ef0f941fb440d859a1032112c42b0449248e15d8a408aff17bc2bf491f82561c222e2c5cf0b89166e2f7859a83c716f42f3406583c601940e647158af6179a206c03f087a0b9a007c00f081a06ba09dc13b012e060a360c1950e29191e0ce811c87eb0f741fa45cb8b9617b62f785ec8c53191c360862b048e18a2360c25f049a1b02323c261049609743234723917e21d40a288868d8f00dc01180508d3710b4535464d8d8e1932349c7230d360a1c34946518cb20a1c328471587ba15941f88a55047d09fe15c827e8d8f1c5412d82450d8d1c5636782490e29193632686350486196248dc037037d07ce0d481f28e470a3414a87229223144413f40fd846e03d407e805485030ae414048fb82660562376c46700d6073a10ac42b042a06ca1fdc56f07f51bae37589f305f6277a375c30705de281231cc6390216041c47d463992220414480432d8c720cb448f832f12690cb631c86eb065a248a375c3330c7324ac494833f123508f611e863914f61bac12f86ec94f7091412686f68c7308f43218639048e18ea3acc74d0eb20f2c3a949f981ee0e82198c335066227e22e4c01f05ab107c16a45bd8b9216f20d8c42d005e06c22bdc5c90af529e6248848f0aa529de01481aa94eb09842584a73805206ca538c2c70682051c51e8a3f0b4f16fc2bec5a70af929be2a3853b14db109c2494a6b805e06ba513c43d144d0b0e2ac82b1032a0a5c1614a698ab60b02112c22514c5299e16683eb07d20b9a242c499016a12cc24281f48b2f17d42cb447188de11c43ab4a658436298e01681b0824b02740594123824605b409240c7818e0dfa162c2b105892986031832094bf04d4098832094bb0fa407d8015025e060a2c9c5a90b0b17f42c9450d82e205fc059450b8bf21612044c50d0a161052042c0850016022246dc8c711c60cbc46d4a5b82ce028a52cc12b07790d6e1f580a106b5295e1ee8195058a0fcc52ac5b10b9b173c2e64a53884e294601481ae858b06541624a4f8572145423e8552949b00b41c84a4b897a14ba0aec4a7018e07fa0adc15b02d6057251fc207016a033a27eca3f084e26d227cc4fd0a7a13e2524c3071349291e28f84b2948b0b1c16a45e9820603322ebc5e90bad290e20481cc8aeb15d42f284b29483136c0808234947f10b44d282ff135d28f6210802105a913be05b80ce89d713ac2778552805700ac16c4a3b884e06b229ac061010114ce1f283fa81cf02e40c1811501cd02ee03081e1039902e605d80b9030512162cb85f50bc10d6e242835a862f14cc29d853480030014000831694730fac1ad45c18bea170251bc225146b10ac0d9431788b60c5a519c21b035528c621381ae945f109c21689fa8aef17742bb40fb81f603fc00a4a2d81fa03e400a40f181e603c400a4a2b8a1e04d41e24a2981220292513c03f037d09061f3831b06b508fe15882c2847b08f411f82590482191a11fc23d0e2a08fc32c423d84a608f4128864c894302f425081fe944b05b40ba81588e8f19943aa83a70e8d288e176830706062352510c37306ca1cf250fc1950581) (ReplayFast.packedGroup 6 0x62422385b10b8e0f5c065803482630184046803506c21c0c0f380a9090207342338a38824b10ec16640758d161bdc14c804908e601d2065c08f0e1e17f404e85f8811f0dcc01a408d8c2601c6038870d00fa0dfc387407d86ee00d203ac075122d01c61ba803580fa02341f8870d00e200d403f86ff015201ec03b86f703320124303808f050e1bc415c81331222055c05e801501960f2438483e7145605740c140cb8aca210419b818301e628b42f7408f80e201f401a807f0dfe1bdc04683f1123d0236038807d006a01fc37f86f700921c4414b808e806b1bdc038807d0332012401a870f03ce1b9447d81590de204c414381c7039225f201ac6f700fa02341f8870d032a01c40cc8049090e23ec378828707ba0e7401a85b10b521bfc2e6858506b90236038807d03321c44046870d01960fec38740cb8e221bdc14b80491451023637b807d032a0b0a03ec08d0d1601c403e86ff019602bc09286290e1904960c587050ded032e03e86ff0d1601d402480cb122501f6345807d01970a5437b40a3885606b203ec68b00e202341e3870d0316012437b80a3062e01f426381b2814f06ac0d6800b1485023604687108123156c024850b0baa0a2429386f109fe0a02047c473139d0236345807100920a7c4e583d7010b1c34039c1a107f101c653b808500921bdc0388913050e1bc428881ef0ad214c2038c61300e61bfc024807102b62884042c0710c26012438886f70322156c14b808500de049407486e501261c0c1ad808d0e1a066c299856f14521c3a046c2b507a60f2c2b886fe810b1c4437b8613032201c416184050e1901c6309868b030e024438880710e1e15a437b8295010a0fdc386408585520ad2038c0910e22184c3458071030e01243028603090e1bdc0f682950ac6029448980e90b6202140b3808f011a024c2bc8589064e14a40a58703014e1c3400c835b0ad614cc1a3819f139e26f432182d5019615da048c6130d1601c404886f6945311bc4e74a2582b6288618b838506a5287e0cd83fa925308fc0a685890b6114a6309818701d20ad404983cd12521c0a051c04912260ad40a3831706a60e144a540918c26061c22385b10b1215e414c8091014614a4372809307b20f4438186ff1253044c384470587aa0a5415a46c1884e11421e2c13311f614440c1827f02ae01dc03d83c50a5d128609484a082bb28b40ae45d9825e04c400a403580920f2401a44a1852217621e2ca2d09410b0e2b2829705860ad41e286bf8b6217341fa43c58092289432683cb02d6065c3848643074e1c141be83c50a8a0e82326c049079600d601a81588c5315ac299428982520a240a644478532111a048c09101451766283827887e315ac49443dd832a0ad2050c12b02521c24378850f01410f1e2b583f082230b042c0811083ff28b411b4135881607fa092c09101d308fc50f80a281430c6c09e83c6809302840748569009104361b586fe81d30f7438682850e22156437b819501d20abc1ce82b50b620f2c2e6870907ea04d41558517078a0df41d1870481d30f7438680e906ea184a074c5d90dfe0abc38883dd0e1a0aac15c813301d20f2c314870881d301fc0cc828507ba1c3437b8195073a16b42bf86bf024a010c05581550192036c321826f04b6043440180e90305049603f819907ba1c3409285fd86c61c0a2ecc3dd06d61c320fec1fd046115c618d87088aab03d411b4537806e06f2294ca5b0299140e2b783f0891b10dc0de44478ab608fa1bfc56f07ed02860f782850dee0f7438681950092155411f85a90b0a16c42e6837f0ae20a941ae80a086ff0f7438680a1009214ec2aa870f0d7e0a14345818b0dee02942d885af0b9a17642238373091a0ad41fa8477079a0e8c38187090e0a0c6c1be837e8a0310f416643dd880a0f72236c17701650f76024856b055d0ef628283bc8143012438782850dfe0f74386836f0ae2028437b86c10d150f7635f870f0092155437f856b07ba10160cd83f887bb1bdc388846d050a1814301868b07b202942d585af0baa176429485270a6e140c280840509150d7637b81950e1e158c378860700fe066451080b303d60af41b983f507620e8c321870501b6013c0268a5d0262055218ec19701b6055216bc31d00d9044e18d835a814b062404540a1850a062c1ea864c8117158c11f40498d7e0a1405086f702261bfc494870d0aca065411f85b10af20b5c3098a2906ea012405380a507ba01bc04580930dca1c0c241835d092617f41a94a2983de0b5e05081130dfe01fc0d682d706a52886045809b0dca11e40e381de943f15e42d841138226028437b82851252247e38686c1832a159411f85b10b9a0dac1fa82b507460f24382870907d20df4515439d8aca08fa1bcc0250365028608980a10d160fdc38682a9879a1c2428781ad098e14aa050c68b07ee1c340c582850c9a1a2c1fb870d0552184c1ce86ff03160a141b483790e061c3c37b8565047e16c42c481e900e202840a68241123d0e760c5828506e21932154c68b07ee1c340c58113050a1934142837306c61c3c38183eb013a120437b82a906ba124c36082b90a2210d41d1855308a21c142118425073a0e1a326c6f7056b159411f8a55056918a61b983630e1e1c0c04e82408c03176424645ff8aca18022efc5b30bbd15de00385b687e3)) (q (ReplayFast.packedGroup 6 0xfec416421f87d20f9c1f585270fc2087c42582cf0f8202fc1728413064a018c3d481d510bd0b3e42f82cf0f52149c0ea87e087c70f8c2df42cf87d20f9c167821f1096031c3f680b507d6129c031885f064e0d1c19288210812107c0108a450b7e15f4066820314e5149e1f383eb0a1f01ac23383248a17214c152c82105fa210a10fc0cb10a60e5427f882c8403004404040e987ca0fac33483a50cd5024e04980e910b20f9433d885307de210a049c20110b20f941f380e90322024c0b981790a16204c0ab829d043e0a92285c20110b20f941f380e90322024c10c8507869e05cc0bc822502a90d3e2158a72840308043e083c30125080642c83e507ce03a40c8809302e605e40648157042e05cc42c83e507ce03a40c88179019205544308201040e1fb45398501085a0e3a100c3e507ce0d3a074c5490a8214ac25d87c101d2216406583e502e605e42158a730f5205540a38621097a0804311450187d20f9c22344ff87d20f9c1f582df05c2103c008832489cf15242a0852a89c70f3433044bb8a921504255c2250a55121e1a08a4481d303a4049435b899214ba0c9c0cd02631c5425940e98a92150429882190a55035e15384708127035c2a485410a5615042a680d709ea218442c83e507ce024c074813103260f2c255863e8327201432282570c6d03a633d8641095619e2049c85907ca15042a680d709ea2184402848701260d6c33c409387ca0f9c0c8817302f20fac1e583c9026219b4333855d01c605540ab806f00fe0a14305865b06d2064c04980e8890f0f9c2a0854d01ae13d443088050cea0d6e271885281af21641f283e701ae0a941ad84c903230644243867307ae19da243c3cd07a219ea1adc0d7054a201442c817302f20d6c238c0e302ad0d6e0be854d07ce0a9c108823506b6192432a8247098a19d21adc3e507ce0d6c32b864b048e131433c435b8796196c3278247098a04c2152c85901960f941f386410c7e0f2c32284bd0c8608061d2885281af216406b8201040610ac238820306b5080610183e507ce06442158a730f52051c53187c081af216406b8805040610ac53987a906b61f040a384bd0c46095c30c40d78a92150429882a5040620140be854d097a131c25d823d08e208d406b820088e305cc0bc8a7302a90c4e1f483e707ca1db41f5875f0e8a129c189437387d20f9c3a183cb0e910d962a48541058b13242954215804a0852065c47106c902562b282c5012a11ec065436590860f941f483eb06e61d7c1b2877286e7210c1b983e907d60d8c3b0447387ca0fa41f383eb0eda1dbc1b3875c88e3153c2a0849288db18042d74313862620da22ac3e507d211541d483af0dbd11564298795061a20fa229c0bf05c9111e16880c6880b1e7c206879a87f700e41704335807e14020c8c61f032218820b5c16b08d90c6613881ce80b7016c19a831887f310d417143f78a96124a191c46706450fc611781be87c715f406643dd83ea173c14884b287b317b42c340838b6617ca009c00d0026020a1e3c00d0026021a1e2c4e109610c661db8318877b10b4528439d801206ba062c3930e8a031432f439387261d1c1d283ad0cc50df61f1809502d10dde01c82cc86eb137c258436f804e0b620e5c42b035d07260e581c90812002c0d7435d893202d41ae81f30b32165c2bd85e114ea03321aec2490496033438a84b086b700b451a4351886a0b321a7c6410c7e0f2c3224337893212c218dc02514690c5e13380e102410a261d6828885670acc2838572862303dc08f42c380fe06640ac42b58ace12f427b42a9812e026400a404d809e013400a429989b208e2144c0ed09960e62120c63708de18ca11fc3cb0e9d07e6516801503f208d20f6c4710f0211cc3a9419f833e26dc2718a1c833f137c27289b8812317ac09482910a0e02420cdc19b0cf20ea4337419b87560ed43ba4161899605742f885cd0b8a0fd40b08398830f0ec40c34191879618920c3c3af074619c20aec4cb09cd056e196833113ca0d0c50540c587661d1a060c0c50182060a09cc2b90266060a098c67d079619d2093c21314c5034e13c80d3047d04360ca81c7050e1424096839d04f2034e2cf85aa8197164c0ef40a1832a0e72048c59d04f1023e229840708a90236204800b064a0d42042c0d301be005203ec37d074101d603a86b507b21d5203ac3d707a61aa2038c13302ad012609c8182806b0124303807500fa00d403886130332021437b870307d6027414b82870e221bc42b482b9078900d601a807500fa287c3868049011a023c388810d00fe2892047c03500fa01d450f870d021a02340428703013a01f42408a39062201d450f870d00921bdc0ca839d0b62171c0cc807f048205643268709024e0ef2042c075006a01f450f83630e1901f6387807500fa184c0cc808f07f21c3203ac08d010a00d408680750e221a2c37b8189009202440378295073a16c42c480a10e1e15a429882a90a220a2437840a18dee1a2c0468091052a01bc03a87110aca062401a83670e0602740508929079a1c2418d8a390a7e0aa2048c6f70d160a5403a87110d161bdc0c48049073a16c42e3808f0e1e15a4298834f055213fc28785da80eb1bdc2b2868b031200d414c844707ae16ac06586ff06de1c3c03a806f026211cc49481270121032e345808d0dee) (q (ReplayFast.packedGroup 6 0x24a10ac3e907ce07c624f82e482b310ac10e81ac823310ac05b409388520d2c0498407016f00940d74093887e024c3e58037023208bc28083790456056405d8025042a0c5410584e1016e1a6c40c40b7892e02dc20d80210962179c02a857b0bd1046604987cb006e05f42a681f1023208d40df41358b2e06a41f081f508ae0c6208cc0930f96246c08c8229062a081c1148315083204d2114c21d063504d63e584990452165c2f08375085104663e5843f003e03a408c8134845f0fa41f582c2845308a411787e7016a07ca1bcc3fb0f9600dc1f8434b861e0822161c7e7081a1f12115c3e907d61f34206882684130fa41f5878f081a1e1a0acc3e907d61fdc20687c6826b0fa41f58404824f01840e64119823202b436340bd89121e8a05dc5490a8203a425580e9003e02ec05e87a70f56147c11287ac817b00b451b80bd024e218c42e8525102d049e09a851f0a461eac0938814826b1e9c42d85211022049e1108151055d02f61108a76817703a4016801f000215042a68a37078613d40ac87a710b6217440184e1017a29442048a77017608843ef81d3102102f6401817d0a9a08dc3e8871f04561fac05e8213026a049a0acc02d06f215042a6802d146e0f0c27a800102b20e0c1c283ef07520b0c407884f06960822161c00107ca05e41f383eb076e10bc40b880b09c2129c3c1876b058620341b48616885f000421788631076149c0e987e2885f1384104c20901c600d21d4c7f30ffa0ea4200c3b70ff10fbe1ca80e30816298a1d4c8070a4e074c3eb438587860f9c3be8733070a1fcc14980e30e150e161f3825d0dc10e0e1e1802d146e0f9c1c186b30efa1ccc14a83a90fe50e0e1e1802d146e0e1440387f303a61f5c29380610ff2021c1db834907061ff21c2c3e5070a0f3439b8783052a0ea62708816870b1a7435b825d0d0105661f2817302f20f9c3d6879d02b213843c1877d079a1ada16dc251021e160416041b9842e06aa063c0290395016e1e4877c803f007c3de801f00b6000200fc2db003e031c000852703aa06e2063c0010a821534216838509e60ea442b83ef14ca031a1f7c85d0002153c2a083e50926211c24483ef0efd0ea62a683850a8213cc2a4852b0a4e00041f281d50fbe1f7428f84df0f060fbc3ed42db8002007c27f882f05ee21520dcc2db0fb100c62188031038606e21bcc22103550d2e42784e10ff90b6e18182ff107d0a961b387b8803f007c074c0010f7a016e18782f70f0a0fec3da401f854a0b6c00f805b01d20e0c00085410a9a13cc1a5838306f20edc18782f70f260fec413437987ca0fa41f3877907461dc21a5c3e507ce0fac42483b70ef21d941b1883e81d30b6c152801f00b60e0c00080e909be0004224845507f60b4641482c985e620fa074c3e507d20f9c42b884f076e0ebc1d4876c818f031c27084df1001031e42b84e51011016e0008835061220ca00fc2db054a00042a083e90a9a0fac279801f1036208c40f84df00b603a406383b7103a0bdc1ca881908220b7a063c7c9103e05f41f283e90a9a0f9c3b887790c120e1c1d380c70cea1f9411c81190e3a08ac3fa40e99046207c26f841905920fa41f383eb081a2064217834b076e207416880c7072a1f940748495081606a41f085e10962080c1bc434b82fa0f941f4854d07ce1dc43bc8609070e0e9c06383950cea104408c82351235016e000881f061e1e3200fc54d054a150427982db0002100400f84e109be200402d834b0f2a070c22a434b804628ca02dc00108521f3c1a582fb0f29007e00f805a88530fa41f587cf081a20a2200c0010606215a1a5c023023200dc02a401f88361004218842f062a007c1f483eb090e16ec2e984ad0a3e1f4c1a3c40d105d0c561f483eb0faa1034418405b8682007c20d82c700de0fa41f383471076215c24385b70b82016c1c382d1018e1fc40d483e101d20d2c3a740e987ca0fa41f583150ed21d8c1e683a70d5a036c074439587d20f9c229405b87d20f9c201849500b6114c4274347803e106c24385bb0ba60e1c20d83e907ce02fc1728495081612c41018a62862700b40d542db8002214418782f7059f1e5c1fd882a854b08943df87b70f860fa41f382cf0f76127c172800d03ae1ec421582a4859f116c164805b0b8216dc2e487b30852075c3d8802f054b088c0d940018002214a10fc5ed0b150006152821f0002153c2a08381070a216442588530f82041c3cc83fb105a0e5416782db068e20dc2498843076e11ca16dc21f0702212c4298001070a1f04083879907f620b41ca885907ca0fa40b981790f5205540a383b10d610b3e10f83811096214c00083850f82041c3cc83fb105a0e5442c83e507d2210c1f7874506260cf43d442cb892e04c4277421f8002214c1d5886110a615042a483e507d22164421885f0a560fbc28f8776819710240e740938072299a000c50b0002212c167886110be087c41b80cb0a9215041f2854d07ce214c27988590a560edc28f877d074a1dea000c85f059e218420e82cb043e20dc22d82c90126032c0be83e902e60f9c06383830fda1f040d48499016a081c42c811f066617d41fd85e10bce20b42e083e10af60b6c00080cc87f70fa41f583fa8a5315d42dd44138dfa1a241e686fa859f024c065817d07d205cc1f58381070a212c429811f072a) (ReplayFast.packedGroup 6 0x29722b2c00f145903c600780f081f7003c07d4015801e005220ac00f082909e618a8278857f0a5c15f424b8aca092a194c2d3065105862ae81608a13151411c4475883e11d213cc56909250226007808914f10766096850904f207642c885a286970e9c1a5437186e214562da859505fa0bac469449b801e144c28a849a8b6b165446282f1118d165617c830b060a27722c2c307130d15e60ca825305b90d2e076834a84ab0954130803480e30a8403845778612278215fc55b057d15660f380528aab135c119444189620ba417f8a04825f159c22040d98a8a14b206ac19701b2055a027c12f01aa055a024c04f00910c960348324890312042da453f84b21aea229c4531431145e0ef83908947120429f409d813a128a1d0c4d507410e4e26d83928523109c5324265889a0e620f9c06b08ce07320dbc4d704c904a609482910299069625e852a800f165c0d28499016a0f8400381b703e5134e26984e90cc9134e129825f0c7913464e089bd05e626ea216c297050e1ca220dc41f0836108450e41f18bb2054a0bfc02f085a0b620b8c55102fe150c0b882bd03d6124c52981f103d1069e0168a3080b3069c02c800689830fa41f584aa896f0e541c342cf9082214418582f1059d12b626084b7082912ae21a82de84ff04f428b827e84cf099c27b44a3890228e21ffc3ff08e912760128054849b0ed4126432380d60c8a24dc44d08961052242c981130a0bec448447b881e10242284479894a128c2a9443b842e28ea1efc49d0936154a1ddc8010ffe060a1ccc4d309a21052132c2650aa90ade23d82b707be16b42d885a90b860df42b983bb073107c61e480b283bf088c1a741c78842173c24c813082cf10ec2a94163872207c41c4415f8072014a069c4bd02750226226844b0111022e14381c70ac611e404581df02c6059c069408b8b2a16142cf85a904f2057c045409381260002125c5610ab21ce2121c243049501260788048887b136c242403f887a00fa125c24b095a12aa125c9af136a0bfc4d242438af2090c125872e8487090c12e871a8497092c38944ad895a0bf44d3456b81c20e421b6c56b0aee0db4397457784ba0984329436d84b6199217bc36d13ba0bdc4f6436d86060bac501435f8aee0db41af83630e7d16d601c83828b5f0bac18182fd140515de1b6835f0ea50dae17482ff13910d7e1b6836b06be1d9a236c57708da0bf418588aa8b3b067408f4593841a08e22c5c8b105fe22aa2c0c427089d15e636d86cb048e1b0a2bbc9af115e0c344da457190de0bb443a456f81e2191a2b5c62d0db6097c365432991b60ca419c88dc8a6726c44b581c3115911b64d188ad060e26c21fac3f5075e0ec431a43f58c620ed437143ed87da224444c82ff11290fb61f6830d07e90cb619688bf116a0bfc45d432d865a0c3418389bc865b270418089cc80bf0cb402f40a58ac611b405244ad89560bfc17989a080bf14cc02f448b85de249a1fac301130902860ca856507ea29540504441897e13da1a0c5630916177c045433182da05ec059432d8a6606340c4862085bb15741d284410585056e196815b06620d141a089e680830b7402040bf817e0e1a03ac4ad0cd20d7c331405b80b601d22afc3cd0e5501d603a878280b701d43ad807500b514fe21c82e68107157c0414533832a062c0c7861a85830b044744385870a0c0c18788b4870b270418288be86e30e1446f89e905de28020cdc8df13d20c1c5064187830e066a02fc657030a1a6202ec05f00ba060a1b0c3710c220d84307452788c20732068c0f101a20052153c4c9054d149618388728a17002c0e643d387a60f2c37d44ef805214d2068c0d1023913a6128803480cf09f4033827e89cb04cc15081f704fd0c56264831489c3118409344df850a14c2258ca0d13d20bb4500411181da0442256c36b06c61972255c9b113560bb44d1449f83ee248a1f6c989060e260a1c9c10104710dc61f683710725125e1498454892b15841fa42a7854e14ba22dc6eb08b5121e1b18454849b133412684e8890b040411b447391de27ec1778a0885830b044f182f913e90b061778305140d06f631986cd048a1b12088c18d022100fe01f81bc81070b0404184e888b7239c51188c8840300241004455832a1152028c00b00a1115e17d830713c511562b286bf07a9114e2708a1a8893133427444418b960fd2217c19902a5103601c82e283eb126405a81f486bb02d40f9406780ce0732105c20b06b905861d28160878b10641e24405840e12121bec2b706f90fc614a80a487df0b1c2e443d58aca16d21e4c02514610ece06480ba8753027422043938da60da436c436f884a0dba015c42500550e161c2830105ea277a1c2c8d505d223221c1c43905c500ee01d818286f3066404c818286eb0e141ba838305f60de21bac38506ea231c17988cc870b0e4c1c1838506f10e4e1ba88c4870b0e0c18689dc86f30de44f6438386020c1c1778a0286f30c3417a89e086eb0dd447082ed11a50dd617f82e911ad0d2e0c6810e863713741c987450766197a161c3a505850c6603081ce862b14fc2a3852a8277159c2794049833a04ec02683e700910b2626284f8858715740ae41f3893207ca117c3e907ce0f541e6874284530f941f483e70d421abc1e486b08127024c17b822884570f2c33342298592)))) (q (q (ReplayFast.packedGroup 6 0xe52023c54f0a8229b4539400d8406141c10183e507ce0cac009874b07d6077c35284c7044a0d3c0d980470016003419082150f420edc3d24047828e03a2015c3e907ca0eac3a2401387ce0cac015833b07a6004c02780470826020c1d3825106c6125a023c02b07a60f9c1958013009e03b41d381df0676007c2a4854107ca132402f852f050a020c02383d508aa16b42d883690afe043c04586a30c2a050c1be81e70dcd022e015833b0a92077c2a084c90a5e0a141f3832b01060f4c009804f074e007c023845506d20a8c1e686910c1a04340f386828107157c34b404f89c61872023c32b07ce096c36b83cd0cfd00ae009832b07ce00ac02380bd0142096c04540478056004c19580c50106134c397865304b21bd2015c17302f2011c02780d7065605cc0bc83e7014a038c26281550a8215341c8802b09e5020e2a4854d056a034c21d83f280e320d41db8848808f011c1f4832b00260f9418d855d003e0f9c1f586d70da61b54316808b099603b40c780c50d7a1b2c149849707aa0d8415b81e70d71011e19580130256013c101819507d20f9418d855d027e05cc0bc83e701c601c40628155085a0dcc05e806f022217fc26580470b5a16ac041857f0b8617b42c7844306960a2416181db0a3e0b2a095c32b07ce028402780c58a921504153404f82e605e451d8a7707660552009c04f02f2036c18e801f0a9e05f42a083e902e60f9c08f80ad0026058c1b78492814b08fc3ad40a18e560f2c398408b8dba0f2c36b404f81160cac19d81df04520284354804f0d2e097433f404f81160cac00f869703be15242a0804f050a0a4c29784c90825013e0ca822906560cec0ef80a10d52132c1d2854f0a82013c04140a18a9215341f982b5050a08ec050869681170cac2a683e7027e0f1c1e6822f06761cac14a808b0e9e0ad411d80a18746121a045c3e7052a0e94243825d0dad013e21f8492803f0cac1f3804f011604fc19d81df018a0384209801f067a0f4c1e6874d08ee0a6c395854d07ce028405283a5087e034c3a7401f81920f943a9829b08ee0f941f3874b02561d4c1f5872d07e206242d885890296007c21f835f01490316045813f03be013c064832b0a9215041f281510ea61cb406282c50df90546045813f06760cac1f3833d07a60f340c5874d0cc20e9c24a85d10b660fc4395408b809e032419583e507ce022c0ae875901b6054412580bd02c2038c1d6416186560dcc07683a707ce0fac0b087410e620d9c128849682c3063c1e5829d05b61caa0a8c0c907ca0fac39e872d03da1d5c3318477052e063440a834102a210fc00f87aa82bb12ec02740c587ca198c0c683e90e8a03b42b185490a820a4c16d81a5018902f611586608117013c19583e507ce0cec0ef82290d4a0cf4045861d01c2104c34b83e50d4a15242a0829301420e9429584bd0d51022e19583e50d4a08a40ef85490a820e9c34b84df0141013e19585490a8205cc0bc83e7009e055419d81df01160cf405e86a708ee158429583e706561a8c1e981df07b612a426484bd08261aa41d284cb03b2058416e815d0772059410f41d984ae19fa05ec17902e6013c0aa808b07ce0cac19d833d03b2051c3d1408b83b205e40b9804f02aa0cac1f286a5028e1d4c0ef85490a8214ac3d5808b017a0002045c17902e6055404581df86560f941f381df0eae1d2c1e886a483bf0f1c35583cb0d4507660bc8173009e055419583e507ce03a43ac87c303da0f1c23786aa81d303a42a485410a56022e2648a3a809f15242a081df009e1f0c19583e507ce0fac3ac81ed08de0a943a0404f87ce0fac253806f0656153c0c083e507d205cc0bc83450a0212dc3ac804f03da1d5c39e874b10720f4428286a502ae0a1413386fd00e21cb4393808b03b21ba40e2884503ca0d541a3426784060d3c133404f87ca0f9c1958345096e1d64027820314ed099e3f7820710c5013e19583730a8215341d6804f07ae0e941d384b907961d6c1338666897315042a683e70e9e099c33043d787ce0cac1e383eb07ae0f2c237873b10c60d9c29180a10e550f5e0b9817907d61d04355836702ae0a140508730878f0f341eb8750809f05cc1c08215078e145c02743ad86560f941f383ad0e0112de2a4854103bd0d161f383eb094e15242a083451072077c1f383eb094e0cac1f281ed0eb211bc3a0836710650d161a2832b07ca0f9c1f583b70e9a1d2c39d8367096e1d442378844896f0f941f3832b0e960fa43a185490a8214ac25484c9097a1bec3a785790e550d162a48541109a0d140efc52b03be14c2209c32b07ca0f9c209434586560f941f383eb03da1d64237874106ce20f219ec3670d4e0f343a6433b86560f941f383eb0e761cf41e6869e866712dc1c8432b867a0cac19d833310650cae41c832b10890cf61f383eb094e0d143d5833d10890d1619d83450f450f4e1178228879f13dc26184b908290cfe210833f0a3e14a416a43ad87a61bf41e7870682230eb4088403b807a00ea24dc53b0a8e126c249443989ca07dc2b28508832f065c0ba815300ee01ec078416791d227d41808a0e809310e40b3400f801e0122132c00f04c912b600784ac83e3003c0f84399801e0e620ffc00f03fd15be007856e81a3003c068404d801e0132154c00f055107e600781f8810b003c0424591801e) (ReplayFast.packedGroup 6 0x3e34d80b7004a101c204853700ce003c052809301fa0bfc4c081d5123103f649381d5130d024e17982e9130a07544904067804a17dc1a6815b0126085c106811100ce050a049c0fd048502260a380a48017294c005405f8652233a01bc0930829002e0ab850d0662002c34d8a31001211342258491091e0dc41fc82cd013a13541d0803700be022425283c108c614620abc00b089a02da0a3c14713c60bc44fa414785fa0ba4503400b83ce28ec1e4842714620cc4004802d091a055c0058147041a0a64228414787920cc4213823709b21142092c125028e1a3c147869c82af0f24198859c80170f2434d800b02ab17bc136815502ae0c044d4890d03aa25da0abc979121e07544d94155911a22cc0ea88688017079c518800b08f6073204ac6cb0db21b4c04a86b88203136c0808237041a0e4a0a8c9c311820c1c4ec410d85be0b84203839c8217042c0eb81d112f5042e4cf81d512e901ee03d810b03aa04320a7c02d01c206aa0a5c6270c56094c31a40a1833a02843234147850e0a5c34a4143885a1c841478730824b0a5414f828d0e490486149829b053a1a72084c657076a1cd206ec3af0cb103460928120814303740684093812602841c6405f857200dc02f8108826f059c09b88cf05fa238a09bc305061627ba095c05d010d01e603c807f002a0ab409b812a827b248c19a412d85060ab203dc12d0ae20c1c2454033829e01ec019413991d227d41838a1882630914364412d9232248417d886c825707ec14141098a261052077c0ef111204244744127833e114a092c63910ca042443941218c7221a2024c04905c5046e2318036822f102418c40f1824e102452840c5818a03c445b82e9116903c617a8301137500ce15e80f1006502e601e80b8822313441b589cd05da271a087c131019d04362398457119e0bb446c410b890a042c2c2889282170bb41778898820b24c4292891c8207004429340ef821604144b040ed917a04144a640e989b6040402e81f881cf12fc06bc5670a59034e0bb816f02ad03262a2853b09e903164e388bb05de26f2060c11b022e017205ec0af0152008a05dc027146102e61cf8124814b0bdc258408b855202ca035c199011500ce0ce809b0045003e05880ab00d6143c0078055006604f4376403b840e0d72000c00100750126000804881130004044405d80020172050c00108f1024e00083de811b00041bc408b800204e2041c001018100ce000803280e30004275405f8002293a027c00101cd010e00080b8806f00042a940238002060a00fc00100760b8a009c4110816113a000c001059d003610b8a76800300dc009800d020600041f283e9030e007a006c023002600340be81730766010c08e8013001a15041f283e90a9a13ec0c387948087004c1d98001001a05f42a083e507d205cc2a683fb09f604840c382d08047004c01180ba806f004c00685410a9a13ea011c013001a15042a684fb0192008c01b850102e605f4021800d023a0064009800103020f941f48179030e1fa41dd80b5040a0334183857b103e179c1c0885709320f1201bc17302fa010c006811d002615041f283e90a9a13ec0c38848804705cc0be8043001a032408e8013000215042a6837b0126070c011803709f605cc0be8043001a0474009800107ca0fa427f818705f620a201bc013001a15041f283e90a9a13ec0c38070804700340be8173019204741f3862e802700340c0817d02e605e4260801307761fdc17887fa8027020c00984c10046042401b82f10f71008e2a6800d07d20f94009817302fa04840c382b502f20f9c0c88a5302a9004e0418023001a05cc0be812100be0f940bc83e714a605540c880b70025008e2a6800d056a020c0b9817d0242008c11b84e70992013a041c00d0a9a05f4011823700be15041128a6309ee03842f7404f830205f41f283e902e605e40c3823d077500de41481090f69004e0c0817d02e605e40094023886e017c22781b50982008c0278082804700340be83e90a9a0f9c01b891b0a6e08d42ac8447004e008c1c4405f8846017a041c429104a0c2c104404f809e0be417a883e80bf102c2128332803f20fc18682f3003e1e52027c79505e21e42023c207038d00ae495802107c500360158291008e109c00681b1009e06ca015c3b30056011e10e8046809f00a41a940478d360e42015c1b1001a0f9c1f581ad035629dc046401f87f620a2009c3bb0f2a04143de400d865615242a083e50026003437e82c500260f94195800d0dfa011c142801f0a020dec1f3874b07d61cf41f4874502fa05cc1ed81df0eae038c15085050e5a1c9c2ad812d0056198c18b87550996013c02f82630e320afc07785ad0b6216a42e185c705660e6c1ab83be80bf05f40b98120809f05f41f2854d0476091c02f402b85620f941f3874b0a0a0fac39e83e90e8a05f41ed854d01da00ac0c6804f0bca08ec122805f846a1c62027c5ad0b62170c2e38169072e0d641df404782e605e4023847103bd011e2a4854106b5007e00f801307ca0cac00683650df9007e00983e50656003437e83e70e9605f40b981790a9a0fac0ef80e302ae055439684a70716084426282190eaa08d438c824708021ff2006c203001a007c0d8838f14c6109c1d9401f8a821524006852b03be080c00f817302f2011c0aa8a630816)) (q (ReplayFast.packedGroup 6 0x12c02682ff060223c2032c0bf0721010e049804300ca0c0c18788c680cb010c4f6830511c10136468830d13f9012e50a89f1060e239201ac331033a02cc01a811e80870c2c17e8309119901061318074807f03fc04f8040802f22ec19c88b48013005c0398008802f07bc1bf8008801f24f447e81d512a10026004814f0245002634d80430126003c00484370b01003e021809300960024021807700e2294c01f8a31034e109c111820f002e155402f844f00ca10d4160800f00f20704464888511d60134452407992de24ec4b98969009b107c105403f810e00fc0d3804d13a603bc31b82970c550136026824080e322bc4d284fd05de113c21a89ac809b03440eb80ec80971a6c02580430125012e004808e807f00fc02581d711d207044b8404b917a07044b6403f90e60704482400980ee00fc164869b007e01dc025844b009a15b40218171146200241b882cd09aa13dc038822300f101365298089007f010c03b869b011a00fc026809900f2083c03d813d144d024e0cd809311ce0bfc4644093861a0c044f9404d807e023402180770d360134082845b0272075c196820f0bde08cc05c8230809b22bc52489b4807f023434d8001008605c403b803f08b6025c19a403f811a01dc0218a5109fa025434d804d007e083c049403f807e04da04aca51081200a400080610a6a073c21c85ee811b1a6c2138451086a0dc203cc079011a262c0e889d2811b075c0ea897e80f3242449981d31229010e34d808d012a01dc1fa8187008601e412e825b0bde248c24f820f0ca20e1204bc69b018e2944203809d012e06fa04ec09d040101e60468078813b038c1c8408d812a1b0434d808c8133078403640978722038c07281a301d1025603b84c509f21a6c0d38390812708cc2f7408d886a1452038c46108ca01c2044c2c900ed021e0738545025d020e030808680ff12d41fe84ae80ef028c03b407980f20c3c182869b134d01e6458869b060622aa021c043021101de34d8a4d035501d60128a310d36127401c800c80db07a400081ea801f06f4237800e80d7159c27a406988be046a005c00b029601a412f84e880d314fc3674067853e0a5437c4065873204ba024c27f0645003e024800e80bf103c204844e802b0a4c00a403380ee00ca02dc0f903f9012e225856d04ca0f3a007c00f0cb50126098863680870ec406e403d855e01ac1554035812e0264042402382421a1c14b868c803f0a343434015850e0a54342400f8da2092438b400d814a003422089df05e627ca006c5af05e215da005c2550016093c12b8658801700d4130825d0c75000600581e7001e013400080ad015e00f400a856d0bf6124c2a3847f09c21a6c53b8a510052072c00f831509ea0034106827d00860cb4092807f126a050c02f8023061a0c1c4f74015802a0004056869b026d008e5098301145d0056000800b015a005453b81e701e2294400780af080e008c021c69b007f0cb40e983ec804700a40068221023a15bc0118063013900f62a185510925008e01e80f705cd00560058001009a079c007803f002a00f453b80230b2609b2011c001002a002434d8011001602b402681e7001e00fc0ff85ef08d90056025800b000202bc05481e7001e00fc53b8a510052101c537842b05c60b342fd809d0202150c2b4806304da164407d8015010e02f402180c300f2089a000c00f001600042b684930902002c000856d092611fc23e85fb009a079c0078067095a13d41c1869b02d60cc42a88009011a06ac0dc820d062a09ec092832c8003003c024819d00460cc4286816b00010126024800b009a079c007803f0d36012c02d83c304da09bc10b820d043a040411c8175007a10bc13d84a3092615a409289171386276c4a8898f0bba275a02dc04b0092002c02681e7001e00fc03285ef087a08dc119817502da05ec198803d01f204642fb80b7004a128c00a820f042607dc20381f1092601b41738503024e15a416b831f0d26016c4eb40658d3626a44d982ff136d012e0f3800f03e6012c032809d05c50126005804d00d201242b6849308fa11fc25684f280d3008c0b5850d0662003c0ce80018166000404b80690786047a034c64701420c4a026c53d07ed0126007804d021a008c198800b03ce003c01f85fb009214f411b8239041a09ba026c04d00d2008c198800b03ce003c01f85fb0a7a012411b810104dd012602480230d360552026c049004605ac28683310016079c007803f001202340d781ab14de040413685ef009a09e407e40698092008c34d81e7001e00fc1718407035a04040aa40658012004452181ae8097101c207850b035d012634d800b03ce07cc0ad834d013a029c0e481c500461434007803f00ca04340d0819d0202012c2b6849b0926040c024404b86da09b404a853300ea012c2c54023801602dc203800f004a008a026c10b0111008e01c80ab016210341bb80550bf6027407b853d0a86008c034804d010627e2033c52700220e0a032c16b0166007c2078064801f002c088800f0016019a007c00f0016024c249854b023213ca007c12d0016079c04984930aa2151c2a583a9001d04b6005809309260c542fb40938016024c088c0ad00cd03f6107812c812715b42b485430a7614f41d4800b03ce003a044c90703a6242a007c69b0112003c033c69b06e9) (q (ReplayFast.packedGroup 6 0x126410b88c1040609cc02785990b2e15ec2f085cf053e01f201bc13f028a21dc014c029010500d61a18084803b00740a2805e804f00941068035042e227c0138a53008100d6002820d02fe00d4180830b132500d6106800502fe265c1828990804f083401280270d3600d2019c005004a05fc021402785a6021c4cc82d3060e021c451401f820e006401c4005804a08740138005003e1a6c468401f843a00140138217003e27c44e88a17077a075c497401f861a00dc0138005043a1a6c4fe40058d3601a40018005003200fc0198419004e007c10682030a42014402f899080a300141868032800b00fc0198419004e007c01b80250006085c10682030d3622d446384891142126405a8521064e0d4c1a488cb00c617d402f81d30bc2178c00283ed0bae0ffc09a403f8d3600cc013802513de0c344674033804e00dc019869b13f500ce0138037004a00cc34d88cc8067000c00c841d003e00dc10b820d040600cc4e689990a42017a019c00300321074013801f006e085c10682030066017c290869b138100ce185899a804f007c01b8327004a000c1068027125616fc2be85cf00c208340018027003e0c9c49585bf0afa173c012803311520c144ce40338066000c0138327125616e42eb85bb0ba600dc10e841b04061484259807f0806111423a40338006009c00f8327125616fc2be85cf004a085c106889f060a2632013c037043a0b4c012804a803f00dc012821d0d36012c00f823b0406086c10e820d042e000c01280370d3600cc028806f007e0c9c0138061914e0c044cc4027925616ec2e985bf0afa16dc2cb80b5093200ec0278027066e00ac03e89d9117e155c0c281070a3e11241ec8128803f080c10e820d042e000c012869b00660c9c03082ff1176239445188e30a4224ac24c801e80c31a6c183803280a3014417f830700e50146391830100ca2732024c521093212cc02485e0806700dc012821d009600dc012820d006a014403480030292009446580370066000c10e8037007e1484035892103a626140308a510812073c138840480d7052418689ea8093165c0244069806e014e01282170659014601b80250006085c0a2832c80930a3402740378d36294c0248427086a114402884ed0ada086c247834d02e201a401b4051809210d42c040498d3600941b8404190ce075c4544031883a10844e14027884202d424c83dc804b009434d83c900d600040af800c8037045c52840038436000c00d895912c21a6c17589548037086c001896100f22224185895c8023107425981e307dd003e23380490631000e10d821700061a6c4a4800f129e0f2443f83011295003e10d82170006003c008887f016e102400d80410631006e10d8003042e1a6c4a488fd07de086c001821704060874013800f041a250c0d48499013224dc218869b12920b1c20e85b70b760f842e9846900f9004634d83071291000e007821d0436009c20e820d0406075c290869b0132000c49c88ff128a03c45298a51093207744a984090632010444080310aea1632001c00f03ae087410d8027041a000c24c80108007003c10d81d7041a000c008c8f914a629444a3840906320104183887c8007000c183821d0436009c101800300360cfc0088a5312c9004610d81d700060c14480400383ae003c10d800300220f245298864802305c410d8887120602b40288a510082032a001c00f0132087410d80270a42075c101807510ca23d4012843100060044029400383520b1c20e84b30bc2179c1f081350b7a11ac00182d480eb003c10d8a5100c210240e7804105fe220a020c217015a01d4277400f8436085c007869b14a6023402081d312920bfc4a540418436085c0078a51080e00a43d7808f10f602b40288041010202b40698088811f086c10b869b127e003c52983070119003e00781d303ae23da046c94f03a6250201cc0b50932064a013c963004e255c18283030129009e013808f1116258c185895e804f0234445802712ce014c4af8039012502360468966812b222c047896681270bcc4ad408f8176255c4af82fd12c50236186895e811307bc036848303c9021601080cf0b4e2912038c071010a1be414386f2810b0a3c14b86ee80fb108425940418082246a035c05d03dd015626b806a80a7014c009805480eb04cc06a807480a30304028407b8a7a036203cc05d00ef00940af405f893202d4087405d802601d2027c20703e901360cc816b02a500d60438990806727ec18689ee8027004c056807a8027004c06d80330069004e03d80ad00f6013400980f5033a0aec02e800100da01dc04281bb036e023a026c69b0085004e03d80ad002500fe20d803f13fa10744fd403f882e10644ff401380260022011c1210045004e0448115033a01ec0b8805d010a02a406f80e1009e01e434d800100da0384135811500860dc4009805f09da13c4513804d007e01f41928348809b12ac089804c81131a6c0ce8311023e03cc021835106e1021e04388a705fe2282043c30d0602265203dc0350d3617dc08c856a803f10842944015802a007a019c19d023e065c019806c80f305c4095407781ea047a033c1d31121008e033802280e722ec0a28870800f081c003401585360054145868e80e30a4c145829d0e49007e00a801f0ddd01960a2892c809b0e1c03282e48097) (ReplayFast.packedGroup 5 0xc000800900021a6c0028042800707bc006800f00ba004c0038003000a1a6c198815900da09a4005809b09ae04ec01e400d801a003a005c013065a002c0088a77066208dc03d80710046016c0cc804d005a022a005c32d0026005400b800b08d9005e00a80c900aa005c0388099050100560098011802a001c1e1804d0022008a006c013002900061e4869b000201dc0064011850a004406b4017804604cc0384015800609ba008c0150a22008a007c05d0011001e0018a76800b28ec001c00502fe000c01281368007080c00180270022107400785210d36001c0248046800f080c0018027000e004420e800f0a42007c0198a53083a2474290801c8023087400880170d3627da00bc0170022003c0038005043a0c3c0bf89fd14a6075c49240178022087434d89fe8023001c10e830506022842007c21d042e003c34d89c5000e0c144ea400f8406085c0018027000e005c34d80310036004400789bc8023126400c80b506860fbc008802b010a16dc2dd851d0b2e174c01d804f066e0b1c1838045049a0164048401b8d36001c10b89c30602273a00bc217002e245c1de8217002e00940a88217002e294c48b4017842e000c00380170036041c52989148037080c10b8003000a009c05a8007002e107400c8025003610d4066857b0bce0cdc26e86c080370314213802f05b1005e34d8052801f001c0028217061605fc4df40078006009c05a8005004a085c106821d040608ec0bf80370036230c3c58789006222d400b81c5000e21ac0078029117204fc01c400780420b1c24c80b5068600441f7802b010a147428d85b70b7606140a085970ba600ec027833701d6128426685a10b4a167c2cd81690a7208b402b8459000d005e012800502fe085c00d88b5006e087446180030042080c0138499067e0b1c01887890f1602d40d4823b111e117400b892b005602142db85bb030a165c1f085d30076013c25980eb04ee09d428e803503aa053201ac4cf0b0e160c2cd8573086608b200bc037042e006c012800502fe005a00dc025043a000c0028027006e006c01a4039865e021201ac03503a6227201ac17f040612640338021067e074c44b401b806e00140bf8003004e02d4012821d0406006c468841f007221e40a280348073009410e800502fe294c025401b806e009c1018499083a148400d85e10965006e01b800502fe009c01280030b2e013c138801b0072075c43640398a420a340234037800a05fc01380250006085c10e88f31182233c01c889b006e011c29188ec8073087401288f3000600140bf88cf004e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14548 : (runProg 6 (evenMask 217) (s14548,get4 s14548 0) p14548).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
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
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h82 h84 h86 h88 h96 h104 h106 h108 h110 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u100 := (R u36 Z1818 36)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s14548 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z6476 u108 108),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1286 u81 81),(R (R Z7777 u104 104) u108 108),(R Z1286 u81 81),(R Z1286 u81 81)⟩,(R u49 Z2515 49),Z3883⟩,⟨⟨(R Z294 u86 86),Z6738,(R Z294 u86 86),(R Z294 u86 86)⟩,Z1497,(R u127 Z2840 127),(R Z5072 u84 84)⟩,⟨⟨(R u79 Z557 79),(R Z6896 u108 108),(R u79 Z557 79),(R u79 Z557 79)⟩,(R u36 Z1831 36),(R u63 Z3125 63),Z5558⟩,⟨⟨(R u79 Z755 79),Z7444,(R u79 Z755 79),(R u79 Z755 79)⟩,(R u106 Z2170 106),Z3437,Z5870⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6560,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u82 Z1331 82),(R u49 Z2549 49),Z4917⟩,⟨⟨(R u79 Z346 79),Z6808,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1532,(R u113 Z2947 113),Z5159⟩,⟨⟨(R Z614 u108 108),Z6998,(R Z614 u108 108),(R Z614 u108 108)⟩,Z1919,Z3195,(R Z5654 u96 96)⟩,⟨⟨(R u79 Z793 79),Z7643,(R u79 Z793 79),(R u79 Z793 79)⟩,(R Z2238 u108 108),Z3593,Z6072⟩⟩,⟨⟨⟨Z139,(R (R Z6640 u104 104) u110 110),Z139,Z139⟩,Z1398,Z2654,Z4975⟩,⟨⟨(R u65 Z447 65),(R Z6837 u118 118),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1629,(R u106 Z3005 106),(R (R Z5236 u84 84) u96 96)⟩,⟨⟨Z676,Z7079,Z676,Z676⟩,Z1942,(R u127 Z3251 127),Z5795⟩,⟨⟨Z978,Z7694,Z978,Z978⟩,Z2338,Z3661,Z6160⟩⟩,⟨⟨⟨(R u65 Z226 65),Z6708,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1414,(R u113 Z2739 113),Z5024⟩,⟨⟨(R u106 Z501 106),(R Z6866 u104 104),(R u106 Z501 106),(R u106 Z501 106)⟩,(R Z1813 u100 100),Z3086,(R Z5306 u84 84)⟩,⟨⟨(R u15 Z727 15),(R (R Z7165 u108 108) u118 118),(R u15 Z727 15),(R u15 Z727 15)⟩,Z2032,(R u63 Z3272 63),Z5825⟩,⟨⟨(R u88 Z1156 88),Z7738,(R u88 Z1156 88),(R u88 Z1156 88)⟩,(R u63 (R u15 Z2420 15) 63),Z3842,Z6340⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6492,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1301,(R Z7794 u118 118),Z1301,Z1301⟩,(R u113 Z2526 113),Z4704⟩,⟨⟨(R Z299 u86 86),(R Z6746 u118 118),(R Z299 u86 86),(R Z299 u86 86)⟩,Z1503,Z2871,Z5106⟩,⟨⟨Z581,(R Z6941 u108 108),Z581,Z581⟩,(R u36 Z1835 36),(R u63 Z3140 63),Z5579⟩,⟨⟨(R u15 Z761 15),(R Z7471 u104 104),(R u15 Z761 15),(R u15 Z761 15)⟩,(R (R (R u106 Z2184 106) u108 108) u110 110),Z3456,Z5985⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z6584 u108 108),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,Z1341,(R u113 Z2575 113),(R Z4924 u84 84)⟩,⟨⟨(R u88 Z382 88),(R Z6816 u118 118),(R u88 Z382 88),(R u88 Z382 88)⟩,(R (R Z1547 u86 86) u96 96),Z2965,Z5163⟩,⟨⟨(R u15 Z621 15),(R Z7012 u110 110),(R u15 Z621 15),(R u15 Z621 15)⟩,Z1925,Z3203,Z5679⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z7650 u118 118),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R u36 Z2250 36),Z3614,Z6092⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z6656 u108 108),(R u36 Z160 36),(R u36 Z160 36)⟩,Z1402,(R u36 Z2667 36),Z4986⟩,⟨⟨Z459,(R Z6843 u108 108),Z459,Z459⟩,(R u49 (R u1 Z1678 1) 49),(R u106 Z3010 106),(R Z5246 u84 84)⟩,⟨⟨Z690,Z7118,Z690,Z690⟩,(R (R (R Z1971 u104 104) u110 110) u118 118),(R u127 Z3255 127),Z5806⟩,⟨⟨(R (R Z1070 u81 81) u86 86),Z7702,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,Z2350,Z3756,Z6256⟩⟩,⟨⟨⟨(R u65 Z238 65),Z6719,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1441 u84 84) u96 96),(R u22 Z2762 22),Z5032⟩,⟨⟨Z512,(R (R Z6876 u108 108) u118 118),Z512,Z512⟩,(R u36 Z1819 36),Z3096,Z5477⟩,⟨⟨(R u15 Z741 15),(R Z7327 u108 108),(R u15 Z741 15),(R u15 Z741 15)⟩,Z2039,(R u127 Z3292 127),Z5833⟩,⟨⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R Z7749 u104 104) u108 108),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,(R u127 (R u79 Z2446 79) 127),Z3854,(R Z6432 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6520 u110 110),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1321,(R (R Z7826 u104 104) u108 108),Z1321,Z1321⟩,(R u113 Z2531 113),(R Z4776 u84 84)⟩,⟨⟨(R u15 Z308 15),Z6783,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1510,(R u88 Z2903 88),Z5129⟩,⟨⟨Z590,(R Z6977 u108 108),Z590,Z590⟩,Z1871,(R u127 Z3154 127),Z5586⟩,⟨⟨(R u15 Z766 15),(R Z7590 u104 104),(R u15 Z766 15),(R u15 Z766 15)⟩,(R (R (R u106 Z2188 106) u108 108) u110 110),Z3531,(R Z6004 u104 104)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6600,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1388,(R u49 Z2598 49),(R Z4933 u84 84)⟩,⟨⟨(R u88 Z396 88),Z6826,(R u88 Z396 88),(R u88 Z396 88)⟩,(R u63 (R u15 Z1563 15) 63),(R Z2989 u42 42),Z5179⟩,⟨⟨(R u79 Z646 79),(R Z7028 u108 108),(R u79 Z646 79),(R u79 Z646 79)⟩,Z1931,(R (R Z3227 u110 110) u118 118),(R Z5724 u96 96)⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u84 84),(R Z7670 u104 104),(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,(R u36 Z2260 36),Z3618,Z6128⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z6676 u108 108) u110 110),(R Z188 u84 84),(R Z188 u84 84)⟩,Z1406,(R (R Z2697 u84 84) u100 100),Z5000⟩,⟨⟨Z488,Z6847,Z488,Z488⟩,(R u113 (R u65 Z1705 65) 113),(R u127 Z3045 127),(R (R Z5267 u84 84) u96 96)⟩,⟨⟨Z714,(R Z7126 u118 118),Z714,Z714⟩,(R (R Z1975 u110 110) u118 118),(R u127 Z3261 127),Z5810⟩,⟨⟨(R u22 Z1084 22),(R Z7717 u104 104),(R u22 Z1084 22),(R u22 Z1084 22)⟩,Z2358,Z3764,(R Z6280 u110 110)⟩⟩,⟨⟨⟨(R u22 Z261 22),(R Z6724 u104 104),(R u22 Z261 22),(R u22 Z261 22)⟩,Z1447,(R u22 Z2769 22),Z5045⟩,⟨⟨(R u79 Z539 79),Z6882,(R u79 Z539 79),(R u79 Z539 79)⟩,(R u36 Z1823 36),Z3112,Z5530⟩,⟨⟨(R u79 Z745 79),(R (R Z7390 u108 108) u118 118),(R u79 Z745 79),(R u79 Z745 79)⟩,Z2045,(R Z3316 u96 96),Z5855⟩,⟨⟨Z1235,(R Z7753 u104 104),Z1235,Z1235⟩,Z2477,Z3863,Z6448⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6536,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1327,(R (R Z7846 u108 108) u118 118),Z1327,Z1327⟩,(R u49 Z2543 49),(R Z4904 u84 84)⟩,⟨⟨(R u79 Z331 79),Z6790,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1516,(R u49 Z2921 49),(R Z5144 u96 96)⟩,⟨⟨Z605,Z6992,Z605,Z605⟩,Z1896,Z3175,Z5621⟩,⟨⟨(R u79 Z786 79),(R Z7615 u104 104),(R u79 Z786 79),(R u79 Z786 79)⟩,Z2212,Z3560,Z6020⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z6624 u118 118),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1393,(R u113 Z2632 113),Z4966⟩,⟨⟨(R u65 Z434 65),Z6831,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u127 (R u79 Z1595 79) 127),Z2995,(R Z5213 u84 84)⟩,⟨⟨(R u79 Z657 79),Z7058,(R u79 Z657 79),(R u79 Z657 79)⟩,Z1936,(R u63 Z3247 63),(R Z5751 u96 96)⟩,⟨⟨Z940,(R Z7687 u118 118),Z940,Z940⟩,Z2301,Z3635,(R Z6144 u104 104)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z6692 u110 110),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1410,(R u49 Z2701 49),(R Z5010 u96 96)⟩,⟨⟨Z497,(R Z6854 u118 118),Z497,Z497⟩,(R Z1761 u100 100),(R u127 Z3062 127),(R Z5281 u84 84)⟩,⟨⟨(R Z721 u110 110),(R Z7143 u118 118),(R Z721 u110 110),(R Z721 u110 110)⟩,Z1990,(R u63 Z3267 63),Z5815⟩,⟨⟨(R (R u22 Z1100 22) u24 24),(R Z7730 u118 118),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,Z2368,Z3823,Z6312⟩⟩,⟨⟨⟨Z277,Z6730,Z277,Z277⟩,Z1471,(R u63 Z2815 63),Z5052⟩,⟨⟨(R u79 Z550 79),Z6888,(R u79 Z550 79),(R u79 Z550 79)⟩,(R u36 Z1827 36),(R Z3121 u108 108),(R Z5541 u96 96)⟩,⟨⟨(R u79 Z750 79),(R Z7427 u104 104),(R u79 Z750 79),(R u79 Z750 79)⟩,Z2050,Z3397,Z5864⟩,⟨⟨Z1264,(R (R Z7764 u110 110) u118 118),Z1264,Z1264⟩,(R (R (R Z2502 u104 104) u108 108) u110 110),Z3875,Z6464⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6480 u110 110),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1288,(R Z7779 u104 104),Z1288,Z1288⟩,(R u49 Z2518 49),Z4413⟩,⟨⟨(R Z296 u86 86),(R Z6741 u104 104),(R Z296 u86 86),(R Z296 u86 86)⟩,Z1499,(R u127 Z2841 127),Z5093⟩,⟨⟨Z565,Z6898,Z565,Z565⟩,(R u36 Z1832 36),(R u63 Z3126 63),Z5564⟩,⟨⟨(R u79 Z757 79),(R Z7446 u104 104),(R u79 Z757 79),(R u79 Z757 79)⟩,(R u106 Z2171 106),Z3451,Z5871⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6568,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u82 Z1332 82),(R u113 Z2569 113),Z4919⟩,⟨⟨(R Z377 u24 24),(R Z6811 u104 104),(R Z377 u24 24),(R Z377 u24 24)⟩,Z1533,(R u113 Z2952 113),Z5160⟩,⟨⟨(R Z615 u108 108),(R Z6999 u118 118),(R Z615 u108 108),(R Z615 u108 108)⟩,Z1922,Z3196,(R Z5661 u96 96)⟩,⟨⟨(R Z810 u96 96),(R Z7645 u104 104),(R Z810 u96 96),(R Z810 u96 96)⟩,(R u36 Z2247 36),Z3594,(R Z6076 u104 104)⟩⟩,⟨⟨⟨Z141,(R Z6644 u104 104),Z141,Z141⟩,Z1399,Z2662,Z4977⟩,⟨⟨(R u65 Z449 65),Z6838,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1630 u24 24),Z3006,(R Z5238 u84 84)⟩,⟨⟨Z678,Z7096,Z678,Z678⟩,Z1943,(R u127 Z3252 127),Z5802⟩,⟨⟨Z980,(R Z7695 u118 118),Z980,Z980⟩,(R Z2342 u110 110),Z3719,(R Z6164 u118 118)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z6712 u118 118),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1423,(R u113 Z2743 113),Z5025⟩,⟨⟨(R u106 Z504 106),(R (R Z6867 u104 104) u118 118),(R u106 Z504 106),(R u106 Z504 106)⟩,(R Z1814 u100 100),Z3087,(R Z5308 u84 84)⟩,⟨⟨(R u15 Z728 15),(R Z7166 u108 108),(R u15 Z728 15),(R u15 Z728 15)⟩,(R u36 Z2035 36),(R u63 Z3273 63),Z5826⟩,⟨⟨(R u88 Z1158 88),(R Z7739 u118 118),(R u88 Z1158 88),(R u88 Z1158 88)⟩,(R u63 (R u15 Z2421 15) 63),Z3845,Z6348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6504,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1304,(R (R Z7813 u110 110) u118 118),Z1304,Z1304⟩,(R u113 Z2527 113),Z4750⟩,⟨⟨Z300,Z6747,Z300,Z300⟩,(R u22 Z1505 22),(R Z2881 u24 24),Z5113⟩,⟨⟨Z585,Z6971,Z585,Z585⟩,(R u36 Z1836 36),(R u127 Z3151 127),Z5580⟩,⟨⟨(R u15 Z762 15),(R (R Z7481 u108 108) u118 118),(R u15 Z762 15),(R u15 Z762 15)⟩,(R (R (R u106 Z2185 106) u108 108) u110 110),Z3465,Z5987⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6588 u110 110),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1343,(R u113 (R u82 Z2576 82) 113),(R (R Z4926 u84 84) u96 96)⟩,⟨⟨(R u88 Z385 88),Z6819,(R u88 Z385 88),(R u88 Z385 88)⟩,(R (R Z1548 u86 86) u96 96),Z2978,Z5164⟩,⟨⟨(R u15 Z622 15),(R Z7014 u118 118),(R u15 Z622 15),(R u15 Z622 15)⟩,Z1926,(R (R Z3224 u110 110) u118 118),(R Z5720 u96 96)⟩,⟨⟨(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R Z7653 u104 104),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86)⟩,(R u36 Z2251 36),Z3615,(R Z6096 u118 118)⟩⟩,⟨⟨⟨(R u36 Z161 36),Z6664,(R u36 Z161 36),(R u36 Z161 36)⟩,Z1403,Z2678,Z4987⟩,⟨⟨Z460,(R Z6844 u110 110),Z460,Z460⟩,(R u113 (R u65 Z1695 65) 113),(R u63 Z3024 63),(R (R Z5259 u84 84) u96 96)⟩,⟨⟨Z692,(R Z7121 u104 104),Z692,Z692⟩,(R (R Z1972 u104 104) u110 110),(R u127 Z3257 127),Z5807⟩,⟨⟨(R (R Z1071 u81 81) u86 86),(R (R Z7714 u104 104) u110 110),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,Z2351,Z3760,Z6260⟩⟩,⟨⟨⟨(R u65 Z239 65),Z6720,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1442 u84 84) u96 96),(R u22 Z2763 22),Z5034⟩,⟨⟨(R u15 Z518 15),(R Z6877 u108 108),(R u15 Z518 15),(R u15 Z518 15)⟩,(R u36 Z1820 36),Z3099,(R Z5510 u96 96)⟩,⟨⟨(R u79 Z742 79),(R Z7336 u104 104),(R u79 Z742 79),(R u79 Z742 79)⟩,(R u36 Z2041 36),(R u127 Z3293 127),Z5837⟩,⟨⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R Z7750 u104 104) u110 110),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,(R u127 (R u79 Z2447 79) 127),Z3858,(R Z6436 u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6524,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u82 Z1322 82),(R (R Z7830 u104 104) u118 118),(R u82 Z1322 82),(R u82 Z1322 82)⟩,(R u113 Z2534 113),Z4824⟩,⟨⟨(R u15 Z309 15),Z6784,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u22 Z1511 22),(R (R Z2906 u104 104) u118 118),Z5136⟩,⟨⟨Z591,(R Z6985 u104 104),Z591,Z591⟩,Z1873,(R u127 Z3163 127),(R Z5599 u96 96)⟩,⟨⟨(R u15 Z767 15),(R Z7592 u108 108),(R u15 Z767 15),(R u15 Z767 15)⟩,Z2189,Z3536,Z6008⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6604 u104 104),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1389,(R u49 Z2607 49),(R Z4934 u84 84)⟩,⟨⟨(R Z401 u104 104),(R Z6827 u118 118),(R Z401 u104 104),(R Z401 u104 104)⟩,(R u63 (R u15 Z1569 15) 63),(R Z2990 u42 42),Z5186⟩,⟨⟨(R u79 Z647 79),(R (R Z7029 u108 108) u118 118),(R u79 Z647 79),(R u79 Z647 79)⟩,Z1932,(R (R Z3228 u110 110) u118 118),(R Z5746 u96 96)⟩,⟨⟨(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R Z7671 u104 104) u118 118),(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,Z2261,Z3619,Z6132⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z6680 u108 108),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,Z1407,(R (R Z2698 u84 84) u100 100),(R Z5003 u96 96)⟩,⟨⟨(R u106 Z489 106),(R Z6849 u104 104),(R u106 Z489 106),(R u106 Z489 106)⟩,Z1712,(R u127 Z3049 127),(R Z5277 u84 84)⟩,⟨⟨Z718,Z7134,Z718,Z718⟩,(R (R (R Z1976 u104 104) u110 110) u118 118),(R u127 Z3263 127),Z5811⟩,⟨⟨(R u22 Z1085 22),(R (R Z7725 u108 108) u118 118),(R u22 Z1085 22),(R u22 Z1085 22)⟩,Z2362,Z3765,(R Z6288 u118 118)⟩⟩,⟨⟨⟨(R u22 Z263 22),(R Z6726 u108 108),(R u22 Z263 22),(R u22 Z263 22)⟩,Z1452,(R u22 Z2773 22),Z5047⟩,⟨⟨(R u79 Z543 79),(R Z6883 u118 118),(R u79 Z543 79),(R u79 Z543 79)⟩,(R u36 Z1824 36),(R Z3118 u108 108),Z5531⟩,⟨⟨(R u79 Z746 79),(R Z7391 u108 108),(R u79 Z746 79),(R u79 Z746 79)⟩,(R u36 Z2047 36),Z3317,Z5857⟩,⟨⟨Z1259,(R Z7760 u108 108),Z1259,Z1259⟩,Z2478,Z3864,Z6452⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6540,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u82 Z1328 82),(R (R Z7848 u108 108) u118 118),(R u82 Z1328 82),(R u82 Z1328 82)⟩,(R u49 Z2544 49),(R Z4910 u96 96)⟩,⟨⟨(R u79 Z334 79),(R Z6791 u118 118),(R u79 Z334 79),(R u79 Z334 79)⟩,(R u22 Z1517 22),(R u113 Z2940 113),(R Z5146 u96 96)⟩,⟨⟨Z608,Z6993,Z608,Z608⟩,Z1899,Z3182,Z5623⟩,⟨⟨(R u79 Z788 79),(R Z7624 u108 108),(R u79 Z788 79),(R u79 Z788 79)⟩,Z2215,Z3575,Z6040⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6628,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1394,(R u113 Z2634 113),(R Z4968 u96 96)⟩,⟨⟨(R u65 Z437 65),(R Z6832 u104 104),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u127 (R u79 Z1598 79) 127),(R u106 Z2997 106),(R (R Z5224 u84 84) u96 96)⟩,⟨⟨(R u79 Z659 79),(R Z7063 u108 108),(R u79 Z659 79),(R u79 Z659 79)⟩,Z1938,(R u127 Z3248 127),Z5791⟩,⟨⟨Z960,Z7688,Z960,Z960⟩,Z2314,Z3637,Z6148⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z6696 u110 110) u118 118),(R u1 Z201 1),(R u1 Z201 1)⟩,Z1411,(R u49 Z2706 49),(R Z5011 u96 96)⟩,⟨⟨(R u106 Z498 106),(R Z6856 u104 104),(R u106 Z498 106),(R u106 Z498 106)⟩,Z1782,(R u127 Z3063 127),(R Z5283 u84 84)⟩,⟨⟨(R Z722 u110 110),Z7144,(R Z722 u110 110),(R Z722 u110 110)⟩,(R Z2027 u104 104),(R u63 Z3268 63),Z5816⟩,⟨⟨(R (R u22 (R Z1102 u18 18) 22) u24 24),(R Z7732 u118 118),(R (R u22 (R Z1102 u18 18) 22) u24 24),(R (R u22 (R Z1102 u18 18) 22) u24 24)⟩,Z2401,Z3829,(R Z6324 u104 104)⟩⟩,⟨⟨⟨Z284,Z6733,Z284,Z284⟩,Z1494,(R u63 Z2826 63),Z5053⟩,⟨⟨(R u79 Z551 79),Z6889,(R u79 Z551 79),(R u79 Z551 79)⟩,(R u36 Z1828 36),(R Z3122 u108 108),Z5554⟩,⟨⟨(R u79 Z751 79),(R Z7432 u118 118),(R u79 Z751 79),(R u79 Z751 79)⟩,Z2083,Z3418,Z5865⟩,⟨⟨Z1267,(R Z7766 u118 118),Z1267,Z1267⟩,(R (R Z2505 u104 104) u108 108),Z3880,(R Z6468 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6484,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1291,(R Z7788 u108 108),Z1291,Z1291⟩,(R u49 Z2524 49),Z4415⟩,⟨⟨(R Z297 u86 86),(R Z6743 u108 108),(R Z297 u86 86),(R Z297 u86 86)⟩,Z1500,(R u127 Z2852 127),Z5103⟩,⟨⟨Z579,(R Z6927 u108 108),Z579,Z579⟩,(R u36 Z1833 36),(R u63 Z3127 63),Z5575⟩,⟨⟨(R u15 Z759 15),Z7450,(R u15 Z759 15),(R u15 Z759 15)⟩,(R u106 Z2182 106),Z3452,Z5960⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z6576 u104 104),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,(R u82 Z1334 82),(R u113 Z2570 113),Z4920⟩,⟨⟨(R Z378 u24 24),(R Z6813 u108 108),(R Z378 u24 24),(R Z378 u24 24)⟩,Z1536,(R u113 Z2955 113),Z5161⟩,⟨⟨(R Z617 u108 108),Z7000,(R Z617 u108 108),(R Z617 u108 108)⟩,Z1923,Z3197,(R Z5662 u96 96)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z7647 u108 108),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,Z2248,Z3595,Z6080⟩⟩,⟨⟨⟨(R u36 Z150 36),(R (R Z6648 u104 104) u118 118),(R u36 Z150 36),(R u36 Z150 36)⟩,Z1400,(R u36 Z2664 36),Z4978⟩,⟨⟨(R u65 Z450 65),Z6839,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1631 u24 24),(R u106 Z3007 106),(R Z5244 u84 84)⟩,⟨⟨Z688,Z7097,Z688,Z688⟩,Z1944,(R u127 Z3253 127),Z5803⟩,⟨⟨Z1023,Z7696,Z1023,Z1023⟩,(R Z2344 u110 110),Z3722,Z6244⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6713,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1430,(R u113 Z2744 113),Z5027⟩,⟨⟨(R u106 Z505 106),(R Z6868 u104 104),(R u106 Z505 106),(R u106 Z505 106)⟩,(R Z1815 u100 100),Z3091,Z5429⟩,⟨⟨(R u15 Z729 15),(R Z7167 u110 110),(R u15 Z729 15),(R u15 Z729 15)⟩,(R u36 Z2036 36),(R u63 Z3274 63),Z5830⟩,⟨⟨Z1181,(R Z7744 u110 110),Z1181,Z1181⟩,(R u127 (R u79 Z2437 79) 127),Z3847,Z6412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6508 u104 104),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u82 Z1316 82),(R (R Z7824 u104 104) u108 108),(R u82 Z1316 82),(R u82 Z1316 82)⟩,(R u113 Z2528 113),Z4759⟩,⟨⟨(R u15 Z302 15),Z6781,(R u15 Z302 15),(R u15 Z302 15)⟩,(R u22 Z1508 22),(R Z2884 u24 24),Z5114⟩,⟨⟨Z586,Z6972,Z586,Z586⟩,(R u36 Z1837 36),(R u127 Z3152 127),Z5582⟩,⟨⟨(R u15 Z764 15),(R Z7583 u108 108),(R u15 Z764 15),(R u15 Z764 15)⟩,(R (R u106 Z2186 106) u108 108),Z3503,Z5992⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z6592,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,Z1366,(R u113 (R u82 Z2577 82) 113),(R Z4928 u84 84)⟩,⟨⟨(R u88 Z391 88),(R Z6822 u104 104),(R u88 Z391 88),(R u88 Z391 88)⟩,(R (R Z1550 u86 86) u96 96),(R Z2986 u42 42),Z5170⟩,⟨⟨(R u15 Z634 15),(R Z7019 u104 104),(R u15 Z634 15),(R u15 Z634 15)⟩,Z1929,(R Z3225 u118 118),(R Z5721 u96 96)⟩,⟨⟨(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R Z7655 u108 108),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86)⟩,Z2252,Z3616,Z6100⟩⟩,⟨⟨⟨Z172,(R Z6668 u118 118),Z172,Z172⟩,Z1404,Z2684,Z4989⟩,⟨⟨(R Z483 u42 42),Z6845,(R Z483 u42 42),(R Z483 u42 42)⟩,(R u113 (R u65 Z1701 65) 113),(R u63 Z3025 63),(R (R Z5265 u84 84) u96 96)⟩,⟨⟨Z695,(R Z7123 u108 108),Z695,Z695⟩,(R (R Z1973 u104 104) u118 118),(R u127 Z3258 127),Z5808⟩,⟨⟨(R (R Z1072 u81 81) u86 86),(R Z7715 u104 104),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,Z2352,Z3762,Z6272⟩⟩,⟨⟨⟨Z244,Z6721,Z244,Z244⟩,(R (R Z1445 u84 84) u96 96),Z2767,Z5035⟩,⟨⟨(R u15 Z519 15),(R (R Z6879 u110 110) u118 118),(R u15 Z519 15),(R u15 Z519 15)⟩,(R u36 Z1821 36),Z3106,Z5519⟩,⟨⟨(R u79 Z743 79),(R Z7348 u108 108),(R u79 Z743 79),(R u79 Z743 79)⟩,(R u36 Z2042 36),(R u127 Z3295 127),Z5853⟩,⟨⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z7751 u104 104),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,Z2454,Z3860,Z6440⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z6528 u118 118),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u82 Z1323 82),(R Z7831 u104 104),(R u82 Z1323 82),(R u82 Z1323 82)⟩,(R u113 (R Z2540 u81 81) 113),Z4871⟩,⟨⟨(R u15 Z320 15),(R Z6786 u104 104),(R u15 Z320 15),(R u15 Z320 15)⟩,(R u22 Z1514 22),Z2912,Z5137⟩,⟨⟨Z594,(R Z6987 u108 108),Z594,Z594⟩,Z1885,(R u127 Z3165 127),(R Z5606 u96 96)⟩,⟨⟨(R u15 Z768 15),Z7594,(R u15 Z768 15),(R u15 Z768 15)⟩,Z2191,Z3538,(R Z6012 u108 108)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6612 u108 108),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1390,(R u113 Z2623 113),(R Z4935 u84 84)⟩,⟨⟨(R u1 Z414 1),Z6829,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u63 (R u15 Z1572 15) 63),(R Z2991 u42 42),Z5188⟩,⟨⟨(R u79 Z648 79),(R (R Z7032 u110 110) u118 118),(R u79 Z648 79),(R u79 Z648 79)⟩,Z1933,(R (R Z3229 u110 110) u118 118),(R Z5748 u96 96)⟩,⟨⟨Z917,(R Z7679 u108 108),Z917,Z917⟩,(R u36 Z2262 36),Z3620,Z6136⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z6684 u108 108) u118 118),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,Z1408,(R (R Z2699 u84 84) u100 100),(R Z5007 u96 96)⟩,⟨⟨Z491,(R Z6851 u108 108),Z491,Z491⟩,(R Z1737 u42 42),(R u127 Z3050 127),(R Z5279 u84 84)⟩,⟨⟨(R Z719 u110 110),(R Z7135 u118 118),(R Z719 u110 110),(R Z719 u110 110)⟩,Z1978,Z3264,Z5812⟩,⟨⟨(R u22 Z1086 22),(R Z7726 u108 108),(R u22 Z1086 22),(R u22 Z1086 22)⟩,Z2363,Z3771,Z6292⟩⟩,⟨⟨⟨(R u22 Z267 22),Z6728,(R u22 Z267 22),(R u22 Z267 22)⟩,Z1464,Z2774,Z5049⟩,⟨⟨(R u79 Z544 79),Z6885,(R u79 Z544 79),(R u79 Z544 79)⟩,(R u36 Z1825 36),Z3119,(R Z5533 u96 96)⟩,⟨⟨(R u79 Z747 79),Z7423,(R u79 Z747 79),(R u79 Z747 79)⟩,(R u36 Z2048 36),Z3324,Z5858⟩,⟨⟨Z1260,(R (R Z7761 u108 108) u118 118),Z1260,Z1260⟩,Z2479,Z3866,Z6456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z6548,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u82 Z1329 82),(R Z7852 u118 118),(R u82 Z1329 82),(R u82 Z1329 82)⟩,(R u49 Z2546 49),Z4912⟩,⟨⟨(R u79 Z335 79),Z6792,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u22 Z1518 22),(R u113 Z2943 113),(R Z5147 u96 96)⟩,⟨⟨Z612,(R Z6996 u108 108),Z612,Z612⟩,Z1901,Z3188,Z5645⟩,⟨⟨(R u79 Z789 79),(R (R Z7625 u108 108) u118 118),(R u79 Z789 79),(R u79 Z789 79)⟩,Z2229,Z3589,Z6056⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z6632 u104 104),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1395,(R u113 Z2636 113),Z4970⟩,⟨⟨(R u65 Z440 65),(R Z6834 u108 108),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u127 (R u79 Z1599 79) 127),(R u106 Z3003 106),(R Z5226 u84 84)⟩,⟨⟨(R u79 Z660 79),Z7071,(R u79 Z660 79),(R u79 Z660 79)⟩,Z1939,(R u127 Z3249 127),Z5792⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R Z7690 u104 104),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,Z2319,Z3639,(R Z6152 u108 108)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z6700 u110 110),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1412,(R u49 Z2707 49),Z5021⟩,⟨⟨Z499,(R Z6861 u118 118),Z499,Z499⟩,Z1809,Z3071,(R Z5284 u84 84)⟩,⟨⟨(R Z723 u110 110),(R (R Z7156 u104 104) u118 118),(R Z723 u110 110),(R Z723 u110 110)⟩,(R Z2028 u104 104),(R u63 Z3270 63),Z5823⟩,⟨⟨Z1129,(R Z7734 u104 104),Z1129,Z1129⟩,(R u63 (R u15 Z2411 15) 63),Z3830,(R Z6332 u108 108)⟩⟩,⟨⟨⟨Z286,Z6735,Z286,Z286⟩,Z1495,(R u127 Z2834 127),Z5056⟩,⟨⟨(R u79 Z555 79),Z6890,(R u79 Z555 79),(R u79 Z555 79)⟩,(R u36 Z1829 36),(R Z3123 u108 108),Z5555⟩,⟨⟨(R u79 Z753 79),(R Z7437 u104 104),(R u79 Z753 79),(R u79 Z753 79)⟩,(R u106 Z2110 106),Z3420,Z5868⟩,⟨⟨Z1273,Z7767,Z1273,Z1273⟩,(R u49 Z2511 49),Z3881,Z6472⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z6488 u118 118),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1298,(R (R Z7789 u108 108) u118 118),Z1298,Z1298⟩,(R u113 Z2525 113),Z4416⟩,⟨⟨(R Z298 u86 86),Z6745,(R Z298 u86 86),(R Z298 u86 86)⟩,(R u22 Z1502 22),Z2859,(R Z5104 u96 96)⟩,⟨⟨Z580,Z6934,Z580,Z580⟩,(R u36 Z1834 36),(R u63 Z3128 63),Z5577⟩,⟨⟨(R u15 Z760 15),Z7458,(R u15 Z760 15),(R u15 Z760 15)⟩,(R (R (R u106 Z2183 106) u108 108) u110 110),Z3454,Z5968⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6580,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1337,(R u113 (R u82 Z2571 82) 113),(R Z4923 u84 84)⟩,⟨⟨(R Z379 u24 24),Z6815,(R Z379 u24 24),(R Z379 u24 24)⟩,Z1545,(R u113 Z2958 113),Z5162⟩,⟨⟨Z618,Z7006,Z618,Z618⟩,Z1924,Z3201,Z5676⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z7649,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,Z2249,Z3613,(R Z6088 u110 110)⟩⟩,⟨⟨⟨Z155,(R Z6652 u104 104),Z155,Z155⟩,Z1401,(R u36 Z2666 36),(R Z4980 u96 96)⟩,⟨⟨(R u65 Z452 65),(R Z6841 u104 104),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u49 (R u1 Z1669 1) 49),(R u106 Z3008 106),(R Z5245 u84 84)⟩,⟨⟨Z689,Z7104,Z689,Z689⟩,Z1957,(R u127 Z3254 127),Z5805⟩,⟨⟨(R u22 Z1025 22),(R Z7698 u104 104),(R u22 Z1025 22),(R u22 Z1025 22)⟩,(R Z2345 u110 110),Z3739,Z6248⟩⟩,⟨⟨⟨(R u65 Z237 65),Z6718,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1436,(R u113 Z2745 113),Z5028⟩,⟨⟨Z506,(R Z6875 u108 108),Z506,Z506⟩,Z1817,Z3094,Z5476⟩,⟨⟨(R u15 Z732 15),Z7171,(R u15 Z732 15),(R u15 Z732 15)⟩,Z2038,(R u127 Z3291 127),Z5832⟩,⟨⟨(R u88 Z1218 88),(R Z7746 u118 118),(R u88 Z1218 88),(R u88 Z1218 88)⟩,(R u127 (R u79 Z2443 79) 127),Z3848,Z6416⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6512,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u82 Z1319 82),(R (R (R Z7825 u104 104) u108 108) u118 118),(R u82 Z1319 82),(R u82 Z1319 82)⟩,(R u113 Z2530 113),(R Z4775 u84 84)⟩,⟨⟨(R u15 Z305 15),Z6782,(R u15 Z305 15),(R u15 Z305 15)⟩,(R u22 Z1509 22),(R u88 Z2892 88),(R Z5127 u96 96)⟩,⟨⟨Z588,(R Z6975 u104 104),Z588,Z588⟩,(R u36 Z1838 36),(R u127 Z3153 127),Z5584⟩,⟨⟨(R u15 Z765 15),(R Z7586 u118 118),(R u15 Z765 15),(R u15 Z765 15)⟩,(R (R u106 Z2187 106) u110 110),Z3528,Z5996⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z6596 u118 118),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,Z1369,(R u49 Z2597 49),(R Z4932 u84 84)⟩,⟨⟨(R u88 Z393 88),(R Z6824 u108 108),(R u88 Z393 88),(R u88 Z393 88)⟩,(R (R Z1552 u86 86) u96 96),(R Z2988 u42 42),Z5178⟩,⟨⟨(R u79 Z645 79),(R Z7021 u104 104),(R u79 Z645 79),(R u79 Z645 79)⟩,Z1930,(R Z3226 u110 110),(R Z5723 u96 96)⟩,⟨⟨(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R (R Z7668 u104 104) u108 108),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86)⟩,(R u36 Z2259 36),Z3617,Z6110⟩⟩,⟨⟨⟨Z178,Z6672,Z178,Z178⟩,Z1405,(R (R Z2696 u84 84) u100 100),Z4990⟩,⟨⟨(R Z484 u42 42),(R Z6846 u118 118),(R Z484 u42 42),(R Z484 u42 42)⟩,(R u113 (R u65 Z1704 65) 113),(R u63 Z3036 63),(R (R Z5266 u84 84) u96 96)⟩,⟨⟨Z705,Z7125,Z705,Z705⟩,(R (R (R Z1974 u104 104) u110 110) u118 118),(R u127 Z3260 127),Z5809⟩,⟨⟨(R (R Z1074 u81 81) u86 86),(R (R Z7716 u104 104) u118 118),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,Z2356,Z3763,(R Z6276 u108 108)⟩⟩,⟨⟨⟨Z247,Z6722,Z247,Z247⟩,(R (R Z1446 u84 84) u96 96),(R u22 Z2768 22),Z5043⟩,⟨⟨(R u15 Z531 15),(R Z6881 u118 118),(R u15 Z531 15),(R u15 Z531 15)⟩,(R u36 Z1822 36),Z3108,(R Z5521 u96 96)⟩,⟨⟨(R u79 Z744 79),(R Z7357 u108 108),(R u79 Z744 79),(R u79 Z744 79)⟩,Z2044,(R u127 Z3298 127),Z5854⟩,⟨⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R Z7752 u104 104) u118 118),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,Z2465,Z3861,(R Z6444 u118 118)⟩⟩⟩,⟨⟨⟨⟨Z35,Z6532,Z35,Z35⟩,⟨(R u82 Z1325 82),(R (R Z7832 u104 104) u118 118),(R u82 Z1325 82),(R u82 Z1325 82)⟩,(R u49 Z2542 49),Z4903⟩,⟨⟨(R u79 Z328 79),(R Z6789 u110 110),(R u79 Z328 79),(R u79 Z328 79)⟩,(R u22 Z1515 22),(R u49 Z2920 49),(R Z5139 u96 96)⟩,⟨⟨Z599,(R Z6990 u118 118),Z599,Z599⟩,Z1894,(R u127 Z3166 127),(R Z5607 u96 96)⟩,⟨⟨(R u79 Z785 79),(R (R Z7613 u104 104) u108 108),(R u79 Z785 79),(R u79 Z785 79)⟩,Z2211,Z3553,(R Z6016 u110 110)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6620,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1392,(R u113 Z2624 113),(R Z4936 u84 84)⟩,⟨⟨(R u1 Z415 1),Z6830,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u63 (R u15 Z1573 15) 63),(R u106 Z2994 106),Z5192⟩,⟨⟨(R u79 Z656 79),Z7057,(R u79 Z656 79),(R u79 Z656 79)⟩,Z1934,(R u63 Z3238 63),(R Z5749 u96 96)⟩,⟨⟨Z937,(R Z7685 u118 118),Z937,Z937⟩,Z2300,Z3632,Z6140⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z6688 u108 108),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1409,Z2700,(R Z5008 u96 96)⟩,⟨⟨(R u106 Z492 106),Z6853,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u106 Z1755 106),(R u127 Z3051 127),(R Z5280 u84 84)⟩,⟨⟨(R Z720 u110 110),Z7136,(R Z720 u110 110),(R Z720 u110 110)⟩,Z1989,(R u63 Z3265 63),Z5813⟩,⟨⟨(R u22 Z1096 22),(R (R Z7728 u110 110) u118 118),(R u22 Z1096 22),(R u22 Z1096 22)⟩,Z2364,Z3813,Z6304⟩⟩,⟨⟨⟨Z275,(R Z6729 u118 118),Z275,Z275⟩,Z1465,(R u63 Z2814 63),Z5050⟩,⟨⟨(R u79 Z545 79),Z6886,(R u79 Z545 79),(R u79 Z545 79)⟩,(R u36 Z1826 36),(R Z3120 u108 108),(R Z5540 u96 96)⟩,⟨⟨(R u79 Z748 79),Z7424,(R u79 Z748 79),(R u79 Z748 79)⟩,(R u36 Z2049 36),Z3395,Z5859⟩,⟨⟨Z1262,(R Z7762 u108 108),Z1262,Z1262⟩,(R (R (R Z2501 u104 104) u108 108) u110 110),Z3874,Z6460⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z6552 u108 108),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1330,(R u49 Z2547 49),Z4916⟩,⟨⟨(R u79 Z344 79),Z6807,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u22 Z1520 22),(R u113 Z2946 113),Z5157⟩,⟨⟨(R Z613 u108 108),(R Z6997 u110 110),(R Z613 u108 108),(R Z613 u108 108)⟩,Z1912,Z3194,Z5652⟩,⟨⟨(R u79 Z791 79),(R Z7641 u118 118),(R u79 Z791 79),(R u79 Z791 79)⟩,Z2235,Z3591,Z6068⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z6636 u104 104) u108 108),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1397,Z2647,Z4974⟩,⟨⟨(R u65 Z441 65),Z6836,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1628 u24 24),Z3004,(R Z5233 u84 84)⟩,⟨⟨Z671,Z7072,Z671,Z671⟩,Z1941,(R u127 Z3250 127),Z5793⟩,⟨⟨(R (R Z967 u81 81) u84 84),(R Z7692 u108 108),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,Z2321,Z3641,(R Z6156 u110 110)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z6704 u118 118),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1413,(R u113 Z2738 113),Z5023⟩,⟨⟨(R u106 Z500 106),(R (R Z6864 u104 104) u108 108),(R u106 Z500 106),(R u106 Z500 106)⟩,(R Z1812 u100 100),Z3085,(R Z5299 u84 84)⟩,⟨⟨(R u15 Z726 15),(R Z7157 u104 104),(R u15 Z726 15),(R u15 Z726 15)⟩,(R u36 Z2031 36),(R u63 Z3271 63),Z5824⟩,⟨⟨(R Z1153 u24 24),(R Z7736 u108 108),(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u63 (R u15 Z2417 15) 63),Z3832,(R Z6336 u110 110)⟩⟩,⟨⟨⟨Z288,Z6737,Z288,Z288⟩,Z1496,(R u127 Z2837 127),(R Z5064 u84 84)⟩,⟨⟨(R u79 Z556 79),Z6891,(R u79 Z556 79),(R u79 Z556 79)⟩,(R u36 Z1830 36),Z3124,Z5557⟩,⟨⟨(R u79 Z754 79),(R Z7439 u108 108),(R u79 Z754 79),(R u79 Z754 79)⟩,Z2135,Z3434,Z5869⟩,⟨⟨(R Z1285 u81 81),(R Z7768 u118 118),(R Z1285 u81 81),(R Z1285 u81 81)⟩,(R u49 Z2514 49),Z3882,(R Z6474 u108 108)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14548 ok14548)
