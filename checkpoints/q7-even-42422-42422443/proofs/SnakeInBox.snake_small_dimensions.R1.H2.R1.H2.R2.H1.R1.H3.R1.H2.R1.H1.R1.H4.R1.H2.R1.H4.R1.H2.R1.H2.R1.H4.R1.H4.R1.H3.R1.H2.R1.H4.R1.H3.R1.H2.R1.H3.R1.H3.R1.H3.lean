import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s33336 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326247) (lf 8707755005684329529380) (lf 57349)) (node (lf 1319069) (lf 1080971125167358006) (lf 1319069) (lf 1319069)) (node (lf 127008023109831) (lf 963880277192015912) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906726091) (lf 14965997588) (lf 15906726091) (lf 15906726091))) (node (node (lf 40134926016521) (lf 3277139) (lf 891813887195267128) (lf 40134926016521)) (node (lf 11745452171) (lf 981902379597906006) (lf 11745452171) (lf 11745452171)) (node (lf 1695889) (lf 7600923348458071916596) (lf 1695889) (lf 1695889)) (node (lf 16577880243) (lf 14966931530) (lf 16577880243) (lf 16577880243))) (node (node (lf 1187857) (lf 3473791) (lf 1187857) (lf 1187857)) (node (lf 64324987412517) (lf 8043645186436697161744) (lf 64324987412517) (lf 64324987412517)) (node (lf 1794139) (lf 7896107289032050409536) (lf 1794139) (lf 1794139)) (node (lf 8255266907) (lf 6125057697579801018376) (lf 8255266907) (lf 8255266907))) (node (node (lf 1946378251) (lf 100066497314856) (lf 1946378251) (lf 1946378251)) (node (lf 136902151184565) (lf 7896107269240841109532) (lf 136902151184565) (lf 136902151184565)) (node (lf 942183) (lf 9298239996915272777818) (lf 942183) (lf 942183)) (node (lf 8657969217) (lf 882782498684698636) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1335431) (lf 3375413) (lf 107763280150566) (lf 1335431)) (node (lf 1400995) (lf 900825483422752832) (lf 1400995) (lf 1400995)) (node (lf 13490512069) (lf 1135024762163740712) (lf 13490512069) (lf 13490512069)) (node (lf 1941739) (lf 90166329540644) (lf 1941739) (lf 1941739))) (node (node (lf 11476770955) (lf 3318163) (lf 134153572876356) (lf 11476770955)) (node (lf 25841409253391) (lf 1135030262339436640) (lf 25841409253391) (lf 25841409253391)) (node (lf 63227757748243) (lf 9298086853637220974644) (lf 63227757748243) (lf 63227757748243)) (node (lf 139104933028021) (lf 909834883244310596) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1204243) (lf 837759150552727568) (lf 1204243) (lf 1204243)) (node (lf 134152768102578) (lf 9150566924451595370512) (lf 134152768102578) (lf 134152768102578)) (node (lf 9224371956933029609626) (lf 9298122889031309770816) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 70926889558125) (lf 801715506368626696) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 15944730714125) (lf 131948912074792) (lf 15944730714125) (lf 15944730714125)) (node (lf 1126004372998078634) (lf 9150593952646429409308) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1876069) (lf 1004410478170505224) (lf 1876069) (lf 1876069)) (node (lf 3219847) (lf 97862440861716) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630683653) (lf 3375425) (lf 111062083518506) (lf 4630683653)) (node (lf 30239724199943) (lf 1080969471201902627) (lf 30239724199943) (lf 30239724199943)) (node (lf 15772246155) (lf 8855256906177794457646) (lf 15772246155) (lf 15772246155)) (node (lf 7449731119) (lf 1099000915765919782) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731940491) (lf 3244397) (lf 16375513176) (lf 9731940491)) (node (lf 1974447) (lf 9297861653864642740240) (lf 1974447) (lf 1974447)) (node (lf 14765670596) (lf 7379562420672666271798) (lf 14765670596) (lf 14765670596)) (node (lf 16712130791) (lf 1062972120894373958) (lf 16712130791) (lf 16712130791))) (node (node (lf 29139004465157) (lf 1116999919636250640) (lf 29139004465157) (lf 29139004465157)) (node (lf 101717107957927) (lf 1116978477548240924) (lf 101717107957927) (lf 101717107957927)) (node (lf 16980353243) (lf 9298086864632337252424) (lf 16980353243) (lf 16980353243)) (node (lf 1153060609606910172) (lf 909801897425715208) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 120957017759884) (lf 963865988708352046) (lf 120957017759884) (lf 120957017759884)) (node (lf 1441222253865320480) (lf 837768490630152232) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1099008066820014244) (lf 9396019212) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3375377) (lf 6272640672762163413028) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4764917767) (lf 3293511) (lf 9002902918560800620594) (lf 4764917767)) (node (lf 31338833174537) (lf 1008916280780783688) (lf 31338833174537) (lf 31338833174537)) (node (lf 61028197556295) (lf 8265069182209072152622) (lf 61028197556295) (lf 61028197556295)) (node (lf 2105585) (lf 1004423675128807474) (lf 2105585) (lf 2105585))) (node (node (lf 1140973575) (lf 3375481) (lf 1140973575) (lf 1140973575)) (node (lf 100617462112403) (lf 7084360451406527102992) (lf 100617462112403) (lf 100617462112403)) (node (lf 103367511432038939215052822) (lf 7379562422871689527354) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 113643749955258445950812216) (lf 129749620555839) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1761431) (lf 963877533110681628) (lf 1761431) (lf 1761431)) (node (lf 35737953558569) (lf 7084369465202851627036) (lf 35737953558569) (lf 35737953558569)) (node (lf 1843423) (lf 9298122896727891165262) (lf 1843423) (lf 1843423)) (node (lf 2056415) (lf 93467883945996) (lf 2056415) (lf 2056415))) (node (node (lf 1826977) (lf 963877534721294388) (lf 1826977) (lf 1826977)) (node (lf 11953940559313576148996) (lf 864793387331960872) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8121098313) (lf 122607492284436) (lf 8121098313) (lf 8121098313)) (node (lf 3473693) (lf 7453313358275015016484) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 548869) (lf 3244331) (lf 6567806593440074252326) (lf 548869)) (node (lf 1319057) (lf 864793393975787578) (lf 1319057) (lf 1319057)) (node (lf 8486466154191170060422) (lf 1117002666804314152) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15772246187) (lf 860285396368900132) (lf 15772246187) (lf 15772246187))) (node (node (lf 13490004103) (lf 3539287) (lf 8707773031077955321912) (lf 13490004103)) (node (lf 129205167022219) (lf 1117010368419266646) (lf 129205167022219) (lf 129205167022219)) (node (lf 15101190289) (lf 8855301945472603127860) (lf 15101190289) (lf 15101190289)) (node (lf 2007157) (lf 14764703807) (lf 2007157) (lf 2007157))) (node (node (lf 1224988445433233416) (lf 89620667195420) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 64325255864341) (lf 9298023783451228373008) (lf 64325255864341) (lf 64325255864341)) (node (lf 104575551798932480008470554) (lf 9150485886046581620800) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16980599019) (lf 7231862342004387381256) (lf 16980599019) (lf 16980599019))) (node (node (lf 6107389979) (lf 105557613084712) (lf 6107389979) (lf 6107389979)) (node (lf 1531963) (lf 9150485866255372320796) (lf 1531963) (lf 1531963)) (node (lf 1925349) (lf 9298276029010826690656) (lf 1925349) (lf 1925349)) (node (lf 17249050849) (lf 945832893468000268) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1335443) (lf 3424567) (lf 11140792358) (lf 1335443)) (node (lf 55528894308389) (lf 927847081589628992) (lf 55528894308389) (lf 55528894308389)) (node (lf 110514207752328) (lf 1135026961187029032) (lf 110514207752328) (lf 110514207752328)) (node (lf 16980484325) (lf 1062954526426628132) (lf 16980484325) (lf 16980484325))) (node (node (lf 11476885643) (lf 3473761) (lf 120959567364166) (lf 11476885643)) (node (lf 11142328850567594852390) (lf 1135039058432458864) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12470512453668770955282) (lf 9150548929844295155764) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16980549861) (lf 1004418178778546244) (lf 16980549861) (lf 16980549861))) (node (node (lf 5570207763) (lf 878307490117713936) (lf 5570207763) (lf 5570207763)) (node (lf 31339772796967) (lf 9150666003643397701648) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555816989) (lf 9298140903429819285568) (lf 53332555816989) (lf 53332555816989)) (node (lf 14020102025499227619420) (lf 107761266884616) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 51129505521685) (lf 136352529055784) (lf 51129505521685) (lf 51129505521685)) (node (lf 532543) (lf 9298275991627431346204) (lf 532543) (lf 532543)) (node (lf 827429) (lf 945860934235734024) (lf 827429) (lf 827429)) (node (lf 3318163) (lf 13556596756) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221568645) (lf 3506497) (lf 882798991359115306) (lf 13221568645)) (node (lf 88859811120682653817520134) (lf 1116998268757737507) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1941707) (lf 7600923345159537033262) (lf 1941707) (lf 1941707)) (node (lf 16040943823) (lf 882798991828877354) (lf 16040943823) (lf 16040943823))) (node (node (lf 1155211) (lf 3285391) (lf 891820484265033796) (lf 1155211)) (node (lf 16174817425) (lf 837748699420753936) (lf 16174817425) (lf 16174817425)) (node (lf 16376365252) (lf 9150449851752004452406) (lf 16376365252) (lf 16376365252)) (node (lf 16577880247) (lf 1004418179181199434) (lf 16577880247) (lf 16577880247))) (node (node (lf 1243022085866012676) (lf 89620666974236) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 135802102669479) (lf 8264925057125391384604) (lf 135802102669479) (lf 135802102669479)) (node (lf 16980386013) (lf 9298122893429356281928) (lf 16980386013) (lf 16980386013)) (node (lf 1007735) (lf 8707854069482969071624) (lf 1007735) (lf 1007735))) (node (node (lf 221207) (lf 1080959579020197934) (lf 221207) (lf 221207)) (node (lf 1597507) (lf 963869282075574312) (lf 1597507) (lf 1597507)) (node (lf 7986798631) (lf 1004411577950584844) (lf 7986798631) (lf 7986798631)) (node (lf 3490065) (lf 7231871364596804927524) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208302727) (lf 3244363) (lf 108863999754296) (lf 11208302727)) (node (lf 2751766537) (lf 1080973874818842696) (lf 2751766537) (lf 2751766537)) (node (lf 12322920488879339945998) (lf 9150593962542034059310) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7852679251) (lf 14966784056) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301723147) (lf 3187075) (lf 5301723147) (lf 5301723147)) (node (lf 102816619585683) (lf 8855247882485865283600) (lf 102816619585683) (lf 102816619585683)) (node (lf 999917328870719638) (lf 8265006138411358617658) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1153058410315284664) (lf 1062970465587028060) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14429642887) (lf 1080953531236483100) (lf 14429642887) (lf 14429642887)) (node (lf 66524816023605) (lf 7379535384781250838556) (lf 66524816023605) (lf 66524816023605)) (node (lf 1843297) (lf 8265123247394833252438) (lf 1843297) (lf 1843297)) (node (lf 2023615) (lf 7305739392490930634764) (lf 2023615) (lf 2023615))) (node (node (lf 1826971) (lf 1080962874132160564) (lf 1826971) (lf 1826971)) (node (lf 1876165) (lf 1008908577555300392) (lf 1876165) (lf 1876165)) (node (lf 13282196226605658701896) (lf 778260) (lf 13282196226605658701896) (lf 13282196226605658701896)) (node (lf 3408159) (lf 8707691955289546227748) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359023) (lf 97867675353126) (lf 77978150488493595035746308)) (node (lf 15101075617) (lf 927843788759089210) (lf 15101075617) (lf 15101075617)) (node (lf 4899528773) (lf 1008919572671741992) (lf 4899528773) (lf 4899528773)) (node (lf 68727060930661) (lf 14966620196) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 900799099506311300) (lf 3359067) (lf 1062950674377670712) (lf 900799099506311300)) (node (lf 1941675) (lf 1008926176385433690) (lf 1941675) (lf 1941675)) (node (lf 1974497) (lf 8043681235024925491252) (lf 1974497) (lf 1974497)) (node (lf 13724936103172250681396) (lf 15839256684) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 9731956873) (lf 109964249595939) (lf 9731956873) (lf 9731956873)) (node (lf 11363716797751741530132) (lf 8855337954478412857360) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 121510733439131) (lf 8265069192104676802624) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846315707) (lf 6789149491433807593480) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698127515) (lf 109964249595944) (lf 14698127515) (lf 14698127515)) (node (lf 11585104751532957909034) (lf 8265069172313467502620) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1925351) (lf 74773166194696) (lf 1925351) (lf 1925351)) (node (lf 17249018049) (lf 891802890870751252) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 872488965) (lf 3211577) (lf 882796792335859750) (lf 872488965)) (node (lf 88255274414891845003001860) (lf 981890277923356707) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12175328519692063694914) (lf 1117024657037197352) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1957999) (lf 1004400584578973734) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 3162467) (lf 13556711498) (lf 1155085)) (node (lf 11745452175) (lf 702640709391581200) (lf 11745452175) (lf 11745452175)) (node (lf 16309248211) (lf 9150566944242804670516) (lf 16309248211) (lf 16309248211)) (node (lf 2023543) (lf 990899676537126980) (lf 2023543) (lf 2023543))) (node (node (lf 5570453523) (lf 963877532305375248) (lf 5570453523) (lf 5570453523)) (node (lf 65424767508519) (lf 837755296490520604) (lf 65424767508519) (lf 65424767508519)) (node (lf 1567305453124927516) (lf 9150666030031676768320) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 139105067245789) (lf 9127526408) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10478164982626875817996) (lf 810743601377476654) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1581247) (lf 900815587817930792) (lf 1581247) (lf 1581247)) (node (lf 7852564549) (lf 1098983321566609416) (lf 7852564549) (lf 7852564549)) (node (lf 3211529) (lf 15838576660) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1105927) (lf 3195205) (lf 108863597101106) (lf 1105927)) (node (lf 819750800901554310) (lf 1135012667535654947) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1810629) (lf 9150449847353957941294) (lf 1810629) (lf 1810629)) (node (lf 16040714415) (lf 11946156082) (lf 16040714415) (lf 16040714415))) (node (node (lf 10537279629) (lf 3506545) (lf 1098986069003272260) (lf 10537279629)) (node (lf 63225610018867) (lf 963849490866176016) (lf 63225610018867) (lf 63225610018867)) (node (lf 48934106587159) (lf 8855337975369133785142) (lf 48934106587159) (lf 48934106587159)) (node (lf 9150697582724241866934) (lf 122609640079442) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3691175955) (lf 819744752848519196) (lf 3691175955) (lf 3691175955)) (node (lf 9076653869361651925158) (lf 7379508363183486566428) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810589) (lf 9298140907827865796680) (lf 1810589) (lf 1810589)) (node (lf 115457138689183988937637950) (lf 76971719688204) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 778263) (lf 819754099167117364) (lf 778263) (lf 778263)) (node (lf 680003) (lf 1116991671687872552) (lf 680003) (lf 680003)) (node (lf 16577781959) (lf 76971720040460) (lf 16577781959) (lf 16577781959)) (node (lf 3227925) (lf 93469494558756) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11208417415) (lf 3359055) (lf 120958627840056) (lf 11208417415)) (node (lf 32438747488267) (lf 1135017070347386952) (lf 32438747488267) (lf 32438747488267)) (node (lf 13893197967) (lf 9298276001523035996206) (lf 13893197967) (lf 13893197967)) (node (lf 8255332435) (lf 990893079265796152) (lf 8255332435) (lf 8255332435))) (node (node (lf 9731956875) (lf 3416479) (lf 9731956875) (lf 9731956875)) (node (lf 8929043885775664726162) (lf 7896026197850478526480) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53332287348809) (lf 8043681238323460374586) (lf 53332287348809) (lf 53332287348809)) (node (lf 140754200461496) (lf 7231754255613330292744) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 101165808402568) (lf 1134996726765027356) (lf 101165808402568) (lf 101165808402568)) (node (lf 11511308769138242388008) (lf 7600923335263932383260) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 12987084341976450695200) (lf 8855446079352376918102) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067577) (lf 107761535320076) (lf 8658067577) (lf 8658067577))) (node (node (lf 8191210140627507527822) (lf 864791194952532022) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 56630687948871) (lf 927847081589604392) (lf 56630687948871) (lf 56630687948871)) (node (lf 1925227) (lf 122608700391444) (lf 1925227) (lf 1925227)) (node (lf 3178789) (lf 115459727441956) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335429) (lf 3522863) (lf 828753596807315494) (lf 1335429)) (node (lf 352291) (lf 1080966176089964602) (lf 352291) (lf 352291)) (node (lf 48933166948361) (lf 981902372551442472) (lf 48933166948361) (lf 48933166948361)) (node (lf 1639378441399517284) (lf 1004411579561197604) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 2885902347) (lf 3539291) (lf 115461874925636) (lf 2885902347)) (node (lf 1941645) (lf 1080987066810892384) (lf 1941645) (lf 1941645)) (node (lf 1080987069697294480) (lf 9298059832039456702516) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 16712114419) (lf 16375513183) (lf 16712114419) (lf 16712114419))) (node (node (lf 1187981) (lf 878287698908119056) (lf 1187981) (lf 1187981)) (node (lf 134702322573477) (lf 9150512881256066826256) (lf 134702322573477) (lf 134702322573477)) (node (lf 138003407790235) (lf 8043744292016778559552) (lf 138003407790235) (lf 138003407790235)) (node (lf 9298289549712696230074) (lf 93467615510536) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698111115) (lf 123156241842216) (lf 14698111115) (lf 14698111115)) (node (lf 138001260109995) (lf 9150548916650155622428) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990851) (lf 1004400582565707784) (lf 1990851) (lf 1990851)) (node (lf 9482761497348356702400) (lf 11408850964) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1409392645) (lf 3440955) (lf 101166478721066) (lf 1409392645)) (node (lf 1368103) (lf 1008911876090232867) (lf 1368103) (lf 1368103)) (node (lf 14698537163) (lf 7379508373079091216430) (lf 14698537163) (lf 14698537163)) (node (lf 7584210991) (lf 1004410480183771174) (lf 7584210991) (lf 7584210991))) (node (node (lf 1206980094371930122) (lf 3211625) (lf 14093582418) (lf 1206980094371930122)) (node (lf 96218744414351) (lf 8043483056850111528976) (lf 96218744414351) (lf 96218744414351)) (node (lf 16443482323) (lf 9298167918430513791028) (lf 16443482323) (lf 16443482323)) (node (lf 7986896951) (lf 1004413780866187334) (lf 7986896951) (lf 7986896951))) (node (node (lf 14161240211) (lf 1008913528579162128) (lf 14161240211) (lf 14161240211)) (node (lf 65424633258007) (lf 963856087935942684) (lf 65424633258007) (lf 65424633258007)) (node (lf 123709890977949) (lf 8043708267617806041160) (lf 123709890977949) (lf 123709890977949)) (node (lf 139104664527069) (lf 882780299661443080) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 990879889489084556) (lf 878307492130979886) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1581121) (lf 1080959575597105192) (lf 1581121) (lf 1581121)) (node (lf 15906676901) (lf 1004392886252634124) (lf 15906676901) (lf 15906676901)) (node (lf 3244301) (lf 1098986069003108372) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4764803079) (lf 3342661) (lf 129754318340146) (lf 4764803079)) (node (lf 8486322024707295297670) (lf 963880284506996808) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1810573) (lf 8265042160611307880494) (lf 1810573) (lf 1810573)) (node (lf 8657969261) (lf 1004411580500721714) (lf 8657969261) (lf 8657969261))) (node (node (lf 1155205) (lf 3277173) (lf 1062958370959065158) (lf 1155205)) (node (lf 63225878437907) (lf 1116971880478474256) (lf 63225878437907) (lf 63225878437907)) (node (lf 65426781003847) (lf 9150548930943806783542) (lf 65426781003847) (lf 65426781003847)) (node (lf 8121131097) (lf 1098993770618060882) (lf 8121131097) (lf 8121131097))) (node (node (lf 10256777044238822162438) (lf 900827138327379996) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1515577) (lf 8264952078723155656732) (lf 1515577) (lf 1515577)) (node (lf 794719) (lf 9150666034429723279432) (lf 794719) (lf 794719)) (node (lf 2105567) (lf 7231862344203410636812) (lf 2105567) (lf 2105567))) (node (node (lf 1319067) (lf 878307492533633076) (lf 1319067) (lf 1319067)) (node (lf 1728707) (lf 1008906378532012072) (lf 1728707) (lf 1728707)) (node (lf 8121098343) (lf 105014366601236) (lf 8121098343) (lf 8121098343)) (node (lf 3326231) (lf 7305712384087305895972) (lf 3326231) (lf 3326231)))) (node (node (node (lf 22541129293831) (lf 3490127) (lf 882806687940509752) (lf 22541129293831)) (node (lf 10994736874783047434250) (lf 1080977173353726030) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8781650092016033906830) (lf 9297978767246163886132) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846332147) (lf 14966882372) (lf 16846332147) (lf 16846332147))) (node (node (lf 11745222791) (lf 3359103) (lf 11745222791) (lf 11745222791)) (node (lf 31339638579237) (lf 8043618164838932889616) (lf 31339638579237) (lf 31339638579237)) (node (lf 12691900407449987498056) (lf 9298059835337991585850) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 8389615707) (lf 9126969352) (lf 8389615707) (lf 8389615707))) (node (node (lf 101165808402568) (lf 98959536488483) (lf 101165808402568) (lf 101165808402568)) (node (lf 12953526455) (lf 8855301932278463594524) (lf 12953526455) (lf 12953526455)) (node (lf 843877) (lf 8855446081551400173658) (lf 843877) (lf 843877)) (node (lf 8658034801) (lf 9395961868) (lf 8658034801) (lf 8658034801))) (node (node (lf 6509830173) (lf 981884785264377910) (lf 6509830173) (lf 6509830173)) (node (lf 98531217821732469624815622) (lf 1080969471201902632) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315742763) (lf 115455096930324) (lf 7315742763) (lf 7315742763)) (node (lf 3309861) (lf 134151425392676) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 90117) (lf 3424553) (lf 9002902910864219226148) (lf 90117)) (node (lf 10805813393) (lf 1116992774085738550) (lf 10805813393) (lf 10805813393)) (node (lf 8486466157489772093634) (lf 981894675969933352) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040943819) (lf 129749620613140) (lf 16040943819) (lf 16040943819))) (node (node (lf 9740205152082650513412) (lf 3359063) (lf 8117459206319666413624) (lf 9740205152082650513412)) (node (lf 15772016811) (lf 1008923975214694486) (lf 15772016811) (lf 15772016811)) (node (lf 16174932169) (lf 7896071253637961613364) (lf 16174932169) (lf 16174932169)) (node (lf 16846315731) (lf 14966997074) (lf 16846315731) (lf 16846315731))) (node (node (lf 9346855575561) (lf 3506559) (lf 9346855575561) (lf 9346855575561)) (node (lf 64324987412501) (lf 8265006115321614434320) (lf 64324987412501) (lf 64324987412501)) (node (lf 51133398278219) (lf 8043681241621995257920) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255266875) (lf 6567779555349635563528) (lf 8255266875) (lf 8255266875))) (node (node (lf 3959660571) (lf 102265520603176) (lf 3959660571) (lf 3959660571)) (node (lf 16711622837) (lf 8043681221830785957916) (lf 16711622837) (lf 16711622837)) (node (lf 942187) (lf 9298276025712291807322) (lf 942187) (lf 942187)) (node (lf 8657838145) (lf 8707745985290935238668) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1597575) (lf 3424565) (lf 108862791794726) (lf 1597575)) (node (lf 1466531) (lf 900827140743299136) (lf 1466531) (lf 1466531)) (node (lf 110514274869385) (lf 1008926169741606952) (lf 110514274869385) (lf 110514274869385)) (node (lf 16980517101) (lf 122606553071652) (lf 16980517101) (lf 16980517101))) (node (node (lf 13624254603) (lf 3375457) (lf 111063962566726) (lf 13624254603)) (node (lf 61026049810471) (lf 1135030264486920288) (lf 61026049810471) (lf 61026049810471)) (node (lf 12470512453668972421186) (lf 8043744285419708792884) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16712114405) (lf 1004413780731969604) (lf 16712114405) (lf 16712114405))) (node (node (lf 1543675923) (lf 864770297587589136) (lf 1543675923) (lf 1543675923)) (node (lf 134152566751396) (lf 9298140877041540218896) (lf 134152566751396) (lf 134152566751396)) (node (lf 9224371956382669815962) (lf 8265123235300205346880) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329366109) (lf 9002812823478508863496) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51129237069845) (lf 136347495235619) (lf 51129237069845) (lf 51129237069845)) (node (lf 1126004372998078618) (lf 9298167905236374257692) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 893029) (lf 1004411577682149384) (lf 893029) (lf 893029)) (node (lf 3227907) (lf 12348489748) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630814725) (lf 3408193) (lf 120957688315946) (lf 4630814725)) (node (lf 56628540203047) (lf 1080969474624847936) (lf 56628540203047) (lf 56628540203047)) (node (lf 8634058124478159274122) (lf 9150404811357684154414) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194347) (lf 11409023018) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731940491) (lf 3260781) (lf 129757136912476) (lf 9731940491)) (node (lf 1581201) (lf 783705503087001616) (lf 1581201) (lf 1581201)) (node (lf 16376365266) (lf 7600923349557583544374) (lf 16376365266) (lf 16376365266)) (node (lf 16712130775) (lf 1098987173548294214) (lf 16712130775) (lf 16712130775))) (node (node (lf 10182836931262867980292) (lf 1134996725959720976) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 101717107957911) (lf 1134992876326158364) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832853149) (lf 8043744296414825070664) (lf 14832853149) (lf 14832853149)) (node (lf 1139548161054703836) (lf 945830694444744712) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 270363) (lf 981880387217866798) (lf 270363) (lf 270363)) (node (lf 12953526433) (lf 864790088797028392) (lf 12953526433) (lf 12953526433)) (node (lf 1892455) (lf 14966423564) (lf 1892455) (lf 1892455)) (node (lf 3408145) (lf 6567788577942053109796) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4765048839) (lf 3342663) (lf 990889780731117618) (lf 4765048839)) (node (lf 3825541159) (lf 1080973869248479267) (lf 3825541159) (lf 3825541159)) (node (lf 43435743043599) (lf 9150512897748741242926) (lf 43435743043599) (lf 43435743043599)) (node (lf 1990771) (lf 1062972119552196658) (lf 1990771) (lf 1990771))) (node (node (lf 3154255887) (lf 3424633) (lf 3154255887) (lf 3154255887)) (node (lf 133602945179827) (lf 7896017190651223769104) (lf 133602945179827) (lf 133602945179827)) (node (lf 135804116164807) (lf 7600923351756606799930) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775554745) (lf 129749620613208) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12282159251) (lf 981874339434151964) (lf 12282159251) (lf 12282159251)) (node (lf 66524816023607) (lf 7379517370382741323804) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827035) (lf 8265123242996786741326) (lf 1827035) (lf 1827035)) (node (lf 2056383) (lf 97865930522636) (lf 2056383) (lf 2056383))) (node (node (lf 1269911) (lf 1008905283517022260) (lf 1269911) (lf 1269911)) (node (lf 11953940559313576148996) (lf 900822184887795752) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8121098281) (lf 101161445556244) (lf 8121098281) (lf 8121098281)) (node (lf 3490077) (lf 7748461263454904713252) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 90119) (lf 3260715) (lf 93469628776486) (lf 90119)) (node (lf 1581217) (lf 878307492936286266) (lf 1581217) (lf 1581217)) (node (lf 8486466157489704943750) (lf 1135017065582231592) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9224444023324234301610) (lf 1004400584444756004) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731907717) (lf 3178841) (lf 945857082723811384) (lf 9731907717)) (node (lf 8633913991695749628042) (lf 1135024764781297750) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1843401) (lf 9150449850652492824628) (lf 1843401) (lf 1843401)) (node (lf 68727329415221) (lf 14764728412) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1224996691971784716) (lf 10939293736) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 64324987297813) (lf 7896107262643771342864) (lf 64324987297813) (lf 64324987297813)) (node (lf 104576584825608357357961242) (lf 9298059838636526469184) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599003) (lf 738665111585325064) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537361555) (lf 107215269134376) (lf 10537361555) (lf 10537361555)) (node (lf 32439015923739) (lf 9298059818845317169180) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990885) (lf 9298276037806919712880) (lf 1990885) (lf 1990885)) (node (lf 17249050817) (lf 828752495148040212) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1597587) (lf 3473719) (lf 120957419880486) (lf 1597587)) (node (lf 10773132748219717271556) (lf 927848738507571264) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1663051) (lf 1080987063388209192) (lf 1663051) (lf 1663051)) (node (lf 16980484325) (lf 1062972118612672548) (lf 16980484325) (lf 16980484325))) (node (node (lf 13624369291) (lf 3490145) (lf 129755660517446) (lf 13624369291)) (node (lf 11142328850567594852366) (lf 1135039060579942512) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14698602707) (lf 9298122882434240004148) (lf 14698602707) (lf 14698602707)) (node (lf 16980549813) (lf 107758045659199) (lf 16980549813) (lf 16980549813))) (node (node (lf 3422740499) (lf 900827137522073616) (lf 3422740499) (lf 3422740499)) (node (lf 31339772796951) (lf 783712100156768284) (lf 31339772796951) (lf 31339772796951)) (node (lf 68725718605853) (lf 8855446067257749012544) (lf 68725718605853) (lf 68725718605853)) (node (lf 14020102025499227553884) (lf 108860778528776) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 51129237020685) (lf 138546786926627) (lf 51129237020685) (lf 51129237020685)) (node (lf 516155) (lf 810743593928343592) (lf 516155) (lf 516155)) (node (lf 7852630117) (lf 1004418174752014344) (lf 7852630117) (lf 7852630117)) (node (lf 3326211) (lf 14093533204) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221601413) (lf 3522881) (lf 990885382684606506) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 1116998271643877440) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663117) (lf 8043645202929371578414) (lf 1663117) (lf 1663117)) (node (lf 16040943791) (lf 990885382885965866) (lf 16040943791) (lf 16040943791))) (node (node (lf 86321394720901) (lf 3375473) (lf 909834882774548548) (lf 86321394720901)) (node (lf 131954281660560) (lf 864770297587630096) (lf 131954281660560) (lf 131954281660560)) (node (lf 1761367) (lf 9298023804341949300790) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 122609103208522) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182836931262867980292) (lf 85766403588124) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 100617327796375) (lf 9150368772665060474908) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101304989) (lf 8265123239698251857992) (lf 15101304989) (lf 15101304989)) (node (lf 1007727) (lf 738667307118788620) (lf 1007727) (lf 1007727))) (node (node (lf 221199) (lf 1116988376039227438) (lf 221199) (lf 221199)) (node (lf 565315) (lf 981883680853491752) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 909804096918732812) (lf 6912794663) (lf 6912794663)) (node (lf 3522833) (lf 747687704002871332) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355786375) (lf 3260747) (lf 111063023042616) (lf 13355786375)) (node (lf 3825541129) (lf 1117002666804314147) (lf 3825541129) (lf 3825541129)) (node (lf 12322920488879339913230) (lf 9298167915131978907694) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7852679219) (lf 882810542673657912) (lf 7852679219) (lf 7852679219))) (node (node (lf 3154239495) (lf 3219847) (lf 3154239495) (lf 3154239495)) (node (lf 133603213631667) (lf 9150395787665754980368) (lf 133603213631667) (lf 133603213631667)) (node (lf 1108007568553951382) (lf 8855301948771138011194) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153058410315284664) (lf 630578715964833800) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14429905047) (lf 1080971123422527516) (lf 14429905047) (lf 14429905047)) (node (lf 66524279119913) (lf 8855274910680699322396) (lf 66524279119913) (lf 66524279119913)) (node (lf 12987084341976450695256) (lf 8855419057754612645974) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 1958111) (lf 7748461250260765179916) (lf 1958111) (lf 1958111))) (node (node (lf 1237135) (lf 1135006073083625524) (lf 1237135) (lf 1237135)) (node (lf 1613957) (lf 1080966172666970152) (lf 1613957) (lf 1613957)) (node (lf 13282196226605658701864) (lf 1826836) (lf 13282196226605658701864) (lf 13282196226605658701864)) (node (lf 3473695) (lf 107763145932836) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1106053) (lf 3440943) (lf 101166210285606) (lf 1106053)) (node (lf 1335331) (lf 963877535123947578) (lf 1335331) (lf 1335331)) (node (lf 5973286983) (lf 1080977167783411752) (lf 5973286983) (lf 5973286983)) (node (lf 13429788193594314408036) (lf 882810541331480612) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 2885787659) (lf 3391835) (lf 8707854095871248138296) (lf 2885787659)) (node (lf 11476967565) (lf 1080983768276009050) (lf 11476967565) (lf 11476967565)) (node (lf 1843345) (lf 8265042163909842763828) (lf 1843345) (lf 1843345)) (node (lf 13724918087124272316468) (lf 15839518828) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 9731956873) (lf 123158389325859) (lf 9731956873) (lf 9731956873)) (node (lf 11363716797751741415444) (lf 9150485859658302554128) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 138003407855819) (lf 8855365002464456196160) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846250203) (lf 91268592222216) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550627475) (lf 113260637044776) (lf 12550627475) (lf 12550627475)) (node (lf 11585104751532957909018) (lf 9298086840443081441308) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1990887) (lf 860277697908342792) (lf 1990887) (lf 1990887)) (node (lf 17248952545) (lf 90165859352596) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1409359877) (lf 3277113) (lf 909818390100131878) (lf 1409359877)) (node (lf 10773348927598900822020) (lf 981890282822516800) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12175256455500754599946) (lf 1135039055815114792) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584211051) (lf 1004403883113906214) (lf 7584211051) (lf 7584211051))) (node (node (lf 15944059559947) (lf 3228003) (lf 120959835799626) (lf 15944059559947)) (node (lf 16040452267) (lf 6641530507245635469328) (lf 16040452267) (lf 16040452267)) (node (lf 14698569875) (lf 9298140896832749518900) (lf 14698569875) (lf 14698569875)) (node (lf 8121147479) (lf 1062957271447494724) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013723795) (lf 981874338628845584) (lf 12013723795) (lf 12013723795)) (node (lf 65424767508503) (lf 864776894657396764) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101305051) (lf 9298239982621621616704) (lf 15101305051) (lf 15101305051)) (node (lf 141304224719085) (lf 120955406614536) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10478164980977407000588) (lf 819750800632234030) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564859) (lf 927837185984806952) (lf 1564859) (lf 1564859)) (node (lf 7852564517) (lf 105012755857420) (lf 7852564517) (lf 7852564517)) (node (lf 3293449) (lf 16375513108) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1006706695) (lf 3227973) (lf 111062620389426) (lf 1006706695)) (node (lf 1035927981531652258) (lf 1135012670153392192) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1941701) (lf 9298023799943902789678) (lf 1941701) (lf 1941701)) (node (lf 8855513644349823500462) (lf 14966734898) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1187981) (lf 3539313) (lf 9003074065242245660740) (lf 1187981)) (node (lf 63225878454323) (lf 981863889644093456) (lf 63225878454323) (lf 63225878454323)) (node (lf 65426915254343) (lf 9150485880549023481910) (lf 65426915254343) (lf 65426915254343)) (node (lf 2039929) (lf 990907373118521426) (lf 2039929) (lf 2039929))) (node (node (lf 5838659603) (lf 837759151358033948) (lf 5838659603) (lf 5838659603)) (node (lf 9076653869361651925142) (lf 7600869292068403839004) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980353181) (lf 8855446071655795523656) (lf 16980353181) (lf 16980353181)) (node (lf 2105595) (lf 6125057699778824273932) (lf 2105595) (lf 2105595))) (node (node (lf 516111) (lf 837768497676632116) (lf 516111) (lf 516111)) (node (lf 1614019) (lf 1135006070465789992) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 122604942458892) (lf 16577781927) (lf 16577781927)) (node (lf 3277077) (lf 7453250307880231714852) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355901063) (lf 3408207) (lf 129754720993336) (lf 13355901063)) (node (lf 58827831894059) (lf 1008919577168183374) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040714439) (lf 7084369478396991160372) (lf 16040714439) (lf 16040714439)) (node (lf 8255332403) (lf 13153894463) (lf 8255332403) (lf 8255332403))) (node (node (lf 11745239183) (lf 3441021) (lf 11745239183) (lf 11745239183)) (node (lf 8929061900174174208146) (lf 8043600150440423374864) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 66526963769431) (lf 8265042167208377647162) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056315) (lf 630578720528236552) (lf 2056315) (lf 2056315))) (node (node (lf 10738647176) (lf 95660598951971) (lf 10738647176) (lf 10738647176)) (node (lf 106115288719541) (lf 7896071240443822080028) (lf 106115288719541) (lf 106115288719541)) (node (lf 12987084341976450662432) (lf 9298167937122211463254) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 8658067569) (lf 108861046964236) (lf 8658067569) (lf 8658067569))) (node (node (lf 1318945) (lf 878307492667850806) (lf 1318945) (lf 1318945)) (node (lf 47834057990151) (lf 963875879145439272) (lf 47834057990151) (lf 47834057990151)) (node (lf 7449976939) (lf 108858027065364) (lf 7449976939) (lf 7449976939)) (node (lf 3195173) (lf 11006574628) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597573) (lf 3162419) (lf 8117396146029278461990) (lf 1597573)) (node (lf 417827) (lf 1116994973108994106) (lf 417827) (lf 417827)) (node (lf 4899512329) (lf 1008923970718318632) (lf 4899512329) (lf 4899512329)) (node (lf 1639378441600868452) (lf 909832139095752740) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 5033517067) (lf 3178845) (lf 13154058308) (lf 5033517067)) (node (lf 15906152589) (lf 1080987068958376032) (lf 15906152589) (lf 15906152589)) (node (lf 1728595) (lf 8265069185507607035956) (lf 1728595) (lf 1728595)) (node (lf 16980549875) (lf 16376389748) (lf 16980549875) (lf 16980549875))) (node (node (lf 10805715081) (lf 89619861667856) (lf 10805715081) (lf 10805715081)) (node (lf 134702591025317) (lf 8043744265628499492880) (lf 134702591025317) (lf 134702591025317)) (node (lf 9224371956933029675210) (lf 8265105220901695832128) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2072701) (lf 765686709349597192) (lf 2072701) (lf 2072701))) (node (node (lf 14698373275) (lf 123158389325864) (lf 14698373275) (lf 14698373275)) (node (lf 138001260109979) (lf 9298122869240100470812) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990819) (lf 9127321608) (lf 1990819) (lf 1990819)) (node (lf 3162371) (lf 11945787412) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483134469) (lf 3506491) (lf 7453313361573549899818) (lf 2483134469)) (node (lf 30239724216359) (lf 1008911880586788928) (lf 30239724216359) (lf 30239724216359)) (node (lf 15772278987) (lf 7896017207143898185774) (lf 15772278987) (lf 15772278987)) (node (lf 7449960527) (lf 1004411579695415334) (lf 7449960527) (lf 7449960527))) (node (node (lf 1206980094170578948) (lf 3309929) (lf 129756465823826) (lf 1206980094170578948)) (node (lf 8781505959233624260750) (lf 8264843985735028801552) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443400389) (lf 9150666023434607001652) (lf 16443400389) (lf 16443400389)) (node (lf 7986798647) (lf 1004418178912763974) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161436819) (lf 1080953530431176720) (lf 14161436819) (lf 14161436819)) (node (lf 93696104730989123407855654) (lf 981870486713860124) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810651) (lf 8265069196502723313736) (lf 1810651) (lf 1810651)) (node (lf 9445872513900345131228) (lf 8117450172732132589576) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 120957017759898) (lf 900827139535339566) (lf 120957017759898) (lf 120957017759898)) (node (lf 1441187619047669792) (lf 1116988373152940072) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 16443547845) (lf 860285394758287372) (lf 16443547845) (lf 16443547845)) (node (lf 3260685) (lf 1098987168514752532) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2617368583) (lf 3162439) (lf 134152364916786) (lf 2617368583)) (node (lf 31338833174565) (lf 981894683016511560) (lf 31338833174565) (lf 31338833174565)) (node (lf 1941645) (lf 8855337970971087274030) (lf 1941645) (lf 1941645)) (node (lf 1657395039200723052) (lf 1004413779524010034) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1286285) (lf 3309941) (lf 1062970465587003480) (lf 1286285)) (node (lf 92487031301390908245950482) (lf 1134986279256391696) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 47834326425623) (lf 9150593966940080570422) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121131065) (lf 1099000918718709842) (lf 8121131065) (lf 8121131065))) (node (node (lf 1237139) (lf 927831143905607708) (lf 1237139) (lf 1237139)) (node (lf 35737953558581) (lf 8855247889082935050268) (lf 35737953558581) (lf 35737953558581)) (node (lf 778331) (lf 9298239987019668127816) (lf 778331) (lf 778331)) (node (lf 2105535) (lf 6789149493632830849036) (lf 2105535) (lf 2105535))) (node (node (lf 1319063) (lf 900827139937992756) (lf 1319063) (lf 1319063)) (node (lf 1613893) (lf 1080963973643681832) (lf 1613893) (lf 1613893)) (node (lf 7584145449) (lf 90166329114644) (lf 7584145449) (lf 7584145449)) (node (lf 3375389) (lf 801730899531415588) (lf 3375389) (lf 3375389)))) (node (node (node (lf 40133315338247) (lf 3539279) (lf 8117450199120411656248) (lf 40133315338247)) (node (lf 10994736881380117200906) (lf 1117005970372755534) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1695945) (lf 7084387492795500675124) (lf 1695945) (lf 1695945)) (node (lf 16443662547) (lf 13289119814) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892706439) (lf 3383707) (lf 13892706439) (lf 13892706439)) (node (lf 31339638579221) (lf 7379562399781945344016) (lf 31339638579221) (lf 31339638579221)) (node (lf 1549291054346977352) (lf 8855419042361449857082) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 8389615675) (lf 882780298318872584) (lf 8389615675) (lf 8389615675))) (node (node (lf 12349341832) (lf 98966985670696) (lf 12349341832) (lf 12349341832)) (node (lf 136902151184567) (lf 9150449837458353291292) (lf 136902151184567) (lf 136902151184567)) (node (lf 876645) (lf 9150593986731289870426) (lf 876645) (lf 876645)) (node (lf 8658034785) (lf 120955675049996) (lf 8658034785) (lf 8658034785))) (node (node (lf 4362346513) (lf 1008906383028650038) (lf 4362346513) (lf 4362346513)) (node (lf 118211393167559) (lf 1116998268757737512) (lf 118211393167559) (lf 118211393167559)) (node (lf 7181262891) (lf 122609640030228) (lf 7181262891) (lf 7181262891)) (node (lf 3326245) (lf 882795692824231972) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 155653) (lf 3457321) (lf 990882084149723172) (lf 155653)) (node (lf 12953329821) (lf 1116999922186387510) (lf 12953329821) (lf 12953329821)) (node (lf 7896134315035445444742) (lf 1008916274136809512) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16846250187) (lf 134155384815636) (lf 16846250187) (lf 16846250187))) (node (node (lf 9740205152083120300036) (lf 3424599) (lf 8707755016679445807160) (lf 9740205152083120300036)) (node (lf 12550758539) (lf 1008923977362178134) (lf 12550758539) (lf 12550758539)) (node (lf 13893181585) (lf 8043645206227906461748) (lf 13893181585) (lf 13893181585)) (node (lf 16846315699) (lf 1564760) (lf 16846315699) (lf 16846315699))) (node (node (lf 18143082815497) (lf 3539327) (lf 18143082815497) (lf 18143082815497)) (node (lf 31339638464533) (lf 8855301925681393827856) (lf 31339638464533) (lf 31339638464533)) (node (lf 67626206978123) (lf 8265042170506912530496) (lf 67626206978123) (lf 67626206978123)) (node (lf 8255135803) (lf 6789140484234552836104) (lf 8255135803) (lf 8255135803))) (node (node (lf 6107144219) (lf 105557411561507) (lf 6107144219) (lf 6107144219)) (node (lf 16711688377) (lf 8265042150715703230492) (lf 16711688377) (lf 16711688377)) (node (lf 106994141370981130044981282) (lf 9150666047623862812768) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050873) (lf 891789697939456012) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1204363) (lf 3359031) (lf 111061815083046) (lf 1204363)) (node (lf 1351717) (lf 927847081589604387) (lf 1351717) (lf 1351717)) (node (lf 13490512009) (lf 1080983764853276712) (lf 13490512009) (lf 13490512009)) (node (lf 16980517101) (lf 990896932388569124) (lf 16980517101) (lf 16980517101))) (node (node (lf 11476787339) (lf 3408225) (lf 115462009143366) (lf 11476787339)) (node (lf 61026049810447) (lf 1117024659922944112) (lf 61026049810447) (lf 61026049810447)) (node (lf 12470404365078690807826) (lf 8265105214304626065460) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 136905641205941) (lf 945863686705791044) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1812111379) (lf 864780748316999696) (lf 1812111379) (lf 1812111379)) (node (lf 134152768102564) (lf 9150593946049359642640) (lf 134152768102564) (lf 134152768102564)) (node (lf 1810525) (lf 8855419045659984740416) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419804) (lf 101164197019656) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 51129237069837) (lf 136350381572136) (lf 51129237069837) (lf 51129237069837)) (node (lf 1126004372998013082) (lf 9150666010240467468316) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 958565) (lf 909832137216704520) (lf 958565) (lf 958565)) (node (lf 3285391) (lf 13153894420) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9463472261) (lf 3440961) (lf 129753781469226) (lf 9463472261)) (node (lf 88859811120685952419553314) (lf 1080969471201927232) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1663173) (lf 8855274920576303972398) (lf 1663173) (lf 1663173)) (node (lf 16175194343) (lf 12819185706) (lf 16175194343) (lf 16175194343))) (node (node (lf 10537246859) (lf 3309933) (lf 134155183489116) (lf 10537246859)) (node (lf 1974465) (lf 810727101253877776) (lf 1974465) (lf 1974465)) (node (lf 16376283332) (lf 8265006136212335362102) (lf 16376283332) (lf 16376283332)) (node (lf 16712130743) (lf 1099000917913403462) (lf 16712130743) (lf 16712130743))) (node (node (lf 1243008891726479364) (lf 1135014318145765392) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 135802102669491) (lf 7084333436405832597532) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103053766813) (lf 8265105225299742343240) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153060609204256988) (lf 990866690986934280) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 270359) (lf 1008901984982138926) (lf 270359) (lf 270359)) (node (lf 17248559289) (lf 900818886352863272) (lf 17248559289) (lf 17248559289)) (node (lf 843847) (lf 882782499154460684) (lf 843847) (lf 843847)) (node (lf 3440913) (lf 6789149506826970382372) (lf 3440913) (lf 3440913)))) (node (node (node (lf 9597689991) (lf 3424585) (lf 1098976173398622258) (lf 9597689991)) (node (lf 2751782921) (lf 1080973872671359048) (lf 2751782921) (lf 2751782921)) (node (lf 12322920488879339946054) (lf 8855401021365870575662) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7986913395) (lf 1099000916571226162) (lf 7986913395) (lf 7986913395))) (node (node (lf 5301739535) (lf 3449251) (lf 5301739535) (lf 5301739535)) (node (lf 102816485367955) (lf 8043591143241168617488) (lf 102816485367955) (lf 102816485367955)) (node (lf 135804116066455) (lf 7896071256936496496698) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303956283577) (lf 129757338239064) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14429642899) (lf 1008895937198424092) (lf 14429642899) (lf 14429642899)) (node (lf 66524279136297) (lf 9150404801462079504412) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827031) (lf 9150593980134220103758) (lf 1827031) (lf 1827031)) (node (lf 2023663) (lf 7231925394598193938444) (lf 2023663) (lf 2023663))) (node (node (lf 1269903) (lf 1080962874132037667) (lf 1269903) (lf 1269903)) (node (lf 1459221259480481796) (lf 927843783054671912) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7583899689) (lf 516116) (lf 7583899689) (lf 7583899689)) (node (lf 3522845) (lf 828752497295687716) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 155655) (lf 3309867) (lf 7453250308979743342630) (lf 155655)) (node (lf 1843361) (lf 900822190994817082) (lf 1843361) (lf 1843361)) (node (lf 1646665) (lf 963883575726948392) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 860288694903832612) (lf 1941613) (lf 1941613))) (node (node (lf 13490004101) (lf 3211609) (lf 8117513249515194957880) (lf 13490004101)) (node (lf 1400997) (lf 1135024766928781398) (lf 1400997) (lf 1400997)) (node (lf 1974473) (lf 9298023803242437673012) (lf 1974473) (lf 1974473)) (node (lf 68727597867061) (lf 14967079004) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1224996691971784712) (lf 102265520676922) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 11363446580124630417428) (lf 8043681215233716191248) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 104576584825608357357895706) (lf 7896134310629814681664) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980598971) (lf 8117306057544056471560) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537361547) (lf 109955994943523) (lf 10537361547) (lf 10537361547)) (node (lf 67623924949035) (lf 7896134290838605381660) (lf 67623924949035) (lf 67623924949035)) (node (lf 1876163) (lf 122609640030271) (lf 1876163) (lf 1876163)) (node (lf 17249018097) (lf 11006148628) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 7158066364012550996100) (lf 3506487) (lf 129753513033766) (lf 7158066364012550996100)) (node (lf 10773348927599102173218) (lf 963875884313002048) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 58829979639883) (lf 1117015860944044072) (lf 58829979639883) (lf 58829979639883)) (node (lf 1941733) (lf 1098983323445657636) (lf 1941733) (lf 1941733))) (node (node (lf 13624500363) (lf 3514795) (lf 134153707094086) (lf 13624500363)) (node (lf 11142328850567594819598) (lf 1135043456478969976) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16309215443) (lf 8265123228703135580212) (lf 16309215443) (lf 16309215443)) (node (lf 16443547829) (lf 107758515585092) (lf 16443547829) (lf 16443547829))) (node (node (lf 5570224147) (lf 927831143100301328) (lf 5570224147) (lf 5570224147)) (node (lf 65424767508531) (lf 810733698323644444) (lf 65424767508531) (lf 65424767508531)) (node (lf 68725987057693) (lf 9150593972437638709312) (lf 68725987057693) (lf 68725987057693)) (node (lf 14020102025498824900700) (lf 111059801817096) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 10477894764999764770828) (lf 138549404860456) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 516151) (lf 837765192095219752) (lf 516151) (lf 516151)) (node (lf 7315693637) (lf 74773166751752) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 720916) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221798021) (lf 3547567) (lf 101167015591986) (lf 13221798021)) (node (lf 127005875364007) (lf 1116998268757762112) (lf 127005875364007) (lf 127005875364007)) (node (lf 13624713357) (lf 8265006131814288850990) (lf 13624713357) (lf 13624713357)) (node (lf 16040911055) (lf 11945893938) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731940485) (lf 3457393) (lf 990899676335767620) (lf 9731940485)) (node (lf 1466419) (lf 900799095143464976) (lf 1466419) (lf 1466419)) (node (lf 48934106587207) (lf 8043681236124437119030) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577781943) (lf 990902975072010314) (lf 16577781943) (lf 16577781943))) (node (node (lf 1243022086335799300) (lf 783715955829489692) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 135801968418983) (lf 6715425576528734748700) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101304989) (lf 8855419050058031251528) (lf 15101304989) (lf 15101304989)) (node (lf 1007679) (lf 9395404812) (lf 1007679) (lf 1007679))) (node (node (lf 778267) (lf 1116999921649516590) (lf 778267) (lf 778267)) (node (lf 581699) (lf 1008905279020367912) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 945832893937762316) (lf 16040911047) (lf 16040911047)) (node (lf 3178773) (lf 8117315080136474017828) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208351879) (lf 3293515) (lf 115461069619256) (lf 11208351879)) (node (lf 10920724715757726105608) (lf 1117002671837872200) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 13893198023) (lf 9150666020136072118318) (lf 13893198023) (lf 13893198023)) (node (lf 7986896979) (lf 1004411580903374904) (lf 7986896979) (lf 7986896979))) (node (node (lf 5301723143) (lf 3375485) (lf 5301723143) (lf 5301723143)) (node (lf 6863008549520194945170) (lf 9297969740255699828752) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1108007568553853078) (lf 9150449853951027707962) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905708437688) (lf 6051162634893771505672) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 12416376969) (lf 1116982328255512604) (lf 12416376969) (lf 12416376969)) (node (lf 66524816023593) (lf 9150422815860589019164) (lf 66524816023593) (lf 66524816023593)) (node (lf 12986944728738600517664) (lf 9150566962934502342742) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 9445859000902036996286) (lf 828739303156154380) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1564823) (lf 1135006070465912884) (lf 1564823) (lf 1564823)) (node (lf 1630279) (lf 1116994970222805032) (lf 1630279) (lf 1630279)) (node (lf 13282160192310947151912) (lf 107764957872148) (lf 13282160192310947151912) (lf 13282160192310947151912)) (node (lf 3490079) (lf 108862657576996) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138821) (lf 3457327) (lf 7231952430489609371686) (lf 1138821)) (node (lf 303139) (lf 981886984287633466) (lf 303139) (lf 303139)) (node (lf 4899528713) (lf 1117005965339246632) (lf 4899528713) (lf 4899528713)) (node (lf 1639371844329750628) (lf 1004410480049553444) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 5033271307) (lf 3473755) (lf 108864805060676) (lf 5033271307)) (node (lf 1351821) (lf 1080983770423492698) (lf 1351821) (lf 1351821)) (node (lf 1974417) (lf 8855337974269622157364) (lf 1974417) (lf 1974417)) (node (lf 13724936101522781798452) (lf 16375513151) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 9731940489) (lf 123156241842243) (lf 9731940489) (lf 9731940489)) (node (lf 101716973740197) (lf 9298059812248247402512) (lf 101716973740197) (lf 101716973740197)) (node (lf 120410684874907) (lf 9150512907644345892928) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846250171) (lf 747672310840082440) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698111123) (lf 113254932701224) (lf 14698111123) (lf 14698111123)) (node (lf 11585104751532957843482) (lf 8043744272225569259548) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1892547) (lf 1004393985495842824) (lf 1892547) (lf 1892547)) (node (lf 17248952513) (lf 990882084149297172) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2483101701) (lf 3359035) (lf 1062940778773020710) (lf 2483101701)) (node (lf 15369412773) (lf 981890277923381312) (lf 15369412773) (lf 15369412773)) (node (lf 12175328513094792527882) (lf 1135043453861691432) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584211047) (lf 12819152934) (lf 7584211047) (lf 7584211047))) (node (node (lf 15944059559941) (lf 3309923) (lf 129755928952906) (lf 15944059559941)) (node (lf 11745419407) (lf 7084252365015470014480) (lf 11745419407) (lf 11745419407)) (node (lf 8929206034056095482002) (lf 8855446060660679245876) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147447) (lf 1098986074036666436) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161207443) (lf 981891930814890000) (lf 14161207443) (lf 14161207443)) (node (lf 30239992635415) (lf 900805692213231644) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101305051) (lf 9298276011418640646208) (lf 15101305051) (lf 15101305051)) (node (lf 141304224719069) (lf 129751499767816) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10478164982626875768844) (lf 837765199141748782) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1564855) (lf 981880382318559272) (lf 1564855) (lf 1564855)) (node (lf 6778560549) (lf 76972189450252) (lf 6778560549) (lf 6778560549)) (node (lf 3326217) (lf 990899676335603732) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1543577607) (lf 3260741) (lf 11946098738) (lf 1543577607)) (node (lf 1035923583015338118) (lf 1135014321366990912) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1613965) (lf 7896107279136445759534) (lf 1613965) (lf 1613965)) (node (lf 1974385) (lf 882810542271004722) (lf 1974385) (lf 1974385))) (node (node (lf 10537246853) (lf 3178869) (lf 909835982286176326) (lf 10537246853)) (node (lf 32439284424723) (lf 1008885487810969616) (lf 32439284424723) (lf 32439284424723)) (node (lf 48934106488855) (lf 9298059833138968330294) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147509) (lf 1062964968028889170) (lf 8121147509) (lf 8121147509))) (node (node (lf 5838659591) (lf 864780749122306076) (lf 5838659591) (lf 5838659591)) (node (lf 9076653869361651826838) (lf 7896017197248293535772) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980353181) (lf 9150593976835685220424) (lf 16980353181) (lf 16980353181)) (node (lf 2105591) (lf 6789140486433576091660) (lf 2105591) (lf 2105591))) (node (node (lf 778255) (lf 864790088797028387) (lf 778255) (lf 778255)) (node (lf 1630403) (lf 864791188308672552) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 990868890211549196) (lf 15503777959) (lf 15503777959)) (node (lf 3293461) (lf 97867541135396) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13356032135) (lf 3440975) (lf 134152767569976) (lf 13356032135)) (node (lf 10994520702000933650442) (lf 1008919579315667022) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 13893165199) (lf 8264961099116549947444) (lf 13893165199) (lf 13893165199)) (node (lf 7718199347) (lf 13154902084) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745222795) (lf 3506557) (lf 11745222795) (lf 11745222795)) (node (lf 8929061901273685835922) (lf 9150404794865009737744) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 66526426882121) (lf 8855337977568157040698) (lf 66526426882121) (lf 66526426882121)) (node (lf 8389615731) (lf 738665108095533064) (lf 8389615731) (lf 8389615731))) (node (node (lf 12349341846) (lf 95668450738216) (lf 12349341846) (lf 12349341846)) (node (lf 12416639157) (lf 8043645193033766928412) (lf 12416639157) (lf 12416639157)) (node (lf 17248821469) (lf 9150666042126304673878) (lf 17248821469) (lf 17248821469)) (node (lf 8658067553) (lf 111060070252556) (lf 8658067553) (lf 8658067553))) (node (node (lf 2214830097) (lf 900827140072210486) (lf 2214830097) (lf 2214830097)) (node (lf 98531217821735768226848834) (lf 981890277923356712) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8255283307) (lf 122608834625556) (lf 8255283307) (lf 8255283307)) (node (lf 3227941) (lf 120957285662756) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138823) (lf 3309875) (lf 8707691956389057855526) (lf 1138823)) (node (lf 1351843) (lf 1135009371618508858) (lf 1351843) (lf 1351843)) (node (lf 5973286921) (lf 1080981565829988392) (lf 5973286921) (lf 5973286921)) (node (lf 16980484331) (lf 945860936114782244) (lf 16980484331) (lf 16980484331))) (node (node (lf 9597722763) (lf 3244381) (lf 120959433146436) (lf 9597722763)) (node (lf 129753781928076) (lf 1117015863829921888) (lf 129753781928076) (lf 129753781928076)) (node (lf 63228026216531) (lf 8855364995867386429492) (lf 63228026216531) (lf 63228026216531)) (node (lf 16443662517) (lf 891820484734795844) (lf 16443662517) (lf 16443662517))) (node (node (lf 1187977) (lf 819744752043212816) (lf 1187977) (lf 1187977)) (node (lf 101167217918116) (lf 8265123208911926280208) (lf 101167217918116) (lf 101167217918116)) (node (lf 8191345281055680184474) (lf 8855401031261475225664) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727732084845) (lf 97865662087176) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 8043618171440365453450) (lf 131948911853603) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138001260044443) (lf 8855419025868775440412) (lf 138001260044443) (lf 138001260044443)) (node (lf 1597603) (lf 14966390792) (lf 1597603) (lf 1597603)) (node (lf 3187075) (lf 882803388063301652) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630618117) (lf 3522875) (lf 828755795830571050) (lf 4630618117)) (node (lf 25841275035655) (lf 1008911876090257472) (lf 25841275035655) (lf 25841275035655)) (node (lf 15772377291) (lf 8855247898978539700270) (lf 15772377291) (lf 15772377291)) (node (lf 7449960495) (lf 1004418176765280294) (lf 7449960495) (lf 7449960495))) (node (node (lf 1206980094371930116) (lf 3342697) (lf 14764703832) (lf 1206980094371930116)) (node (lf 1581231) (lf 8855139796094808195088) (lf 1581231) (lf 1581231)) (node (lf 16443482309) (lf 9298239976024551850036) (lf 16443482309) (lf 16443482309)) (node (lf 7986667575) (lf 108858027212870) (lf 7986667575) (lf 7986667575))) (node (node (lf 945853788618670227) (lf 1080971122617221136) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 93696104730989123407855638) (lf 1008892084880736284) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980353243) (lf 8855365006862502707272) (lf 16980353243) (lf 16980353243)) (node (lf 1153060609606975724) (lf 8707745983091911983112) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 990879889489084556) (lf 927837191689322542) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1441222253865320504) (lf 1135002771930857512) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 16443547813) (lf 1004400582834143244) (lf 16443547813) (lf 16443547813)) (node (lf 3293453) (lf 120952453791764) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4764852231) (lf 3227975) (lf 8707746006181656166450) (lf 4764852231)) (node (lf 22542605918217) (lf 1008916274136809507) (lf 22542605918217) (lf 22542605918217)) (node (lf 1062970471896088716) (lf 9150485876150976970798) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1974511) (lf 1004418177570586674) (lf 1974511) (lf 1974511))) (node (node (lf 1171471) (lf 3342709) (lf 1171471) (lf 1171471)) (node (lf 92487031319405306755432466) (lf 8043564121643404345360) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 65426781003799) (lf 9298167919530025418806) (lf 65426781003799) (lf 65426781003799)) (node (lf 8658034777) (lf 120952655151192) (lf 8658034777) (lf 8658034777))) (node (node (lf 1237127) (lf 927848736091652124) (lf 1237127) (lf 1237127)) (node (lf 31339772813353) (lf 9150395794262824747036) (lf 31339772813353) (lf 31339772813353)) (node (lf 778327) (lf 9298276015816687157320) (lf 778327) (lf 778327)) (node (lf 2056439) (lf 91268860657676) (lf 2056439) (lf 2056439))) (node (node (lf 1319055) (lf 963869282075574307) (lf 1319055) (lf 1319055)) (node (lf 1459221259681833026) (lf 1116992771199516712) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 8121098341) (lf 122606552645652) (lf 8121098341) (lf 8121098341)) (node (lf 3391773) (lf 101166076067876) (lf 3391773) (lf 3391773)))) (node (node (node (lf 22541129293829) (lf 3162451) (lf 9002893914660080746552) (lf 22541129293829)) (node (lf 90068884532267569981440010) (lf 1135020366734786638) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1843407) (lf 8855274923874838855732) (lf 1843407) (lf 1843407)) (node (lf 16443662515) (lf 14966898758) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892968591) (lf 3408255) (lf 13892968591) (lf 13892968591)) (node (lf 64325255864371) (lf 7600923328666862616592) (lf 64325255864371) (lf 64325255864371)) (node (lf 1549304248486510664) (lf 9298239979323086733370) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 8255332443) (lf 74772696432648) (lf 8255332443) (lf 8255332443))) (node (node (lf 1269787) (lf 98960543219752) (lf 1269787) (lf 1269787)) (node (lf 16711622839) (lf 9298023790048298139676) (lf 16711622839) (lf 16711622839)) (node (lf 942181) (lf 9298167939321234718810) (lf 942181) (lf 942181)) (node (lf 8658034753) (lf 129751768203276) (lf 8658034753) (lf 8658034753))) (node (node (lf 6509830161) (lf 1008913531129298998) (lf 6509830161) (lf 6509830161)) (node (lf 127007486189767) (lf 1135012667535654952) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040960235) (lf 12818513940) (lf 16040960235) (lf 16040960235)) (node (lf 3162407) (lf 8707745998485074772004) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 286725) (lf 3162411) (lf 1098968476817227812) (lf 286725)) (node (lf 15100813469) (lf 1135007172595253302) (lf 15100813469) (lf 15100813469)) (node (lf 8486430125394151096454) (lf 1080973869248479272) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846250155) (lf 1004393987374891044) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731907719) (lf 3473751) (lf 8117477220718175928376) (lf 9731907719)) (node (lf 15772115115) (lf 1080981569252753494) (lf 15772115115) (lf 15772115115)) (node (lf 16175079631) (lf 8265006135112823734324) (lf 16175079631) (lf 16175079631)) (node (lf 16309182643) (lf 1826904) (lf 16309182643) (lf 16309182643))) (node (node (lf 10035172900632860393480) (lf 89619861889040) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 64325255864357) (lf 9150449830861283524624) (lf 64325255864357) (lf 64325255864357)) (node (lf 51133398212635) (lf 8855337980866691924032) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980599027) (lf 90169080578056) (lf 16980599027) (lf 16980599027))) (node (node (lf 3959644179) (lf 105564055535656) (lf 3959644179) (lf 3959644179)) (node (lf 1116998273120780468) (lf 8855337961075482624028) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1892581) (lf 9298240000213807661152) (lf 1892581) (lf 1892581)) (node (lf 17249050865) (lf 8707754992490189996044) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1335435) (lf 3408183) (lf 115459861659686) (lf 1335435)) (node (lf 29139809902597) (lf 927847087293972544) (lf 29139809902597) (lf 29139809902597)) (node (lf 13490495625) (lf 1117012562409111592) (lf 13490495625) (lf 13490495625)) (node (lf 1974509) (lf 1004423674189283364) (lf 1974509) (lf 1974509))) (node (node (lf 13624270987) (lf 3440993) (lf 13288276038) (lf 13624270987)) (node (lf 11142112669538808283150) (lf 1117024662070427760) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12470512451469747699730) (lf 8855401024664405458996) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712114357) (lf 945863680263340100) (lf 16712114357) (lf 16712114357))) (node (node (lf 3422724115) (lf 864770297789153296) (lf 3422724115) (lf 3422724115)) (node (lf 1499191) (lf 9298167898639304491024) (lf 1499191) (lf 1499191)) (node (lf 68725987057755) (lf 9150566950839874437184) (lf 68725987057755) (lf 68725987057755)) (node (lf 14020102025499227619436) (lf 828737104132898824) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 18143888187405) (lf 136347495456808) (lf 18143888187405) (lf 18143888187405)) (node (lf 9224227823600260169882) (lf 9298239962830412316700) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 827461) (lf 1004413776705437704) (lf 827461) (lf 827461)) (node (lf 3293443) (lf 13288128532) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074084997) (lf 3473729) (lf 134151828045866) (lf 11074084997)) (node (lf 88859811084653856798556166) (lf 1080971125838446656) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1810635) (lf 7379562416274619760686) (lf 1810635) (lf 1810635)) (node (lf 16175194319) (lf 14966669354) (lf 16175194319) (lf 16175194319))) (node (node (lf 10537246859) (lf 3342701) (lf 134156257230956) (lf 10537246859)) (node (lf 1974417) (lf 819734300642836496) (lf 1974417) (lf 1974417)) (node (lf 134155184259268) (lf 8855301946572114755638) (lf 134155184259268) (lf 134155184259268)) (node (lf 16577880279) (lf 945866978798223434) (lf 16577880279) (lf 16577880279))) (node (node (lf 1243022086335799314) (lf 85764591607836) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 101717107859607) (lf 7379481341585722294300) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843421) (lf 8855401035659521736776) (lf 1843421) (lf 1843421)) (node (lf 1056879) (lf 1062924286098604040) (lf 1056879) (lf 1056879))) (node (node (lf 270351) (lf 1008913530592428078) (lf 270351) (lf 270351)) (node (lf 1153027620231119008) (lf 927840484519739432) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 843815) (lf 1004410478438940684) (lf 843815) (lf 843815)) (node (lf 3457297) (lf 91270471270436) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10134560903) (lf 3162443) (lf 107764488110136) (lf 10134560903)) (node (lf 3825541157) (lf 1080973869248479299) (lf 3825541157) (lf 3825541157)) (node (lf 12322848423038629232654) (lf 8855446057362144362542) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 8255348851) (lf 12348547128) (lf 8255348851) (lf 8255348851))) (node (node (lf 3154239499) (lf 3539321) (lf 3154239499) (lf 3154239499)) (node (lf 133603213615283) (lf 8264952072126085890064) (lf 133603213615283) (lf 133603213615283)) (node (lf 1108007568553951430) (lf 8043645209526441345082) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140754200477940) (lf 134155384815704) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 12282159239) (lf 1008913529384468508) (lf 12282159239) (lf 12282159239)) (node (lf 35737953542185) (lf 7084387479601361141788) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827023) (lf 9298167932724164952142) (lf 1827023) (lf 1827023)) (node (lf 2023647) (lf 101164465455116) (lf 2023647) (lf 2023647))) (node (node (lf 1564827) (lf 1080962877555081268) (lf 1564827) (lf 1564827)) (node (lf 1646789) (lf 963872580610506792) (lf 1646789) (lf 1646789)) (node (lf 8120770601) (lf 1564692) (lf 8120770601) (lf 8120770601)) (node (lf 3359007) (lf 8117396144929766834212) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 155659) (lf 3326251) (lf 6789203551122010554406) (lf 155659)) (node (lf 15100813457) (lf 900827140340645946) (lf 15100813457) (lf 15100813457)) (node (lf 48933166964805) (lf 981897974504865832) (lf 48933166964805) (lf 48933166964805)) (node (lf 68727060930667) (lf 12819136548) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13490069641) (lf 3277145) (lf 8707809059874974351416) (lf 13490069641)) (node (lf 1400973) (lf 1008926174237950042) (lf 1400973) (lf 1400973)) (node (lf 1646737) (lf 7896107282434980642868) (lf 1646737) (lf 1646737)) (node (lf 68727329300533) (lf 15838576703) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1224996691971768328) (lf 105564055560256) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 11363716797751741530148) (lf 8265042144118633463824) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 138003542139091) (lf 8043708263219759530048) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846315739) (lf 9002749773083725561864) (lf 16846315739) (lf 16846315739))) (node (node (lf 12550643867) (lf 109955995164712) (lf 12550643867) (lf 12550643867)) (node (lf 67623924883483) (lf 8043708243428550230044) (lf 67623924883483) (lf 67623924883483)) (node (lf 1876131) (lf 105012487421960) (lf 1876131) (lf 1876131)) (node (lf 17249018081) (lf 882795691481792532) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1089541) (lf 3522871) (lf 134151559610406) (lf 1089541)) (node (lf 10773348921001831055364) (lf 963877535526600768) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 50033081278475) (lf 1135030259721961512) (lf 50033081278475) (lf 50033081278475)) (node (lf 2072813) (lf 1099000915631702052) (lf 2072813) (lf 2072813))) (node (node (lf 7453250302387237781643) (lf 3539297) (lf 115462277578826) (lf 7453250302387237781643)) (node (lf 11745452199) (lf 1135043458626453624) (lf 11745452199) (lf 11745452199)) (node (lf 14430134419) (lf 8855419039062914973748) (lf 14430134419) (lf 14430134419)) (node (lf 9298276040563618513076) (lf 122608700555332) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 3422773267) (lf 927848735286345744) (lf 3422773267) (lf 3422773267)) (node (lf 31339772698647) (lf 819740897712603164) (lf 31339772698647) (lf 31339772698647)) (node (lf 1567320846489067610) (lf 9298167925027583557696) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 139105067245805) (lf 115457848393736) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10478164982626875818004) (lf 138546787147816) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 516143) (lf 864786790262095912) (lf 516143) (lf 516143)) (node (lf 7315693605) (lf 990896930509520904) (lf 7315693605) (lf 7315693605)) (node (lf 3178761) (lf 14764703764) (lf 3178761) (lf 3178761)))) (node (node (node (lf 882795696314450053) (lf 3178821) (lf 107764085456946) (lf 882795696314450053)) (node (lf 127005338427527) (lf 1116999922857476160) (lf 127005338427527) (lf 127005338427527)) (node (lf 15906611403) (lf 8855301942174068244526) (lf 15906611403) (lf 15906611403)) (node (lf 16040911023) (lf 12819251250) (lf 16040911023) (lf 16040911023))) (node (node (lf 10537279629) (lf 3482023) (lf 1062957271447437380) (lf 10537279629)) (node (lf 32439284441139) (lf 927820693310341136) (lf 32439284441139) (lf 32439284441139)) (node (lf 65426915254355) (lf 8265042165009354391606) (lf 65426915254355) (lf 65426915254355)) (node (lf 16577650871) (lf 1062960569982378058) (lf 16577650871) (lf 16577650871))) (node (node (lf 1237015) (lf 810737553593761820) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 7084360458003596869660) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2072797) (lf 9150566955237920948296) (lf 2072797) (lf 2072797)) (node (lf 909375) (lf 882782497342128140) (lf 909375) (lf 909375))) (node (node (lf 188431) (lf 1135002774548742190) (lf 188431) (lf 188431)) (node (lf 614467) (lf 1080962874132037672) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 1004418175020449804) (lf 16040911015) (lf 16040911015)) (node (lf 3195157) (lf 8707610890496253411364) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13355835527) (lf 3342667) (lf 12348751928) (lf 13355835527)) (node (lf 1400875) (lf 1135017068199903304) (lf 1400875) (lf 1400875)) (node (lf 16040714443) (lf 9298239972726016966702) (lf 16040714443) (lf 16040714443)) (node (lf 7986896947) (lf 1004418177973239864) (lf 7986896947) (lf 7986896947))) (node (node (lf 5301985295) (lf 3391869) (lf 5301985295) (lf 5301985295)) (node (lf 8929061901273753084066) (lf 7084369458605781860368) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9076798001593970114710) (lf 9298023806540972556346) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140754200477880) (lf 76974940848136) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 12416458889) (lf 1116999920441557020) (lf 12416458889) (lf 12416458889)) (node (lf 11511308765289750364200) (lf 7379562406379015110684) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 106390194929471084095537184) (lf 9298140915524447191126) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105473) (lf 8707691942095406694412) (lf 2105473) (lf 2105473))) (node (node (lf 1826967) (lf 837769597188259894) (lf 1826967) (lf 1826967)) (node (lf 47834058006599) (lf 900825483422728232) (lf 47834058006599) (lf 47834058006599)) (node (lf 13282196221107966115880) (lf 107758515421204) (lf 13282196221107966115880) (lf 13282196221107966115880)) (node (lf 3522847) (lf 111061680865316) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204357) (lf 3506479) (lf 7453313359374526644262) (lf 1204357)) (node (lf 319523) (lf 1008908582051905594) (lf 319523) (lf 319523)) (node (lf 5973286981) (lf 1135020364117164072) (lf 5973286981) (lf 5973286981)) (node (lf 1639378441600868458) (lf 891817740586237988) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 2885804043) (lf 3490139) (lf 111063828348996) (lf 2885804043)) (node (lf 1941669) (lf 1135026963804553306) (lf 1941669) (lf 1941669)) (node (lf 16175079625) (lf 9150485879449511854132) (lf 16175079625) (lf 16175079625)) (node (lf 13724936103172250566708) (lf 16376127604) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 9731940489) (lf 734172510832263184) (lf 9731940489) (lf 9731940489)) (node (lf 134702591025331) (lf 8043708236831480463376) (lf 134702591025331) (lf 134702591025331)) (node (lf 138003407855771) (lf 9298086860234290741312) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846119099) (lf 8117315064743311228936) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550627467) (lf 119857706909736) (lf 12550627467) (lf 12550627467)) (node (lf 102816351084699) (lf 8265105201110486532124) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990891) (lf 860285394489851912) (lf 1990891) (lf 1990891)) (node (lf 17248821441) (lf 11140382740) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630585349) (lf 3391803) (lf 97867943788586) (lf 4630585349)) (node (lf 1026919682161262724) (lf 981891934036115520) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12175328519691862294538) (lf 7084360467899201519662) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584211023) (lf 14966636582) (lf 7584211023) (lf 7584211023))) (node (node (lf 1206973497100812292) (lf 3342691) (lf 134153975529546) (lf 1206973497100812292)) (node (lf 16040452263) (lf 7379400270195359711248) (lf 16040452263) (lf 16040452263)) (node (lf 14832787653) (lf 9150593965840568942644) (lf 14832787653) (lf 14832787653)) (node (lf 7986896983) (lf 1099000917779185732) (lf 7986896983) (lf 7986896983))) (node (node (lf 12013756563) (lf 1008895936393117712) (lf 12013756563) (lf 12013756563)) (node (lf 65424633258023) (lf 927827290380107804) (lf 65424633258023) (lf 65424633258023)) (node (lf 139103322218715) (lf 7896134315027861192776) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304224653533) (lf 134149546344456) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 87971467575436) (lf 864786796906020910) (lf 87971467575436) (lf 87971467575436)) (node (lf 1564847) (lf 1008901980485435432) (lf 1564847) (lf 1564847)) (node (lf 16443613413) (lf 860277698176778252) (lf 16443613413) (lf 16443613413)) (node (lf 3178765) (lf 1062957271447273492) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617319431) (lf 3293509) (lf 120958225186866) (lf 2617319431)) (node (lf 1035927981061849222) (lf 927851487487967304) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1941725) (lf 8043681231726390607918) (lf 1941725) (lf 1941725)) (node (lf 7584211053) (lf 1004410480989077554) (lf 7584211053) (lf 7584211053))) (node (node (lf 10537246853) (lf 3195253) (lf 990900775847395398) (lf 10537246853)) (node (lf 63225878470707) (lf 1080943082922639376) (lf 63225878470707) (lf 63225878470707)) (node (lf 65426915254295) (lf 9150512902146787754038) (lf 65426915254295) (lf 65426915254295)) (node (lf 8121147481) (lf 1062972121699680338) (lf 8121147481) (lf 8121147481))) (node (node (lf 5838921751) (lf 878307490923020316) (lf 5838921751) (lf 5838921751)) (node (lf 9076653868811560468630) (lf 8043591149838238384156) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 9298167929425630068808) (lf 1826911) (lf 1826911)) (node (lf 2105583) (lf 90169349013516) (lf 2105583) (lf 2105583))) (node (node (lf 86441664369572614215221262) (lf 864790095440904244) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1663171) (lf 900819985864507432) (lf 1663171) (lf 1663171)) (node (lf 1108016365720617126) (lf 1062926485121916940) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3326229) (lf 7231925407792333471780) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1122313) (lf 3457359) (lf 7305793459875714990136) (lf 1122313)) (node (lf 10994736881380318601250) (lf 1080977171206242382) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 16040714383) (lf 8855256909476329340980) (lf 16040714383) (lf 16040714383)) (node (lf 16577896691) (lf 13154115652) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892706443) (lf 3539325) (lf 13892706443) (lf 13892706443)) (node (lf 1482805) (lf 7084387473004291375120) (lf 1482805) (lf 1482805)) (node (lf 66526963769417) (lf 9150485882748046737466) (lf 66526963769417) (lf 66526963769417)) (node (lf 8389615723) (lf 801715503818244104) (lf 8389615723) (lf 8389615723))) (node (node (lf 12349259912) (lf 95662008287272) (lf 12349259912) (lf 12349259912)) (node (lf 136901614297269) (lf 8265006121918684200988) (lf 136901614297269) (lf 136901614297269)) (node (lf 1153045214564941984) (lf 9298276023513268551766) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067521) (lf 115458116829196) (lf 8658067521) (lf 8658067521))) (node (node (lf 4362346525) (lf 963877534855512118) (lf 4362346525) (lf 4362346525)) (node (lf 98531217785703672605851654) (lf 1008911876090232872) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315742795) (lf 111057050353684) (lf 7315742795) (lf 7315742795)) (node (lf 3260709) (lf 129753378816036) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204359) (lf 3326259) (lf 9002839861568947552294) (lf 1204359)) (node (lf 1368227) (lf 900825483422728227) (lf 1368227) (lf 1368227)) (node (lf 12101460469257547055112) (lf 1117010363385823272) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16980484331) (lf 1004418176631062564) (lf 16980484331) (lf 16980484331))) (node (node (lf 10403029131) (lf 3277149) (lf 129755526299716) (lf 10403029131)) (node (lf 1433647) (lf 1117015865977405536) (lf 1433647) (lf 1433647)) (node (lf 50033618214931) (lf 9150512901047276126260) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980582645) (lf 1004411581708681284) (lf 16980582645) (lf 16980582645))) (node (node (lf 1319057) (lf 878301992559493136) (lf 1319057) (lf 1319057)) (node (lf 1098979476296319140) (lf 8855419019271705673744) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9224371956933029675162) (lf 9150548936441364922432) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727732019293) (lf 7231925392399170682888) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1286173) (lf 131952334995496) (lf 1286173) (lf 1286173)) (node (lf 855786745484361882) (lf 9150566931048665137180) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8929278100447367282850) (lf 882780300131205128) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195139) (lf 891810587452260372) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483200005) (lf 3350935) (lf 107763548586026) (lf 2483200005)) (node (lf 56628003282983) (lf 1008913531800387648) (lf 56628003282983) (lf 56628003282983)) (node (lf 14698504331) (lf 9150395804158429397038) (lf 14698504331) (lf 14698504331)) (node (lf 7449927727) (lf 122606687289382) (lf 7449927727) (lf 7449927727))) (node (node (lf 86321394720907) (lf 3178861) (lf 15838576728) (lf 86321394720907)) (node (lf 1433745) (lf 9150287701274697891856) (lf 1433745) (lf 1433745)) (node (lf 134155184259268) (lf 9298276004821570879540) (lf 134155184259268) (lf 134155184259268)) (node (lf 16712130803) (lf 122608834773062) (lf 16712130803) (lf 16712130803))) (node (node (lf 29139004465171) (lf 1116982327450206224) (lf 29139004465171) (lf 29139004465171)) (node (lf 93696104730989123407757334) (lf 1080949679992406044) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14832853149) (lf 9150512912042392404040) (lf 14832853149) (lf 14832853149)) (node (lf 1153060609606975708) (lf 891787498916200456) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 120956816408716) (lf 927848737299611694) (lf 120956816408716) (lf 120956816408716)) (node (lf 11806492703664705568800) (lf 819754091852234792) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15369543845) (lf 12818939916) (lf 15369543845) (lf 15369543845)) (node (lf 3326221) (lf 134148203937812) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2617434119) (lf 3260743) (lf 9002893911361545863218) (lf 2617434119)) (node (lf 2751782949) (lf 1008916274136809539) (lf 2751782949) (lf 2751782949)) (node (lf 1695823) (lf 9298059828740921819182) (lf 1695823) (lf 1695823)) (node (lf 1974509) (lf 122607492595762) (lf 1974509) (lf 1974509))) (node (node (lf 1140973579) (lf 3252619) (lf 1140973579) (lf 1140973579)) (node (lf 102816619602099) (lf 9150368766067990708240) (lf 102816619602099) (lf 102816619602099)) (node (lf 103367511432038939215151126) (lf 9150666024534118629430) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8120901689) (lf 122610311200856) (lf 8120901689) (lf 8120901689))) (node (node (lf 1499287) (lf 963859940924637212) (lf 1499287) (lf 1499287)) (node (lf 66524279136309) (lf 9297969746852769595420) (lf 66524279136309) (lf 66524279136309)) (node (lf 778319) (lf 8265105228598277226574) (lf 778319) (lf 778319)) (node (lf 2056431) (lf 747674509863337996) (lf 2056431) (lf 2056431))) (node (node (lf 1564833) (lf 963869282075697204) (lf 1564833) (lf 1564833)) (node (lf 1459205866317692932) (lf 1135007169977434152) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 7584129065) (lf 122606686879764) (lf 7584129065) (lf 7584129065)) (node (lf 3440925) (lf 7231952429390097743908) (lf 3440925) (lf 3440925)))) (node (node (node (lf 40133315338245) (lf 3227987) (lf 7453376419664914595896) (lf 40133315338245)) (node (lf 12550791339) (lf 1135020368882270286) (lf 12550791339) (lf 12550791339)) (node (lf 1974479) (lf 7379562419573154644020) (lf 1974479) (lf 1974479)) (node (lf 16577880275) (lf 13556768842) (lf 16577880275) (lf 16577880275))) (node (node (lf 7600842263877932630150) (lf 3441023) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 29140480991253) (lf 7896071233846752313360) (lf 29140480991253) (lf 29140480991253)) (node (lf 1549304248956297288) (lf 7600959383852160712768) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 8255332411) (lf 1098953083653881864) (lf 8255332411) (lf 8255332411))) (node (node (lf 1946378259) (lf 100059182333987) (lf 1946378259) (lf 1946378259)) (node (lf 12953526453) (lf 7600959364060951412764) (lf 12953526453) (lf 12953526453)) (node (lf 876647) (lf 9150666044325327929434) (lf 876647) (lf 876647)) (node (lf 8657969249) (lf 134149814779916) (lf 8657969249) (lf 8657969249))) (node (node (lf 6510092321) (lf 1080963977066709046) (lf 6510092321) (lf 6510092321)) (node (lf 127008023060679) (lf 927851479636181032) (lf 127008023060679) (lf 127008023060679)) (node (lf 16846266603) (lf 6376062996) (lf 16846266603) (lf 16846266603)) (node (lf 3227943) (lf 9002893903664964468772) (lf 3227943) (lf 3227943)))))))
set_option maxRecDepth 524288 in
private def p33336 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd521abc3b506ad0e9e1d983a687430ecc1d0439f87660e7a12bc21f04ad094e10f825284b3087c12c42ed84460bb2178c22305e112d61ec84b484a3087c128440987aa1022277c56509dd13b62b284ec89d71594275434f876a0d3a1a9c3b506a50bd611182f485df088c17742f384460bca145c2210515102e1ea840a880f0f54203440387aa100a202c3d50809139e2b284e689d3159427445778ac215da291c5630a45147e2b1851e8a3b158c28e45218ac614828f0c3d523cd46fe1be91e08b3b16748df5185843a461288bc565222d070611181c0a24f0ed48935203902210a2900c15f02e509562ea82548fd31fa40eb51ff80820f8a8fec129239947ee2c986ae9007239440151c582c247140b9482991ca20a28fcc27f073d47de0c781b6a3eb094412980130b0e08da8f9c04123e31a4c8f7c3e310ae236a8f6c127239947ae3ea88daa3d301a403a8428a3cf01d42ea840aa3cb088c386870705e903e607c80f500590f8e1e583e2a3c716540119158a3c30ed4362815f06a5477e2ac87830add15262a48576a1c3065c87051dd82c2471a8edc183035d03c60cc80f103e147660fc88af035e1f9642687e4a38307fc8e051d78e1a0e822b9c5590ae5190e32286430b3d47561da815f069d474e45388e391ca238a8e8cef91dde06ac79951cf8eaa1d7439d51cd879601040a4917f07c5472e1ec83d3098947260c680c5036d471e2b286cb07fe13b28e2c565102246cc36584eca38708340ba51c18ab21e0c2b7914f078146fe2ca802304ad0e8e1d983a2a37b08342bb51bb8bf2024c2c28279116e203e41f880e82e305c48dcc20103c606ea8dbd1b1236546d60cb83a4a36701a412b51b18ba6173c3b642db84360b6a0b8c20102e146be38683a2878f1e2c1e351ad8b8a01642f78083117722ec3d9c8a10f6546ae1d8820b078d1eb607182ac8b93172433783370b0a09243d688b6874b0ecc1d251a987661c341d251a78ee21a3439451a58432024c13a51a38c9e192c2cf51a1899a13f28cfc219012609ea8cec42908e6102a8cdc41b082a4322875d0eb0851466688287b6a32f1d743a986eea32b1dcc394519382c213aa880c3cf0bf644048c55191807a0f928c7c1d903c605ca8c6c3b30cf219f41d0518b8432026c13d5189a306461e33d84c087cb16b41f2479d8b5a17e41e58219012600f43ce48579142215a0bcc1d903c605e28c2c5bf009a08da8c1c5bd0d5d460688781488fab22843ea5143879606ac88e914322ff21643ebc83f0fad45f62c885930e3143b62c4858b0e3120462ea90ec90130ec43cb8211078d1ffe3c587408f8f07f43bf85590c720ebc0718389114622a447d88cf0fce204447c87c7119a45ec156810b021a196c13785c700ae024c01885f90b4609ec40688091142237c3d388b30ffe00442c2824902a21ae40eb875102fa1bcc1d2517b8c720ebc07182aaa2f31ddc1df51778ab21dfc2b85175852a3dc28b9c5af0bf20864049913304f245c688287f0a2df0f542b385650815206e04d827882f723a440d417782ee076c0bd516d827612d219ec3ad067945ae3d88850a1bb0ea486e43e1806e0f828b4c3d500de03f42054255843e01d415b8254a2cf0d0487651659082458e47d8810a2c322948afc8f10fb945760b08178a2b71c24383859ea2b3087c12a50ed843e43b28abc3b1078d455631c823b0559454e38784b10a3d45462ac81ff21ba15c48a7c849115722b4455514d82be082c1bc8178a2971c140c48392a2930ecc38a86430ed9451e2b183b30e2e1db28a2c69f0e7d0706343813b05e106fe0df81d9038144d62c291350c31450e1818127029545062e5806307f144fe3f987b191d61ec2378c70d0ed91bb637887550dd944f646087f4a27709a411751398e46186289bc85b109d0f761e583dca26b22fc47488b0845b08541165133842a00ec11951318bee1852897c3cb07c944b62fc8614a25708040ba512987c21864891c8531183237c4604807a246201a3d2c7a511b21a523cec27b100e1e7442783e4a24f1b3c0b58352a24b0474048486790ce448e474884ea24304a40a4511f90ce23a43f8511d8b6201041f2511b8d0a1c5c17951198b660c2c11951178d9e05ac275511583f2075c2b787e711f6228a889c3d10cd204a425451118296443e3fb87d391921f4a886c1d7112623c43f4510b90ce23a43db461b835602f230bc70b0a3d15ee30d857b0c2d44262fb861890031c541d044e589ca1b423a2c5670ca211e23a1c7430ea61d123d6c7ad100121864508860a20f23a4433485b8f3a216a7e9c5f90bee3f4a882c8e9100d001e00380030bf209e2881c16103e122063d28880917317141fb47a18f4222e2880c43521ff1ea440650fd8c3221b643388e9117d1ea63d4886c8ffb23a43fe50fb91be202287cc5c70bdd43de08790f5915243ce46787c682cf05940b4802c82c7059c0b1802ca1e305740ad802ca1df038c08650ed80ea095a1e0c3a907812f76876836906b60d9c5ee50eda1da33241ae8bfaa1db0d7c1b58bd4a1d7102423d840aa1d3076c0f181bca1cf1044872c41b082e3cfa117c215045d438e7b18f5706023dfa870c75b0ea60a141d250df80da01c40f843df87960f7a775ceed1dd600c401a8f4a9dd73bb477a803b1dd53bb60198039007e3bb286ec1ff077d) (ReplayFast.packedGroup 6 0x4a948d68c8aa57314b495bc7750ae14a9645490f31146458c071863924db1eb4132810c9963149429487410e1632c2907caeb197632dc3c181f5241a492429285291092211c65888ab10f22334385857324da4a9464b80b108f6483a95ac6fb0729440e2b29102a5671ddc1e0872b25632364421520fa41e4a22957c88509c14ab638592ab83224972954c1ff24192346468865aa54b2bac65d8cb70efe4a9464b83e708f6327c31b80e508d2196c21592a78c1a1172952ccb724da13c43ae8ca9254712ac8c940d781ae06e290cc77f24324812935c70b24d54a863fd8858a53f43d42b9529da2c61f0294dc16306a94a66077846aa4db32dc20684f124da126293ec1f724f9148e38b8522819b05fc0d740c1819a0304016529789e24a561f792938d7a055c27052918df6060c1d5852d0eea07e42ac88a3114a20d48af88d9072a0e4c0d781b10e561ca448280930bf219ac0938615117e44140bd87ef04f20b6c35d863f11614a3e0af8352a46318dc918528d81ca1054235528b81c64a261e0923f02154a1e31c924b250b234c32d5283a2be1fa23f2c7e511ed4a0634d873aa4ff123423f8c97193e02048a1527d8a5a483293dc1890a1949e60ee81eb02e549de0af8354a4eb01a48ac5273a43215c2938c777078149be0c88520a4db32a421c926b8956146a934c63708d1499e040810ca4cb17542045263830a14ac930c6f90a19497e07282690219497621c8520a4b744f430c523783f248da92cc19101b6495e10081b8a4ab034410181b8a4a710e4928c19b0e2e1482927c76509d949360fc8570a49707dc924c7810781491e24792458bca325a921c0e507824906086923f8f92212291ec783078148ee0238236a47318a4354873a88cb10ac1f68464a46f48148b081b0a46b22ac40b520d8f064832919c17702be0e1a918c0e508d148be31b83ef08d5234e42588d2841f083c2a448d191a215ca916c2070aed48ae8e28090a45315c4468c8ab11a1489e43887c0a44b1904156522391022152910c6f90a15487e07287aaa43b052c00780baa43715bc90cc72b242f23644525215a40a484e87a810ca42303440dc520f81ca327a906c3c1109222ac2b8520b90ae1faa8fcc80f0fd947c60c88cb0a38b019403381f0a3771e9c3f550f7a1ee48128dbc1d7116946b615e8c3ea2f316c48f851518a4a13228a2c20102e5031e063802ca2870394086513982d61b3c88b84ad06ae04ec17951298eea14b42b75119907a22ba88ac26f0729440609d868705e5241639485ab0e551f1e1d987c6920708648dd49018ab2445247fc3cb225123f610f91c48b93085c2e448fb882a46b2478c21f236d186e01c861a91df16ac89c48eb87524542474c3b323f115262b0854881e3158c07848e5813644023d6c3af0f59237e1d4917887cb0f2c1f243e187960f82467c0412285206e2fd881a91730f3445c48ad807e4462450c785228908ae10a822a85570ebc1554277843209da13dc21904f509f610c827c84f3086413c489783f643ba2b8c5590ae10fd61e683f487f30f341fc433f875a0cfa124c2170491091610b8244848f085c123424b842e092a156c3af05590a9e1d782a6886b0f3c21a433b875a0cea1c8c3ab07210aa61d782a8846308541184275843209d2119c21504650b7610d82dc877f0ea41df43bd87520ef21ddc3a90775213602083de894f0f4425343f7879a0fda251c3d1094512961e884a48a13156c284450d8ab61432234c55f08d11f6642687d890972134425483d909a20f2417c84d105d206642688188f9721343e541d7915a075a3f1c8ad0fc521e64568878907f22b444b47c9915a1f220acc83f02b1004641f80108ff720fc3fd47bf907e1efa3dac83f0f69207e41f881e8f4f22843d347bd91421ef2466c8cf119921de4678876902b233c40a4805919e2012411c8e510452216472888490cb239443248d991e223ba449c8f1112520de4788836916323ec45847ab91f61eaa448c8fb1121220e47d888290e323ec438483591f620d2412c8fb1049232646488d8913f232444f488f9192223a419c8c91065227646f889c90d3237c43447b991be1ee2446c8eb111920c647588308fdf23a43f7479b91d21e6a43ec8e910f91d46480875091f324143a848b791fa1d4245ac9030ea122ce47f8750916323e43a84585916616123f7c8b10b091fb645b85848fd722d42c241d78fda075a3f3c7eb03ad1f663f781d68f571f9c0eb41598fb20562008c7ab00211e9e3d380108f471e8c008479f8f3e00423cdc79b00211f760fc85590ae2229447887dd030606bc47786fb0e52228c47d883506060e4a904c46d08850e4e1d58392872b0eac1ca450b8ab6142a26fc55d09bd13862ae84e088cf157c23344658abe1192235c55f08d510ce1e78432886f0f3c21b4431879e10c2254c3d1095115be2ac856e8ad715642b5456d8ab215b28efc1ff23bd475e1d991d68c2f158c30b43c787620f1a8dec561237946ce10f91b2a32715948c951af876646ba903c37f2355459e2ea9166a40b07f48bb50dd8f0643728c5c5fb231545b6343916ca23b0f2c88e51e78b5e44ca88dc2232235452e1d5914aa2830f348a051538ac6454a400c3b310010aee1db82ba846f087411b44798ace11e228dc5630a35110e1eb844286a30ed41a84355876a)) (q (ReplayFast.packedGroup 6 0x10da89ed13d0c294ff620a93fca82b0edc1d882caa827034c1655411812a10d2a07c5c50bd9503633d859ea817165c1454ed982520ecc1da93cd05ea19f476c5409824e04a470493cd1c39218643087ea900f201c1f14e138b52169c70954078f4217aaa02c5970d5d4ebe1da83b1275d500e1169401a58e17aa5e8c04317a14ffe1d983b5076e4ffc1284bd197a208c29ffc01f05ea164c12953fd80b2020a72ac3b3076a3ad49e28e54a7f7024c05b53f9882a01649fbc03527c94fd630480ad05154fce42c87b501054fc63fc93ef8f66020a9f6c5f90fdd4fae2fd84349c6b38d49ce93a0a7bf169418193dea7d3220442f53e78abe03bc0eb53e581064f8e3d887f3045d4f8609382ff221d4f7e33593cea7bb1d8c0f384bb097a147a12cc5d500ea09629edd12f275621629ecc0950ff21ef405d43f58b8a0fd29ebc06b08114f5604d85fb086d4f4e04a80baa7a3215c89753cf8db21a4a9e6c3b3076a4f2e09d868705e94f2640c88f8a78f05248f58692a78b19f417753c3812602ea9e0c5f9233d4efe3dc87f4a77b10641f153bb8db22baa887c149221e08aa9dcc4150b8a01641fc53b7807e05248878230a6db010c9b653b58cea04c425353b38faa05229d8c017046d4ebe9d38386a75b19ac34953ab8ff608ca9d4c1ed03be05d29d3c75b0ed21b9a9d2c047274716f411b53a183da077c0b9539f870605d29cec3b5076e4e6e0348250a73318e432d539787561bec458539583ba0794999539382ae1af4167835b067a237c4128840a7231e04944c1fb25114e3e02183dd254208ba965c68525954e3635a82cf06be0cea9c5c6fb0e554e2634d86a923454cde10681610aee1d54276530ba61610a2967c0ef259d4c9e0b08172a573149c37c877503f24c9c95c488783fa039499b857291070394443888310ee228c235874726e94e1e02b803722d7020c8b583dea70b066c38b851ea7071e1434f86eaa6531dd4994522d8a961e3c916408b831a062c043c08b010e00b29c0d23f077d4dfe0c186fb07254df63668356a6f71dd42938570a6f31e3c9bbc5470aed49fe0fe927ea6eb07f42b953738d7a055c19f53718a5a06c29b7c837116d4db62da83e2a6d7485c396536982c600b41708352a6cf18dc32d53658d6a0cfa9b1c5e118554d862f08c34a6bf4d7c9b084f31a9e149c6ae5361970214b46a4535f89ee13c46b685271aed4d760b584eea6b71be493953598d661b829abc18b036d04d609c813503e133ee37d86f919f54c5e0ab9316a6ab0e549a9c83710854bde97b83e2a47b07fc91e53518e0a49ea956c541255949b60c791ae991722c464547e18c72038c3ed87e122c643cc936534f81ca07d495c934da1ea042a9a5c18f248d4d2613f83a4a68f055c35e81d7105a0cf264fcc9f02154d1625584eaa6774cec0ca82eca68716dc357534180ae092299fc4b309814cee0e0933b05dd4cf60fc92b8a6771a1428f53398eba446c1a9533788d24cd643b88a8a667036c0db5331859e452a997c2cf07254c960ab9324a65b05ac276532b82c213b2994c56f264f485c39453258aba0eac35e82cf26470cf4990c82f11f14c7e07280e318c54c7625a84c6a4e71dd49395315a62a12ac3ae851ea6370f641eb851ca633063c0dd40c78aa2078c0ae815b24ae035c06353178d7a0cf298ac4ab0a3a13ac21f8166a62710fc0cc8520a55f4abc43a53118fb221ea987c1570d7a46da986c19503e14c2e03b810ca613489c08653078a76494a941d283035d4c1602b85c723751f7629687dca60711ac23485c5258610da980c4ab222d4bfe0c38392a5fb02dc97dc7bf10b14be613d8057027f1e9c40640cd827e033297bc5ef25eb1e8442852f38ec61d02966c3b325994bc690b856ea5df126c262525d8e164972976c83f030a1be40eb84d10a154bae816825d1fed083e3c4820ea5d3221445352e78a9e1ffa972c89311494b8e10081b6a5c348fc86e52df87824ad60d887e3109149fe072810a97a34a841f14aeb95d60b1c5e846818d021b42923c27f235132fe0c192b49977062c0c6802c97a332ec575924717a132de0c881bc993f43cc3f34c8b9196196a5aec7970aed2bae5758b5d0a9b153496b4c3f831e46a2575caeb197e0b0461f8bd1058a322c65b81fd08fe49fc64f87c121e619048b188470f5a098c86e51f18402463c0db4cbfa3e232fc5ae92dd81b64b6e2aa81bea5b31d543ae8740a5af036c0df52bb85160a728f8ccb715d607f45ae80db23e20af495d8c8aa3e332ec5758c3f059607f410291f117a24b569529204a5a71ddc94452d18d8e1db2967c64108d14b3638883a325971a043b652c98c820aaa963c7a10fe54aee95d920ca58b21244558572a5871ea43f552c1807a02ea95fc71507494aee10091f0a48b12ac28f875d09d547c6292852723e206f2907c70b0a6e1d028d6c15f02e932c61088ca98f12152264bc1f525224ae25aecbd116ba1244245924519752d765ae8bd115d607d465b92bb197e46b4246847f0cc2197c93f8c97193e32c43e090f301ca21c445485710ada1d1c3c184f108d6322c65483ed0a9e0584276875d0ffd46b65758bd1196e4aec65f91ad241e322a95ec765057546b665d8aeb17a24aec65f878b235a18bc65851ad8efe07d42b892a523594aee0fa92b9115243cc93f8cbb24fa) (ReplayFast.packedGroup 6 0x13345ca543f9cba398c26684a5287e13ec95c86189ad704a40938e5c80bb38dc9b780771cf2381ca4885a700820f8c42a888f10b21f5c427885b023a017426694611b2a38fc6b58e1f1cba049c17f91cc9ad738fc6ca949f024247cc8e64c19829a051417b8121024e4e94a4f8e5d1c3e19f41788305068239ba578c50b0e9a1eaa02ece070af215942b183f909fa13ec006806100ba1b7436b86df028a07e45788529091a30642f18d6a95e307bc2b281e111d615c445388a9105243cc19f810d15e22bfca50c37902e9527e2b28563293b19ec25a549b8cfa1aba888c03f222208c2a2ad17f0295389e6dc81ab1c4d510e1828230a79b16f418d82369c7f0c5c71f51f39ca60bfc7084e3f8ec207a433e834105e20bbc00f8e3ea2e3140ca219416a2770f9c5bf4e618a562e5a720c215115a45c440d4e3b86163a6c7438e7903de07840ba8e0708260bfc17b876103d212ec25e8e3b0cfa38dc034834105de38fe12882af074938ee2b281e103d2398472e84cd1c76396c22681b91b7a06ac2138b809c7715942b18e3a9c7b0f9c5c04e3b8a06109c6a14e33806a44ea718c341070d381e9b78e7d084a52526cac31b2749160602293cc8af3170c2e385c51c7e36548b78deb0b8e171471f8d950af20bdc2e18e3b0b02381c91d93a50b16390418483031c6638f4718458185fe0c1471885811c6539b625a84c49c7f01dc9b74e3d9c7638e61a082f1003e50c2718c5650ace38c22bcc5c50b8e15e471f4ddf8636461240ec269046115e62e285c7103a39046ef8e390af237aa6efc5c50b8e20747208e6d28c2170c0f781e102e60dd4a3791b31c75160603494308af31b642bc8581082e47ca40ec5c50b8e15e42b28563103a38f425d867b1bbe38e425a8417277704848e64dfd9bfa0b6a40ed455277616ec40e949b1c0e013411b47cf8f621f3aa4dc5c70b8a365420e8579006a09a411887f90faa1ecc041800d29352076a3085c50b8e16042e1946f1c7646cc0349431064e461472c8e0702620b6c40e87d5293737aca4cc03f029151569dd94610b8a171c2bc85810b860c6c18b8e071bbe00fc09481490f9a1f4c0bd87f7046209a46ca946f1c763964a2a91b2a77715e471c841723fa377a718ce5923c238c271ec5650ace38f48f08eba9b4716f418c923a9b2b15942b38da323c23652736c6890b8a171c3ac87670dce4eec71f4e338aca159c73691e11c654fc601a93f0a7cb015c9f254978ffa1eba703c5650ace381aa4ac5650ace514aa49c34105dd524620984111d5d43de0fe90f6a7db08642d193eca917522c5d3548f81620a72a46c8590f7e4feaa45cd810a52361aa44d2f507c551eea3d912ea90f106c1f042478b8e015c1328246a27716a489d54858b5208baa41c30715d5381e2e385c51c0e478470c52fba5f60f8aa40d46f26dd37d6a3781729bbf15942b385c70b8a377c8f08df49d732e242948d549b5736aca378eba9b4f369ca378eb8a6234c44234543f8b0615fca1f547f81ca07f494fd29f021938e62b285670b8e171471c91e11d3d51f60348341055e0942762c5070a0a46da71fc5650ace38fc8f08ebe9c8315942b38e4123c23b12899c5a9226551ee42c87bf017551e69e192fb07c951de03185cb07ed2e5633a84a6971f140c5c78b9507de2e0aa3ac7a310d250daa39c42528a545be035916ea8e31f5c0a2546f8aca159ca3747a58f4a2152a37c06b08461012a36c59305e150aea15885889b302b4304844288c319f417940ed89b613642318461236d03a607480ed0f3551ae9588726a8d315942b1916ca243010c89054678d561cfaa32c14928c747ac34a546183de07840ba52c981de4b22a2fd17f028951764468850a6df07bc0f08172a5cf18bc97353318e0a4dbc998545b8f020ef2a2cc1ff0f061be429388df27c74ac43944085a7c60212a2bc4f509ee306a8b6c3d922d916e62dc923aa8ab0c9c16d545380d61012a28c7750e59513e38b819b074951362fb941b8b5a506a932c07524c9512e3c686ee8de31e1c3785449a5ea17b2a23c4170b4e1b7c13185eea79f16949e7544580c6091aa0bc095282d3c0e41b83929def3bdc18083031de93bde77b830b1e05510e2c184a8a8831f4c3dd543f894e00341fc543d8e16146a963d2c7045d50ee22f9436a873025405b5437812a50caa1ac5c5082a01641fb54338bee10d2a18c34104ad50be386873ca683171c9a0542d86820bc2a15c7d7029146068c091e6a853103c1f1535d8d9e4d72a13c0950bee43f421a541f807600d47784e0f850a065c1cf4dfda83e08ca6f6ce0f1bda39d47278dfd05fe379a6fec0430b6a08cc3fc885707c61f547279425082e37f2a12c1270291508e3c18570a84316d40218232a83f05ec3f852df83ee4b7a9f3d3e711690ca6194836ea7b716d402193da91cf212c473541d9192230a969c77d0dc2443e473884b077d3b663be83be9d6b038c752c1fb25a537b66f68e0f052a36fa735c7fd048d395634991eb029537b61668e351d4a16d42d98e551d6a0bdc18b8e6b1bda096c01f8ed9221d506e89791230c293b660908ed8a7a30ecc1da867d062e0bba9e6c11701213a9675280431c6a097c890c22f27a21fe2752c2cd1d4a0bdc72a830b1bd93a9671a825f045a1fe43ea93cd1d4a37b401f9120a83317e447754178a06))) (q (q (ReplayFast.packedGroup 6 0x562e2938b74ab133e8c82682ff1fb9561e0ff8572ab0b18bc3ff55838c56167aac0c8d90e4914de29b873aaa930b7caa483a2aaff1dd4a5f557d8dc2356aabdc723079a17dc89a4e6d8a7639b2abcd10109814a063af8757250155de3b88d2eaa3300eca8c5575a102104483c52f18a5a4bc2ab9c285015d55c62309101098955be2e6840aaadb19f4178556b8ef61df469555698a52349a648cc991926149c6485567a2da130aab2cb5716b2149c5af5563882e10747945561a136106c798555f8b9a100aaaed0751f460c0c826555b8ebe1d5c34d873caab32df42948d28aaaf435c20a8f44aa8719f4aa14a6d94da554eaa9955709e62962536ca6d153d555e27b9552aaab1df43c08d58a33b46742e68428973313c45cc4a6d951213c45365553950a13d4530553189ee13cc68054ad8d5252b295ac1f7256a54c2aa8c67d2305553e04f809d03e155361679316983f30b42788c1e9aeb552c6ba84f11ab1552e27b84f31a8d55260f18352aa8f1304264867b0d5d55161ec83d3097d550ea8f84c4aa8314ec28d553f83b246baa9ec18503ad1f9637c852b030a1f92a9dc529030a2402a7dc52d29f64dc2a9cc53b0a3d54de11d9372aa6b21e4424553387de15cc99a9298aa6307dc1df551d86ea5472a97c5930b2e194a3f2c1af0fca469aa96c83b07251b863b881f90dc154ae1f384c8aa5315440df5527843e088c1a846e18a5a1a34370856eaa4b4e5c37d864d91da1ca2324c64d0c91548e17383a2895b54842cf4169895a13ac2738169080d54861ec83d509cd547e11183d90d0e167aa8ec2e3251d3f6e1818fdaaa371c140c4850aaa3316bc11755178d0e1312a8ac4ad2325544e2569116aa2303fc0f8550f83f22ad2a86c5410a411b8645388a511c62364370950b8e92469a787cf0f0ad94abe0778157255d542637c81850e521f940d752f1a5e24e2a957c3ef0d7a4aba937c129222115162a2926ea663156c99855078f9220eaa82c77b0ae5540e012801f01fd540616f9126a9ff05ac1ab4f918ef61a349b54ef79f22105477b44df82ae137a9b5c52d26d64cf2a7ec7570eca1b9a998c3ad266147668ec8570a9f745842b754f98ef630c2787d16122653bde77b8f0ea9ef2364a285321875a1af49909372a9eb076428f52afa55e11aaa79c52d23bd1ec60f183568f3f1ec43cf4f9f8efe15ca7c8cf9f1f21466e414833ea1cf466c87354f1808644ba042c0350109467e882919ea9df1c7445854ed82d60d52a75d105277917ae2e285ea9f0f010c1184e6b9cd61fc27c1cf8308223e1aa22c5cb28894efe0fb88de9e47224c4214eff888a114429040038076000c9df822e9def089477b8eff05fe3c8a0dad11f086d06ce0d981c3036953a601f822ea9cf151c5ae47dd8eea1f7297ad2f507b953961b28cc6a0072fe41b18bda9fb301c412b4f91a0063e441818fd8a9c744041ab54e183360e9aa6fc07522b13c3e77b8f0ea1cf439c79c54dd8a7612ac25f54db8ee21a343705001a00210447fe54d583fe5352a6cc0331e11535e1f784e0a3bf477c8a790dca9ab1e0c05ed2c521b902e609a84b4800702f400180b8a3a7474c2b954d382660bc2a68c06b080d533e09b82f0a89351241f14e3d824e38f28c0c03b23014d1e2ae934691ff16b447f4fbb83f63eeaa66c041225d50a601e9428a6b7149c9ad53e1807e4f829b8c1f926e14e761ba91ac818f076c06352878f024a1a945c1fb251523c69ce88f0a99716b41ee54b583f252d2a58c1fd2961529629494a4903b16a440e54c9807608baa21c03f28852e3e2d38b8e8de30ecc37854478b8e511aa63c03d225d53162d6910881af154406b52398a9e48e2906c1fd241947d610e91f4a2ab0ebc8aa534184ca4d02a0fc043283d49c60fb9270a4bb150492e52ab8a864aaa8c8c3cb2321206e10c881a915b085445652078f16481aa43c5a7290d4ef604985f904f14cb62d893bc86531b3c996425b84b60be419452198a5a4862a61c6b50679530613f944ea97f15c499a846aa97b01cc20254bb80de07c2830c0e508cd3eee1dd91650f593e7e7cf830105fe3eea7cfcf9f06164182a5cc25f1c69437e8d890df04ad52de96582f2a96b14a42b74edf89e63b7aa59c89d10fd0c461678310a51b18dc07288490f9221e4946810c8c9319242cf54b181c64d3490248eb8f0623aaa57c0e50c6e11aa5aec21116b952b63ab875f0e7552ae3c286e681e308240788087261b158c98654a9840a455aa53c6a70dd952960c29132a94707e40d7549f83fa4dea899c1f903613b7e3bd93589c7b19ac16d4e3b8ac2158c6a58b830a5a354260cc30b0606382a5c7c41123fd017670381e103d2017425d949f1832374c76884bd037237ac76f81ab0aca158c2b383e7088a2e3c7654c1980ba12f47468e070826527c02e8c19099a14942b281e103d238ec0dc8e3c9c7713342b085650ac60f9c6a185291a8930669b7949f03c2017425d8dcf1bd606ac01c83db1c6e07bc60c87d30fee05d46ef8e1f1c7644caa4fc45500bb01746f5543f899a4ed271fc1190931017602e8e86972b0c5c178405d80ba38dc9b780691cf2381ca4885a700820f8c42988c110aa223c42c87d7109e21f442d868903de15840f08567023a126404881750cbe005c023949f1c7e35ac8e68b95287e05125cac2ff1c3e) (ReplayFast.packedGroup 6 0x51445e85ec859330ac5fb820b02e60b2403b810d15a907ce1af82cf03e5209641288352b214ca629681f92651593e35186990b3d593633d9192ac830664b20564b82c2451244ec89d0a614ac639492b11db152a61bd94a8ac93066c38b83a2ac8f0e148d5564591ee212c1e0460187ae16dc3005643870a0b2ab20c195005958fe1c18176ac7b0e0c3755541887a5502291c19b0a451c3e38787130b3d58ee2d894c691af0abca6f46018c02167a446c88d11ad58e62af855b0aba15646b483fb1ac5226e218889b0a5d58de3c69602ac6b01242118af8ac6722fc884562b8abe156cb1556318cd2156c2ae84a2a967156c2ae86690a5e52cc251452f8ab61564297562f8fe208ba297c7230a5d10c62af855b0bee10c21fac55f0aba0fd2b16c88f09f5510e1339442ac570254219562983565894a598530ac4f06ac29856258ab6157409484a4ac4710cc44dd1071135588636191928133441404c827b030e1e6a16dc67505b5587e2aa8826a5d317dc21b44e19f3e4ba4270561d8f1e46f2a6bc0ef29ad586e91d858724e947e610c91f8ac33011c0348090ac2b0ed4362876c9faf01d4b0a4f9d9fae0c2c1808f9cac2f3e042088f84ac2b175420356138d9613b2257c3d9095e03e27ebcf8f06063f5ab08d2cb05dd2e4e1f78b92ac1f1a0c33f876c89df1b1c3b6868309dd583633c86770ed9499e0fd9266a44b03bc912560b8c8208ec3d640bd8f0207fc05e56098d821afc2cf55838c3e560aaffc1fb2bfd581e0af820d06fa05d2b02c37d24ed580e36186e6ac03149447555ffa7020432afec77f26e9443e3bd8369221e3b7aafdc7850e7557e60b08174abef109457c55f58d8613b2af9c4032abe57c62e8876cabdf463c0dc55ed8bc22f3aaf5c21f05754af695e8356a93b1324a4e84c0abd3124c165406f80de1012af3c1fb0781538e0fd8781251a0f02a6bc641259e579c15653c98abe0ebc32093c9055952ae9c0810aa71b18dc4694b218d6613d4a6b4b1f8cfa0bd257cc06b0121209e317874283e707140e18826839321144208829106a072419e41d58e16075459081f30d3e2bce3a9875d0dd507ce38581f3160207541c28b2095cb154c3a141d58e1607cc58082c50e1607cc58081d5163d2b760b58329222e537ca7141d58ef21c2c56e86390e1a2be41d586f3240e2b9458d837915a62bcc11d86b5271a20ac4148815116607548aa4b1b84160f1a58bc6ab0e8507ce0f983b9059507ce3858add03e62c843ae84838d3e52aa0f9c70b0e1a2be41d586f30efa120c0f9852511d62c742438b172bd20ef2241c70b06da2b4a0f9c77d0e161c3457c83ab0de607cc586849709062c7458b855921ba190458d41f38efa1c2c3868af907561d4c37992c5163a121c58b95e9077e07cc2bb55e98c82157c58dc849108221e445892990d661ad41f68b1b06522bca962c77d03fe437427b92c4abcf21e440b52858f024a141de414d82524eda0a3c14d000a051aaeac3d52ba957963bf87751a65578e5bb8d2f0a56348aaf0cc2f0a562cf2a14c5ad285146d614291b4aaef1decabb555186325542ab5c7792ad515261068548a533190494c532d806e4cb2a8ec6c92a3915163858544aa2b1b1ca8a54ed8d9e53b2a6fc5d529bd3b162ad8ec481db157c07652ed8ab64bb2988c55f26214c5698d9314a1d7566c875519dab364672aeec6ab064956eeadd95dd06ca0db466055df8a9e1aac2645457983e515aaeeccd306c23422aedc5e30bce57666a98d4d0a522e1aaebc26704c63f2aaeac5cd0b3d574e89183dca91b52341f155d184fe06727e6c26304ce3f32ae7d01b04be3f9aae6d02d04be3fda5cbc1ab172d572e0b681f0ab930fec19455c7a052097c7f955b380d256caae2c1e30a3d227644e885297a316d45e855c3a05e097c7fc55c1a042097c7f551ef8b6201048f78696ab6b56d466dc36106da336a7e2cd1b09ea34b2786cf0d04d23f12adfcd15259e3142adec5cf04a547e62fd91f9103548a63bf92290cb556ee5f78c0906c62f5aadccbef11d63012adbcf1504be3c2aab1c5cd08e6194aab0d5632ac1234e4699248ab6b34b41b28cc4a7d72fdc5ec8363185946ee0ff81f91665234e469959e9e2f026c9f54f0d9e2e097c786513f80c646ea7e2c2651f993c4689f822a9e0b5084950936c901723244054f019f8a3c4478082631e093c461338f109f8b09ac13482651f8956ce2e791589e23097c78855b1ab5e3c1c12f8f12ab5f09a41328fc6a8af302460284f31801307ea2b8c1e805300a411191d703393f0613282691f8156b602091789df700fc77d481d9e6a3fdc84f8037290e4a8440e55ab83064b7aad4c1850a52528aad3c9690a522a4aad2c781077d568e2da938eab431ad419d559f8f02196a468c77f11a156760ff914f8f0615cc8a7923cab370f541e98428ab3304ec26255978df20614295850aa2334cf488c8cbeab2b16dca4d54cf874a533c1d044adaa2a12b28e9c77b09e6474c76f559383c607ac05790f0904f209ca61482f87561ad41af82cf11f220bc41e9591a98607260e48392ab1f064492b5217a42e469a781c83726fd09260318248904f3c0c41348bd8fae22f2abbc77d2aed318607280e318c14d6640a882a91cf1a343b881fb06d2237c4739358a6ef08349bb550baa16536aac6c45916b9)) (q (ReplayFast.packedGroup 6 0x53cb648a2f02ae27cc26d8a370a6a146c3ae91e306ad136e48189b9075e276452796b70ee2527cb6d96d9147e282c47c81c503065b5c3ec96c9145e22d441f83d50a56142c97684db0a8e435a590c75726ed282e2af96dc838b5814b4181c52dbe276452787712db6240c4dc83af293e5adc1ec83d71416148c51b855b11662214b6c8a3f16425aeab41d6df293e0f641eb8a0b0a4628dc295818513b2293c3b896b7120626e41d796db0ab622d441f850b24c221e447c96d70fb25b24b418a2ead93053cb6456dfadb228fcb6ec47d1455527e1eb83d90df6527ab6cd6db13b2293c3b896b7120626e41d783d707b215640fc852d2db215bc45188ab116a4e5ca4f56db920626e431c8641148e11fc51556d989e65816a908a2e93b35b5c48189b9075e5b5451f85590eea07e42969297145e276451b81850df25814aa292ed144611ec5158641116a133c26b910da21a142ab02d297145e240c4dc83af2a76055c4f986c523c65812b6bc9031372038c0778929090228aa4ecd6d5147e0f4c1eb83d90a4614ec4ec86a7097d276650587dd13b15b563c7937692070afc48156d387a60f5c068855508b95b461e983d708b95b3eb359666ad9b0d2412b522983fa48a2b65d33d153d5b261ea83d909d1283e1eb83d9141e148c52d56c78c1a196ab62c1d922ad5b0eb618a9f0efe2a9ab61c7790ef62a6a481c2bd12055b061eb83d9287949ce37d927291a318dc46856bfa67a1f7494856b787aa5ada481c2c112055af698d8a36ad6b15444ab554587b213dc2788a4f2c4228baa90c3d507b2262e0b084e89207240c4c552978d865482481d6b11456291c494954514aa240c94b96b5147d5aee2458a22ad6715344ab490392520204511848b12520204511954514aa291cb588a2b01ca0a7c1e983d5147e07f44818a3726f622a4953d0f32615240e0fe863707a60f5c481931b12ae4d3c29680b1254e48a2481c3d907ae148c50586fb03fa1dcc31b855f079214942a185712452255c45188a50c22176c9a79119272e2364481866523295516b59892907a60f54aa280810852288a2a4c7890a91551652396b114560394aa28a3f148e5ad624585e514455ace52389292d6228ac0728023003601dc04896b514aa5accaa2c1fd021a43cc45492050a4a178c527869f2a895ae61eb83d90e16150428d56b78d621acc9958a2ead6b01dc52396b12d6a28aab58c6512d615ad694b96b3891628faa4fca0b0df2148c51b529781ca07f408690f311524814a4f933d0a4a28dc98d895691070fbc94b84f111055ac61ea83d701fa11e298dc19126355abe93f929da53a4b223a2c0fd0e8946b61be91acad5b2dbc68596aba23233829a9d353277d5aa67d88ff70616431ab3fc1832cfd5a9e27b836929a95a962e886cf27ad5a8e1bc91d4aae7065cab9568d966a1f745f1551197c6061c60554f783f214a48ec52738a5a07e49394fb98ba21b0c9eb4f9d9f3a3ee298ac53b262953ce29688df29ee210aa06c3d507fe5034b4645fd8bfa17fc3b64fbfa9e62ac27d0d54f2a213e4e7df8f9306023e82b50c62d0c42167ab4fc7330e6e13229c1c6c5270550162c49404ad3b53fc09d91168c2f150430b569b860a2f42b4cc7650eae1bba7fec5a90b4e168c7fe538f8f224e3aa17c78b285d4bf68c8803d25f95a5e3628356ad2b0f541ff95130b3d180633d8600ad272b2c1b18ac6ad233c5c87f881aa8ab0104a2a83e2ad1f049ca2a568d8d8613aab45c27f05755a2637c9687830a4b92b42c0e509e248bc99a95fcad070ebc0769298ad0307e42948570acff1c149724c7386ca31caa82c1fd2a0959f60af8fd8a9ff1b3ca7f4fb99f723ffa250c05907a2216c3cd84a1277139ae73591e0acf70a3415d567987da10a2b3bc01d002a0242b3ac5a311f559ce23694bcace311b47eb566f803a0054892566d8faa051a8c0c30b230159ae180830b1f35599e7d982ff20b554f607281f70752157cad288492a7a599ab34c6c52c09599e42388cd109221e43e4878103f64d9c31b80e50b4611a408585f701661864b32c86d25d1598e91f81088e5b1a343965661830606c2b2fc7912c8d4b960fc852922ee4b942855187a30e1aba0dec0db03795976020942aa5a31594968565ba5960bd2b2cc7dd15d54f1e3348129278d06560ca84b30a39043e15a9158821304240e3810eacaf1ddc0c2852b25bd4e460729390a613039498494aeacab15c4972850ca6ab492c0c19354aca71d241c955238e22548ab28c70d0ffd52a63c894a8abd70db486e55918476038c31c87ad253a04329c7c37b05b71b14377413182620b6a82fc221043a0a727dcc2251f3a417c17f8fb8a55f1b648bc513f844257aa735d1171021238619494df29d922f63628352907332ec0db482f84be4f82412c5af227a5462410c641255d17b62fc861887230864049879a862351040a442c9842e44fa0f9d2fd07c107462da8419271d0736735822e830f0d7c16786fb0ee21a34412882111da0c441878727007e168c0e8883926fe0e4c1c881cd030e17e44178657028a1f44460861483a31a3437d8771059e0d7c41288ed0e4e1ca429286b511c2168c410831129b60c3c01f81c903e6237c3e082f7064e1b4c414833b2986097c2e381cf029e07440a8882f0cae17b41648b5d070e470a2f6c52d09ee) (q (ReplayFast.packedGroup 6 0x273445a454b8a762a142928a368a470dfc18e43d987b22a242a58a7b12c10f662a5896107921494b2f81c307b2153c54643d9859a1c944f083d9237e27da1ecc77707ae0f64167835b14264efc291884910862a043f188d90df2266c18187288a970f2429285530a9614fc5468a8515021be42c6872513c24aa40e194a913ee0b3c509818f040a06da2c6ca8d150a1dd42cc858d12610f2629285990b1a54841e4896f12c2154c546854b0a7e2a1454087750df223cc498ca8914da08040db91cb03c6463c34486af02ea023c1ac837f1262070c0fe92b091e7154c1e983d9098a2a34344872513c214fc54082012cbe46b40e188f313ed25be1e485470a4a15444b384f312de597c95481c28e4b1a9c8e543c98a8e0f2454f84f30e4a061427a86d30a4a153c55187710fd2165401e84a987be21643eb86f90b3216348e584a90d121abc39482f711ea052441f81290a152a7e1e4952114f714942a38a850a9e14ec51bca810ef60f4c1ec84c5151a1be4344872911ea273645596808793151c1e448f386b623ca254c3d507b23e9c2668faa8793548429283d707b20f242548a851502148c29e8a13151a1bec9bf8775106a23b48e586890e5112a61e487250fd213c41ea83d915e202542ca803d07be213c883887d086e4ba42c184a908ae42ea254c4cd095204a47d3459587a60f541ec85948e4b14ec5484595a132133484a43c9aa4214941e48725153e2a1453a965f038611fc54d81f72d62271c1d781850f020f042ca80e3090224e2392d52107921c94489c52525511fa61ea83d91ee613347bb45958ab60f541ec88491082075c2ca84d121491c960e1965f14da11ec53d43c9aa4214942a783c92552240c0e187252cbe2a22392c2c505861c94072965f03f206144e68aa72d862abc1d786410df21fa426892e48e4b597c4a044638f0607e42b888a523962364344859c879306141e483d307aa2a7c542891315461be439283a903ee2bc477e87e3107e4bb40d781b10a16118c01c81291fda4254074884f146d3bf642492708fd3156c0eb87e9116a224c9a64af187aa0f5c1ec90a3099a42ba52cc9030386597c4e64a4786f20ee448191e323a9266e0fb8185035d23ce29294590b3a23cc47b882910964c5c9df8a850a9625822cec6f90eee1ca22cac8910aba133426a8af086a307a43b6402b8b6a3e1a011c6c506a1006e2ce83d72162165414b85a7217e008c2fb8a47012a00f42ca802b00ee163400d83e311fe213c42c8853220e1efc4608435016e02ec898823703ea039408690f31152211cafe927103860dfcb2f88091336178cb654a55a20e213ca634a4f831e0e7a523c5950b1a006c11b83d307aa0f645238a4f2c2e3e242d382f723fa3d42527c2950b29291e2ca83d3052a3e0251fc411214d28de2da94c6945f16d489045958b2a008e206802b023a00ac011801b012128ae1c281c28b2b3fcc01183d30b2a426cad1936d10b21feca108fad05fe0c1482a906f2862571a511d11b0a35283e3ba953a94170f4c1ec84c093e74a943e349db8aa24b5a4c8c45909812446a1583de8b3b0f4c84d44a18eea53ea015c3d307aa439c015959b09421674488899104d209ac132901913e63f2a488d59b13223c5412f82631e1627cc79344a1ab3626444ed84a11222169c13182671e2a3c2c8f18295052e0a7c1578ef31e8e3c6c01e88072779244601583751e4d1286acd89db005612841ba959b122226441348fe4922309ac4c844a1806e264448883c907aa0f6414a8297051a09ac4f9908b21023db4848903d0b8a024ca43884f09424fb24f9c31b2395276e015959b07a63ce44c889db04d641e24edc99107a60dd42ce8265206100aeacd83d312ba00ac79c89db1ff500ae015895d1fe5276e13489908057257401589b984d2568a015d59b13b616640158f0b13720bc450749b99e1627cc79385b51372566c4ed8a0b141f3c8417f8efc9417566c1ea83d926ba29641eb8f411e863cfc488859900560f241a082f31e2a0e240318a0f093e0f8c427885b0f3610bca3b49f3ab36276c1828efc937300dc0218f0a92bb163400d823692af16d411749298b5a185489183e08e4b597c0e1456b86b205da2aac95d24e229fa124c5cb0491070e48183d507b226e41d781c314aa15ac3928a3f125255144f9895703f25b5cb6d84812d72155424a8a2b146e291c294877f2a662404517814f09d127ce0e18a550ad618bcb6949298ad6123c511455583862954b5c8a370ad605f40c289570aaa4952392c56b0386083c52a456b92060b2c0e18a550c4624a42a796c12da2124451b80b1147e12340fe8a232a8a036c4ab81850a523c3a29ac1e503ba06ea26dc0e3038b07f408541c38386136c51f81c512ae149429396bc838707144ab85510386183426d8a3f0eea240c4dc96d1016214d44ec89288a6b071406789568387136c51f8775038a255ca4f890313720ebcb6d8535263628dc2938a0b2d6e293c94b8a2f13e61c9447a88ab107e15c42b581c3269b133c28549f38a6a0f4c1ec89f294171dd42ac83d307b222c4476872513e71a2425f49d981c620de0fe934d0ae114d60e296b489b75acc0e2d6d9147e07140fa8493125107160e289d9149e1dc4a4f96db120626e41d796b72db228fc50588b7106e4dfc16688f903065b5c1eb83d90fb2) (ReplayFast.packedGroup 6 0x152e2a5894d092227124a6c9b3129a152c4fe89b7043a08843c18975139e28143c38625136a0a7405895ab0a4a14a43a0870b138525d64fe89b70f0626cc4a681f7044608842968975136a25041d089c30de6595c95980b1137b183482f497593fa26dc4d9894d03ee25d405895aa9367152c4d8c0db0c4e417a4bac54b13fa26dc82f860d0c4a273c37d92b28a97152c4d989752c3e25324bac54b0446087419189b313fa26dc0fb89c90f0226c452783bf109222ac2a489c522ee26cc2a489c50a4a14a44e1854b13661c2c317873b139228044ba49b38a9627244fe89b7139e28dc4a681f7148e26c452d88491082211c3f18835119a26cc4e18941136a4dfc4e08a0b137a27124e0c303141926ce4fe89b703ee296c42188d9109220fc3f188451052293c10f81850a561be453491a7035e142c4e58303093659a4b1089b3262e27024dec9fd136e07dc3c08183035a02c482f847d0c1a4d9c4de4a378a96088c10e8a3706b2293c18f89b0949f27f452b89b6946f273c4e48a47136227f44db945b146e293c4da86fb13fa26dc3c0884311b21c9c395868d0a4a272c9168a611389291e2a588f784460874191454b9392291c52c89cf0d1227f44db87810a96253452789b5146e1bec39388f71096516c111821d06b20c722a5ca47139e1a244fe89b70a96270c5388a688a9727f44db89c9148e29644e786890f0225044da86fb14da152a538c8f7109649c2536c941136a1bec4fe89b703ee1e041d4852d138a11f435389bd1396157c31b8a6d13661ad41b188b11082237a536c9fd136e0ea4111821f29fe270435988b110824efc1ac91d494b3273c34489fd136e166c111858f043e26c43578a59138a1e3c916894d03ee296c4208843106a236453489c3128214cc4da857726fe0b3c0ed9697136529a6295859c94b327f44db89cf13621a240ff8a59129a293c4da86fb14b6210c46c91950a4a298629392591385296e4fe89b70446087c46f835906b647544d94a4f844608845274a5993fa26dc93e89ce94af0d9c4ba4a47843a088452380d30c5e0a72523c9fd059528de10e82210c1a036c14e49fd858a27244ba965f13f928ae38595849427594c19e4a0d84460874b338ff89283066c4a04a0b8a5a07e48ed95a9294626d44e1817d12812816111822123ad28063c289fd8bc6272a4fbc64b057527d60b0820b070a05d24f0c75d0eaa5b141d149cd84ca09a47e549c79aae2e142958d4a937f4994b5292769377171c2d4825f0bdd266e020899a93531b042eb499ba8be0f8a4b7c049012125ae3bb93e30779259e29688ea92c3260c490808114190b262e582c892bb26b44a1808114dd25660fc81f703ea2c0a4a2c70b2a19250611182210e2e0e9a49ec4ab2c4124e60fb81f5124924d632f829c926314b4395492f88221054794492ba51a569248fc5b107c524662088f6892070e9417a48f388f21262418c0e5253d1fa641887f28f3f1e7c041474f8b4e2e3c2e2920a8e4b07fc887458d8ef652d22aac1fd2425152e9f1927089530b7c18e44638c8254ca1eac39f074207643a99156879319049f3408fab02229200dc08f00350c661ae9536811f023c50541c386fa4e0a047c45907920f542b49521011e13cc0e1896106322a344ae86ab23950c6638d854a83870f5404784f30da654842b485250aa614fc2c68a8d0df22a02047d52107aa15a41e48463095229b44d491cb06320c6c0bb808f128215540e14599840206dc2cac1e302e9070e0fe8077038629641628a47154e5644502455592260f52254c72508c725741e443d58a8e15444b3853b1522153ca908a850a4a16543f4803d07aa165420b83d989fe0f5ea2e83de87ab165401e818515461b4c27a877109510f4e3bb95fe87930f4c24683d907aa13c41e985470aba132c1e482cd14da46fc2a785510a7627d4538895914b60eb40ab8775030a07e423f84952d02295c498892a87ab0f4c2a383d909960f2416683d514c229b48df85510a7627f44b38a9102ae0614231855d08fe125453a893907de07d407287e710ee4a6416089c687ab12341e9c54707b20f2449a83d707a6118c3a7855d09960b342928a6d2aa646fc2a785510a7627f4551896715221af43b981850df222d445b87e3107e2364285919507aa1a240fb8a2b0dd90f563b98905036206bc8ca803906064f1a1e9c547126a0f5c1e983d50852123c23d845700ee24e453a891f0a8e23cc07281f50aaa240c92092708aab07d4072874f138e04343e09163125e0aaa231c3a9075e240c4e343d78a8e0f641e482cd0a4a0f4c1ea84f107ae10a4247847b00ee24640fe9205115222bc879884b021a039407184630a9e15442aa890287af1dfc278855d099629b48df854f0aa214ec4fa8a7112b2296c1d686bd267a07e437c88a30b320f5c45849358a8e0f642ae83c9059a2a6c27984f1154e29a42a785510a7646fc555896b152a28040c283ad02ae07e4247847b267a24f453c8931a43e228a497c26f0539247e2a78aa28e9f18dc31c8a752d62271a231c9bf08f626ea1ebc6390c621d3c3a5855d0a4a0f541eb818525ca13443d580dd08f2153c53f89bf08c6240a48cc4f109e615744958941237e153c2a8853b123e251448c8935075a1af437c859908f624ba2ccc77f0c6e16621ecd52107b123ce2a889668b33))))) (q (q (q (ReplayFast.packedGroup 6 0x163c0c7848712761c9c99e8a3a8e4f1f8c111821d044249c442188d90e4e285c2969371294602c414e860d28a21a2447bc32313a659ac4e08fd48e4f49c442188d926fe0cdc37d8777043a08843d8852d11ee1c9c306829d0162034c4a0ceb5126d23de3d8852d043e23dc4f182cf0d1a27ecb348a9c91ef1a2447b493b8b1e124419b829f2bd1226619b829f043a08843efd41305391ec6938884311b21ddc0c1821d04424e2c4bd92de890f163c0c78a53143a121c9548aa10922163c52992a915420cdc554847d249629f44248879259d14362c792a914a5121e0c1858f14a607dc111821f090e281ca7f8a8b0a1a2a8491e884910f20cdc8a792cf09e229f423d8a6e8a1b163c529850d08fa29f2286c1f7066e03bc32083af0446087c967931110f6053c425893b069d121e2c78a5303ee26b419b821f04760d8481283bb1082458c9128a7d090e10e454b44878a5211f4550418f8b1e0cdc111822112820e841cf87b10de605f40c787df14a626b45038a9712e20d840fb823b129e121c52c850c890f0cdc44a8899102a212c91290dd2b4a29f455084871551253e19b87df135a1ec4503823b0712253c5234a59866e0a7c2948aa11497124c24882ca948f087410f822120163f1c816918b0b5e4414b19494f87121f7c4d687b1140e088421583370476163c10e821f0532402c7e38f5d2316466401d894e941b00f49e1494f866e0a7c10f82210c4e0b2c08093fb016e025480647df8b1e0cdc4a787df047628324a7c22304420e7c0c783a10de61ec44a0821d13e227e44a789508fbf087c10e8fc7044640442c78a0d0fbe0bfc7cb4a0d844608841cf818f07421bcc4a0821d130e265c4a4894f83ee14acb2b897b25651f7e2c78941044608841d086f3073e063c10e81d90ea61f7c4aa894f12c60d84506896b0d120c8a506c5250a4e15dc4b247df843e1f7c506902c945b07dc9594a0d843e08747e393db08a640823efc22304420e7c0ec83a10ea625043ef85250a5a14ac2bb8a8e8fbf08742c78941044608841cf860d053a02c40be87df14661ddc96f47df843e08742c7822304420e7c7e3860d053a283413387de941b02c40be81b1127204548c747df8162595c1108223073e078c0be83a10de61d743ef87db105222449b9850b145a126c27547b18446087c11083a1073e1d743d849b383b6455a102c205196d06f62928527132e06440de497b8c1a523a2c7c2c50b36163cb2f8a5913861abc4d989ad134a25ec3468a0c9367163c2cd86af139e26cc55685e3155126ce19b8223043a087cae1868d2cd626cc50149cf93ce27262f18aea9387088c10f96a2937b087410f82211f8126ce11d8fc68c6309cc2e4454b93320cdc111821f04765a8c4fd43378a96272419b8631057a28ea49dc359077520c61b091d513f518c61d489c90a9626cc19b8a730abe0afc49b80e503f60b0454c87812492212442088470f9221e44668a4713310cde2a582bf1062246c0fe83370c62453c4c348318a960af4418833712761e0cac388af1096088c10e821f21ba0d641b38023063a273a49dc54b13860cdc2ac89b3124a289c50481fd01ca0eac49d8a430efe57f445188a910e243cc4668a46906318c419b8223043e20c44c389a529aa0d641b191d5130120c631883370a96087410f88311e020d64a6a8a4b0bc626f2418c631066e27242a589b3043a087c03b95d729aa24945138a4b03fa24ecab5883094b3088c10e852294af153c58b431f844608741c0831e946f0dd44e8c223043e47524e7c97b06c227424dec2c11485264e31780b120bd24ce10e822101b60a74450c457037d0cde2ac89c90a9626cc10f8337114207f43188a27130e039449d849914861dfc31b893300ee10942f1914314961f048799669127e21c445489f1145a49a490283ad02ae1af421585250f5622c4762817d0de61484519493f82c257d2499c3370c62273c4c3492d8706292a469c69f0dd9228619b89250c630af42a543378f0648f495488490a4a1f2449d83370c6202c406d88d31236245c2968529128624cc2f1870b114224fa469c54b1366087410f928901ca0424ad789928c6324ec19b854b03fe24b406e913f0c6226f4469492d92760cdc2a589b31392126491e8847119a212443c92a90a4a28dc496926912ea10ac3068a4f87ce117251bd23d109221e43e481ff021a28dc03b89ce948f0434111821d043e088431b94af26ce49a492f83cd0b46176c1328fc11f8647e43378673116128de2a589b3132652bc1f683e7261524ee160854a866f48f442487c9255221043c181ff0752152c4d9821f044229dc49d80e5228601dc19b86311389273e10e821f2b610cde2a589b314ee21e42ac89c9043e0884235846907da10ac51b82bb03ca0cdc3ae86f3265622c42698a86866f14941118221074e148450c8a93066e273a51bc42b07da14943b2875f26562a1c26a84d303ae3b140be85211525282e058927e866f01dc2ac818903ae053c8a24335871a0cd419b91b6940b1ac41ab431f8d4e0c7a500c0e52bfd27f680e825f1fd1273ead38a989393124c4e4492b83f624aa4e5c1fb2b4927262a5848b00320084048821f04422c844e2d2790575270e1118221073e0e840f2875f227d26de0f582ba936b07ec9c649b381fa194489f49758c6e567a4a6c2ff0359) (ReplayFast.packedGroup 6 0x1e0c3bd877f14862a9418f89e6804700844fd8019066e088c110814123ae285c011802704e6245438d821d0426087c14c8999047640447e3902d05ae0b3c2d789e304d23c4c08a8937240e28ec89a83610c7e3eea013c337043e3d7411d89988047264c0a04021804e270c51d89650446087ca7f8a830aba07dc110814123ae285c0c18337043a18bc14e80b101a624dc07180211092579c1dd877d06b2008c54e402182820cdc1d78223043e1f8c0eb81b1029e0082013c9c3044608840a091d7043a009c0be81ad0c5e0a7405880d3247a21243e481c712a6245c0c4927f12c649744ad41c782fa088c110814123ae060c0c28921142a49fc92e8a10835b28240c18954804f270c19b802701c606b42868924835b0cdc01380e3138606b42868916835b0cdc00c8027247a21243f182a101ce03ac07181c70053087c10e8fc7044640440a0871b04260884317829d205a02c406985f90b5e06b44838619024e00fc46087a2804f270c11182210282475c10e802712a628243c1862f053a02c42a592de804f15644e18223043e050419b83af053e08741108027047e0b2c312829d0162152c014858503f21eac0a783570b1f153c96c45858446087ca7f895512be4704279966912d900a63ed8841226600a22a5c1410446087c29292d9092f057c1ab4029a47a2552013c141092e261c3c191bb129215640a08337075e0a7c111821d043e0884165923d0c4a212414e81d70162053cad5802186ae149496c40198b0a0b142c28141066e00644a48999133e0b0c31c877f123645ec40b91631156232c90296810cb614944cb860d0e161ffa00cc5850032087c110854b201500662c28223044205048eb83370586008450c89210c721dfc8bd916311965b1c00c402182820cdc111821f0442597c90389c3139e008411d82cf2011008650185e313fd00662c282c3043a088414e8141004e087c22c95850e1600a400c8fc104423c6200cc4592b0a1d841d88337053e008400c809108f6082c58d816d1f4116162c28a3b072a050419b821d04420b1c3128925053a02c4b57847f144d16162c2821d043e08848058fd10b1e097c4cc458f83fe48f442487e30b1e0e561ca81408b1f088410e8fd1044640dc0a0871b0caa189414e9045016216bc2bd88c70ff6163c4a4822d030625322c7c221043a3f4410f825f2015161611182210282475c50b8223044205048eb850d14120cdc14f82cb044608840a091d713060cdc49080e312a607e410e8625053a02c42c282a7047627bc2c788490f9226f4083458f8446087c86e95eb06b2008c50d4585866e248407188170f92041c24689608a1b050424bc2c7072b18bc44c41bda47a579c49b418f872618c41ca4141831e163c19b8141092e261c4d68983058e226437d899f0c1a4a1c4d6858f130e24ec4cc81bd03fe4aca24bc141047f087410f811d2b6105062c78337053e087411082cb1362189c14e80b10282255411f89708283063c19b829f0b1e0b2c4d88727043a0884313829d016219540a089390e56250c07184970a1a041c4de858527aa21b42bd450d8b1e294c111821d21e6211c1dd835906ce0c744f54497866e1cac4a180e30b1e294c49c829f059608741108627053a02c424b81070f8643cc8af8847294a0f04550876f26ed125e3958337053e163c165895d092e2a84294850c8e57163c0c78337053e0b2c4d88727043a087c39595af066e24940718a09030624e410e829f04420b2c313829d0162041c3e1915f11b2292c498472b8b1e24e40c78337053e0b2c4d88727043a0884313829d01620504938965710921f24395892101c6041c4de85fb01364f5487f827a8e5749c4420883510921f243f196570b1e24e41e7833704261ec40c1849126fe32fc29681ad01364f5449b812710d2038c083807d00f21e8a393c58f130e26b44c189490f6212442968998890f064429f9256847b097c7ab4141927605020d9c0cf2a5105060a0818f0b1e08f45298955141228ec2438337053e14942938a33032226c40d944878b1e294c3ba86fb130e087410f8221090e0a74306938b11ea20fc93d8a330a7e1a3e815825f1fe9121e19b80b1019e2764492423d8282063c11e8a1d12e22a84954923d108226b42928487016206fa243c7830ab20cdc1d78223043e088424390e91eba3d847b1823b05460e345038a051161121e3c18337019e4a2c4a1423d828208f406d84868b0b087410f92ea890f02c419b80d3047f3ad448b423d82821ddc11f8847119a0cdc10e8221053a183411e8627273225a211ec777047e210c46c823d0a4a06fa0dec337053e25244cc81bd040626c4165423f8446087c1de923d06b220c44cc423d8eee05040c78337043a088411e872b0c1a0a7405892a912ca033c4a0423d8df64aa450b41b3a4aa0b2a0a0c18f0b1e0cdc109848712761c9c0e58183030205fc5048983121a285c938852d108a2124420884310461f8c8b188d903661d2c37b86f5055a0aac11d823f047a09ec4f7880d21f6274451b87a70b0a0d644e982270d1e050418941b38eee088c10e8221145a1ca43068689053a02c447b81b28e4f163c0c7848712761c9c42488f524e228ec498915f114a4cf2393c58f031e121c49d87e30e4e20d442088ed24e224c610e8221141228ec37d877526e225ec49847279156)) (q (ReplayFast.packedGroup 6 0x15943b386e728ae3b9a467c25f119e37ac185803f04621fdc464893b28d236f49ef8dd2919f097c6f581ab00760c2c118966d0ff1131e4a48525119e097c4c38eb71b8e37ac0d5830b098e4444a34894e930f233c4a49120919f14947178e151b7237ac46784c7130751a4705497195822ae42938aba92d314942b2856312e216f418d8ddf12d126062f085e5168125ee2d394cc92e314940f08e37042e15e40f784c9098651a40b9946f052e111474d8e531cfa3a0474985a50cd655ea4b6d65d223925a611b80172939259601585b5254253c24b1c8ab03ae13542b9496180aa1e7a2d9cee71c46397c2d9803f024e19ac72a495f9cba133472c495d8e463a4a0e4c6bd06b60b3c0e483be92b71d843ac94668a073b2c2818ed092af397c17f8e2292ab3b6c1858e1e92a7254c7028ddd060237824a9cc191cca0bfc717495180b2381a4a7c1271cad25364908cb8929316942d48e2e928719a433589419d5251a472b493b8a4a130a49cc54f0d3e473a49bc35506ae0dd41794395a9720e5226fc6bd09bd24ce1b989e12a920d4c3a989b2917b1e444d988bc926318743148726925b02a40b795ca924b0f9c6ab47a58b621c8c3d283e482cb513c17a400d801a0594274492196b214ac656491d8f264dda1d3c17d0de60e9a48dd3f11c65245e100859524ad245603b8176921f038c0a4486d8a5621b20d8c1f5036123160fe80e30efe18e443d887110321f2c45188cb22f60ab4086810b2bfa4e6402b80310bf2168c20e82650c324fbc462490d895613a2485d18b259124261068172920f184c0b9476f80e652ea101c77f2499034610180d10edd23de91991448a97072c0e7854a91eb3fe41818fd4913303ec01640cb8a9e1d0a05fc20103c606dc05f80cb0c25225e29f925890db06149108f23277d1b1e0c281f92ca905260fe9214801b139c19486c705e10006000800d0291218616093f4907321841fb4831968a2d845b8882116e51f8e299857703b64d123e1c033010517362e695f08037006cb5047bb8036560a3d8c01b2c9d1c3e00d870e8f47006cb20476f803620e2395c01b19751c9e00d96088d77006c94d46958036564a324c01b0c9103c600d80f08d07006c9c440878036021a045c01b0115190e00d93688c7f006c8d140c78036031a060c01b018118c600d86428c37006c8ad41638036058a309c01b21e1059e00d8166805b006c016459f8036167a2c2c5512631152e4228841105220d4509450f8d06143c25a450d8e4615ea250c61b0e461eec3df88c9118e1a542c188ee890b020444b4463823a05ca1cace3504c638321c7c6c328950d4612f8f5a8673079c1a841c783f2071a0dec58b03790cd60fc84a0863f1ddcaf342d781ca499a152c4f1104105a636381688547010c4ab42738f06561a138c5a9288508fe3c195e481f3006c14f833701f1084e73684c8841f07e48ec41c78eea4bc20dec5932a8506c62959508835b13c423141698b2605a20c4c77526d505062ae932081d70eb49a340e78a4e4982069c5ad0c2500a60fd87c121e6458c42387ad0e8e0efa004c9330011009eb2f8aea80431b0c2414009866e0a7c004802700420b2a004c141041e0022013c4910011008e3c4920e80430504658800880330d844754009844608840a091d7043a0084011800913de254400c89f10f060e543c38625053a02c4ad585250a521d0438589f8803305044a880d3066e0b0c162891d13fe1dfc4c092a50ae25a042928a2b13f1002601180d30032088c110814123ae0cdc10e821f0012254c013802914120b0c16289211432260cac8823b04d23f1a014c223044205048eb8337005208ec4c14029866e48f40d688490396038c07580e70fc600a2013c223044205048eb89530046006419b821d043e1d1c31c86410546286450882c50c4a0b1c504829d037a02c442487e311ca529481284391429002601180d30ab200640a0871b066e0ebc111821d0426087c139818920223f1c1c582d7059e009c31c86410c7e0a940d883b9247a21240eb832b2026071c312902d0b5e186489a88c700124eaa0e3c337053e279c53b8383133e0b2c55284850bce29920d8c1410362290c90389e68363087c10e8fc702821c6c10982c50c4a243c11f902c804f088c10f818920220b3c00c838d07160cdc139802301a615641d781b1038e0ab440b827103ae1dec013832b058a404c49689d684e3205c40a81d706721d420e3c1410c5e087c19b801901de08747e381410e36088414e902d0b5e186445f88c7220e1fec78b9421204a113481041b18446087c0c4901105ae00641c6838b066e09c413980230ab20ebc3c1923d035a212442080e301d61f8c45886bb036240b410f821d1f8e16bc01180d30032050438d8213226a00a448441b18c5e05020d6d23d22ca0ab20c4c019066e09cc01180d30ab2050438d83af0446087410982a3048606247ea81b1035a1e0c91e8841038e060c1c7862f121222c482c86b9047f16bc89a41c7a47a210441a8337048608ec0a083930dfe18bc111821d1faa050438d821320b216bc48591348363088c10e8fd5066e08ec0a082210f160b144cf862f053a591c22a89a5209e1784ad141ad866e08ec4c34189866e08ec15082a30ab20ebc1c582cf066a1e0c01382c5130d034e0ff81fd03f225541618916804f) (q (ReplayFast.packedGroup 6 0x78404d85650ac64eec25a450783c2026c12f8bd083df0784207809b0af2169c1ee884f10b2215442d87d7111e45041fc84fd00ba000436c8e0483c3155c757850703c107a664984f3191d07860f48eb70db207bc0f0817503d2026c3ac87670ac21b9c575456183d20d642d9856103de07849cf837f1a12000c475456181361d642b087671aaa58f464945b383d23adc4a1809b0b66169436c8693111a13fa2d9c1e90eb21d9c37381e91d6e169436c85791286026c34988db0faa235442d8aeb26de000c74681ef03c2158c2628df102ea126c000835906fe10944a085b31d3e111c10d88eb0fde22e4751842d1a4d172e2e587ee83d351840018e8d097207a4754936f0136365470a8df1025200fca4c87d30fee017412f822a8ec3260cad6474f8fe61e84a07473b830a53da311c2af053917ee04d8f0487df16c41f745b9a2da13122d9c3cb079a3a7a12ec03504ba4f922abc00308a23a32283c40d082e26f2281d2c70bdd026e281805d0136097c74381e91cf2141620b95a283d3000c25e8e8c8137140c9b7805d013607a40018e8d0aca159c70f8deb1c4612f470a8041082e169c1f1884f10b62554a398e188a073a6c04d8e11061637aa14dc03500ae09740414293807a0f8a0f4c0031d1a126c25c89248137026ca30850305ee07a47328d951b32017414991851cad0a4e13289510a063784019841b22d507a6146809b1d3616f417b876103d20e94282409b8b66370c1498e470432158c2b2850722da37ac2d98dc305363a4c74181290cd20f442d285790aae4fb43f6884f0b7236740198951290e004473c809b089a3a022dcc5630aca141c8b68deb1d0619a41e882f7230a48ec73c85870e9e45bc73e45b38ac61594283916d1bd63a0c094866907a216942bc82f700720a3472382190126155c3f787eb109e1e9c4a88d9d230a16e473c91911d25155e0018e8d0bf217ec749844f1d01141e2818e528a0b4ec42304503859a140c6f583031cd247cc74d8d9526dd034620980d08a070d64a3044d3a3d2095a24ac5bd0929131e6428c870a4e323224ac0470d4e08da1f7c30323d90f26883887d22e10926490852d0a4e2d5a0d4c12712d9068e020891081a313344aa93e92769000ea308e070006068c06885252a5503460f781e102e609240d48225000608e410f85250ec21d642b087670ac601a402e86e709860f24264849b07d625bc4928bc501a23244575873b0c46576a1e4c1e10a4a000c03481e929220f24908896e8793000c03481a90472149402e9491082637ac261896f1dce51a422a8495061606a411289491bd61494a9585610ac6397c6e985b3024e06acaed91108493000c11c805d0352089429285650ac6559c19141a98aca159c00191e10a4a06a48a883e70492461496b895b12a60a5c1e484551cfa131c1f781ab1b85131e2b2856717262e6a1e4c95d1d3509260d491511c5e114c7158723049206a48a88e23079214941f3876103de1d640f0873b273e261a1e4cddd1c5e14943b0875903c207a422984550e7638ac0dc8e270e462d7a124c0030472017417b852522a24614261849b124906a600181a384720172075c1ab28a9000e4b480031c2100ae20e80830f9e0512001c9b1098e017412f802b0976000c0d18413083a36ac07584451b4d03ae229845526de525476080eb1b91068e768845308aa11147728dd31d9603ae2fb9519223e505a001c4c7136200ac02e825f03de07840758df5000503ae2b18c028007131c4d88deb005603ac33e83e904461dac3b385d70b3e17c416684bb007e16a402e825f0af214942b081e103d2155c2b38503034606a46c68ebb00c6134c26a844512761414283845308aa233c6e781b90356000c41281cd170a44ec0fe8659079106a61e884c7136237ac01580eb0cfa0fa4111876b0ece175c2cf85f1007e16a402e825f0af208540d1849d0fde58ba0d1c565180103ae25d803f00ba15842b285631ad620bc72f948112be39646a18d45228214a4a388862805737ac263805d136225a41ac85250aca158c2b3802b09825274a348121003e10144cf803f0b52097c1ee8bd1109e216417f885b0ffa1f5c72c814500c60924a2288b92282068c0d480ef01d500ae6f584c700ba097c4d889690b52149426089bd28d200ac20b8956937b52442b285671d5e3a7c20e94531b4126c671b8969136226f470849c18a4e2cea4dec3e7081a568c73c49b38b4e0f74020968e9363097c70849ad8b4e266a4cfce15105e395a4ccc2bb0595265e12f95a292ab13348a049538ac2158c4e38e3b0a52149c5c549258ac615944a9916d12aa37ea2d9c525098651a47008dd3035616ca1f7c3ef1c01140e222850287df15842b281e90ac60fbc6b78d730a52265c5cd43ef87ce15840f4856307de24946a885291716265e22a92e287df15842b384f107de359a4c3c9870ac215946ae8d7709e236224c3c565130e264e27b84f31a91261e2b085651ae613d46ab49838cd219ac4c18e1e929f19ac3d2493b8aca158c72d916d1d91233e2b285631cc645b476b44c792d2252471b84c7119e097c89084551cf100aea7892a10055233e4b48e10898f252429287610eb215842b281e103d21d9c2b184c707ce233c7178db91bd606ac0dc84530e7638ac3918ba30dce4d7c71148cf87ce097c46787590ac2) (ReplayFast.packedGroup 6 0x596467b4e1998ba08ec6694e1581520a2a708cd01188e330467f87750c820502152cbf317e22f541528bae9c17130409a949c8a1f143c264408f8eea023c2b84a85950a07c2079d67d041201c407991589c0f1e1c3a04e058e4e2a8c39781f093df27bc2cf4e019fe64f6c84d411587da4a6205fc36706da2baa045c0bf022a022c97140bf817e4512590c70d164137ee38581f09beb09949124df18ebe1d024e6c9cd2b6d37ae7838f051e5137766ee8de184ce09ac7834ddd9fba09a47924dab9b563f741318fc69b57099c6d54dd388263caa6e7c5ad1b93574c30a4dc3a95a370a6e3c23904a6158671a85609b874a043184dbd80e605ca6a8cf2904ca40824e3c9c712b62e2c2948d509b73302c602852d166936ae12f90129b4f3fd41348f329b430bfc4e1416383c602bc0b14d9d873604dc17a4d99876a058c01681ef026e0d5a6c6c0ef2791361e3ba921a99b3169ca4485e8845750041154a8d85be2a324afc95f09ee13c466c83611a3d13be27796130b3d35de0218f549963169c65846cb80823d2a1ffc6cb07fd35be80a825f1fbd35ae13182671f910d461a88f5497bb0ecc0f7476f97ba1dba66dc69f2bf50d8e5a08b2f06c62cca039c07302c2102a65dc135098932de132900a944f010c2e3825f144d08f611e8f5c99634bd42f44c8f97fe0db469f4c738c2605d2164c3cd059130665f7959d180930065e28bef06b62f5a349c78d0dce1da43494bc7985e56745fe46938f1a1b9cb1b8692977f1b3c0b58355062a53fa5cdd0c7213e3ec41f79058972740b45abc2651e691a4e3ae8692968b53fc7eb83288edf1dbc575836d18e5143e28784c496431e1c39e4af18d920d4a560c6c9251d2ae60f581dd02e92abe305859e955b0f9c2624aab97d21bec6174aa98ef61dc46c34aa7830a339a552d48b0a5a149c5ce4a878eca1d5c3754507876607c42838a86953f1d7454f4aa38e4e1b9a550c52d2b152a7e30586c8953b1c5ca7046298c5218743644a9b8de24d0a53fccf3199e29fc6494a998de2460a54bccd1030e356254ac00308112a4e038825095231b240f84a8f97de53546024a8d86ea4a3a545c1f10ac21b2412b4a89869207c2006c1c1001917fe2ff8a878e22167a542d2d10d96167a541d05d05fe3eda4c1cf9d082e3e4c4c18fdb200d0ffe1ff85d69503525c0414a7f830e355253ec54f08b91b2636686c90b3d29ee3d185208c970a7c19b864f0c961ec4a7e46058c0a07c253cc6e30dca07c253bcf0b08363fea53ac0a501fd299653286db0dbe4302539c41708264252538d463029529be208908494db1c9c374492f925e439484a4a65a0ea1b648374a61879a0f3c8514a5b8ba65b3252cc2391c6a159c1a685fd0b3d294e3c2873c948f2fec2798bf294870b940164a3b860a4eda51bc5c7204528ce1009102945b41d41858fa294571a741924a278b4e512250ec41b1e0d286e0b7816d0ec128660b7816d03dd285e1848ff8942b1b6c7bf472b8e5607ba509c441015d2846309912a94134a748774a07850e182a502c70f0a3526c64d893ca8f7b00e43ea87bd2439280e84681ab1ed527fe0b384e893f700eca1c49f9911e13e24f8c1e915d506d62fb81b493df454c22149eb861643024f3c56705e1146628c89e38c0a110a28bc51706712786162838693b3036c48b402980520b5a4ebcbc9178e2efc5e28bcd11062b124e9c095035600e405d9441028d0e761ce828a93a31c2c0ce49cf8b561c8c286941d0d2d270e09481ab00720f243e6814a937b44044d8d25122d90c4601c8311287107a60f4899f89ee13d465249878f4610fc05749839f260c2c17f906492db3d547f381ab1f1525a621f851c92bf336c7e2495d888a1a524adc52d0a4e2e0a4abc1970327064c016402986c208ec0144889a52a0d8c444884b1db125561da815f03dd03ce10480f303dd23d6b6788f51f1924ce16f893292a712acaa04951895614ec9c249498a664d143aa85769287400c1b694e492830834afc493b8c7e24b607c82ba80e301c403681ee924b0afc12849218db242fa488c13b0d0e50b2478c5a521f123561818e3c919f1bec994488d86163c12431c0e503fa4a9a3b7cbdd177e2bac1b18bc28007000c3b745cd800617323e9c00312591f3e00196108edb000c7d045fd800617f23b5c0032cb513be00184ee8ecf000ca5b47618006553a3acc0032c1d1bc6001960c8d27000caf945fb800648aa2d9c0032c2916c600190de8af3000c378456780064b2a09ac0030269159600192cc8ac7000c8e24561800646c22abc00311e1141e001914883e3000c3b641ef800607c205cc0032c1e02e20f0c00f000a02da092c1250342052a04dc5930cfe017693a835680070174001840d03c20f6c2b3856526de514ca488ebe8007518402e8e0100ba000c04d81ef1da1026e0f083db25dd000e28381e10136000c74684b923fa3b42283c1e126de16d42d88e231b2a3b9a0f7c1e100063a3425c94691dce0fbc72f405d9bd60784703840f03de13342ab805d0136141c71786d90ec1141e0f08e07081e17ea02ec0031d1a12e402e85071c3d155e70381ef099a0784207936f00063a346f58b8f10b221443eb87a10aae12e402e8d95288e39ba2abc1e11bd6010404d85571db651a4a128e648aaf07841ed85a701361b64ad68663098a)))) (q (q (ReplayFast.packedGroup 6 0x4442db961d230e0bdc18b8b5d023a0b2c1488299052e112414f90a71dfa105c700411180ba151c264409b88ae5872043c5a70525017628b868306ea0ed400482bf023604440b6837d01e2021c2db809b0e725014a4d8edb0d92017204dc5b7076a461c705969f0f760ca2043c955076a32ec26280870136065c56e8eb48d07145c1ba83b5001242942db816d06fa0de41658683280a526c3cc8a9b0d923c9a341c5b70c3e1a0c7734f179fde3c5c7e850df84be408a28bc11d21be103428b837f21230a448484517823a145a848d09105951eee34d872f0b9a1eea86fc11d21bd396e63f8c9316a2396c64c50df8a2e0bdc1bf90a5062e0b2c14882970532115c857c449214f0a7c4d98f051df9429622b84c89e2b3c5425a451782de05b400482910c5e18b4310845708921324aa384c1070a1c9c37287b10596192c1db90810932397421289a9056a07bc28b8e0aa083025482050a3898a070447a47698eba1d943b48a8497bb2f741785091893242362249080a11720447de50819f7a20443a250799fea3e340d58f56a07b48d49124e2ba07a18524e8c2530ac21c3411c8e3504a609445498561003a007c4e84b65978656745e6436386c638ac1b6836116c9401e9388bf09f6f2c242968ab4861317e42fb904085fb3edc18482fd1f353ede7d982fb20b515962b290071f6d41de3649276a0cb4a4c5f94fb78aca3eda069c72301a528de2e28a36a0c72ff4a6a8c2e9fb31b047ec40d381a60f927dfcacb15aa3efc56d505f807a506a82ec5f9283540f689183e282c707ac0b150318ace1bc419045078bae141a069d12301a535ee2958d7a938314b44e04a43a36a290c1d050258582537a80ec69b0d52167a80ccc0517de2cd460190158a5223aa806c2350b81402e2d7913d0465402614383a4a00f0a1c2cf5003979a2f4c596911917811aee03a86ba9ff734141b68d549f933f245f78bc506d230223f4c45116b90dc625e8b5c84630dc43f482309cd339a4a9780b89fcb181c38c4fc19fae3f027efd5a320cd13be0b08a8509de1d94b2695d48f2b082c3ca91569fb70584194961304ad3f663ae86bf0c613f4eb498ad89f972f2457584f317993f2605f8d0906d631fa509c02d1426167a7e2d29112a53f0e2cb8447087a4c727e0d4ed080652f42e883549f7b194407e82ba9f6f4afc2cf4fa18aa213227c9c1f10b9a1b427c5c127034527e671e82f48d2f215436c89f88d231a5c2be86909f13149c9bd81491146072c44892209f0f47842144f6d937a12fa7b5c52b16393da693291171022139c27485d31fb13d86362944a9eb704dc1d24a2d945a3f727aace3d05e53d469c281c12c913d3e0e084c29e9756941df956b1b093d0e17f904e848b1ff41224f3fa0c63ef417f9004995b1b943788cac9e731f248a14f27856e0d5a791cd091e43178c6834f1b970a352c4368d569e2b2e540ce4c6198c257fa65cc86d184532b638c8a7896b32d646568c8710da32e2787c757057526ce7ab8fd51f1a3fac4d98ff49dfb425c7d2909d207e3dc440d81ab0f7a2032773c7330e5e2a4275ac4c91d6a131252bc62f14ad3b9635384c8953f1d9454f4edb8b0e47ea71ec1331c793b5e84f90a10e4642721ffc3ff0c35191632285d69da32f5ca888c0885b71e3c16d4e9f8d8a1b9a73cce791d3d3a8e7519574936706ac4d94ecb849a26a2281c5a90a053b265e194d517993b16398870b1d83278c22e4ebfa4a2440275dd56d0cfa2f7609b813317ba0bba75bcaeb1d6e2f142f18c949d6f179caf64eb58a2212d2125c5c704953abe126801a9d5348ec2de86ec9bf71e2c6fd4605aa5e1bc2301c6030c0929b629d933e937726ec2d492c689df493c277462b8c5629b2751c413082e41da743c0431d0d39e62f38e791a613a7e73c8bf88e7f1e1439f4a91876a2a4274dc39728160bd2736c2831cd93a4e36692749d1b545c10946cb807a1b2a743c03b007e3d3a5f3c75d0ea61b9a5f2d3f52c921362258c4b1140906b65f38be5035a2eb2702c7851c093a0e110813b27960a140164e81a19a3c14802498193022e942f38b3e9cfb115ca954e798bca17845fd4e6fa2fa1582736c24d0b3d39a626484c50a6612d25b6c5e316d939962fb8dce954b15a455246c78a521b1a49bc15f126d13962e884e4824b00e4092409b8d0e026a731c5af0bd9059633e81649c6f00f4a3c41bd8b2e06f25cac7111c6d2aa63bc8aa892a707e489447138e26254a4b4c67d172906660cc8968917b0dec45e4d9d8d0a36722b0c2390ac1397e2ae930e9cbb5034afa41f3806e07ca494c5f91251026610c80989cb707e4a79472d8ee21cb272cc3cf23f12b763678adc9caf0804af74643aa4e190a72ad127049a547a508c20123922842729d44f22d937262d68fd31b9118c600486308fa74f2c26240a5814a1f4a578caf1043e0d3a723d5611c75307e3bd8d348d77549c35d495f92be307a71ec13703dd38ee6dc95b89c6f0b9c1d04e2f92be515a164c66b059138ae5bd836516c1389e0b0932b0ed213ba679ccf316a1388e5ec8c2f179a30b40c38be899e7388c5c44aaf9aae2e146829353155d2d267d68ff305fe4152077cb4901de2e4246fc77728d6237a557cb85197e33ca53fca7f1aad18c63188aae99832fbc623823b1981388e5b48b8b030e2d8a70fcd5d1712) (ReplayFast.packedGroup 6 0x35d42f285e31aba35b495c8b889ae7271c5cf935f09ea35cc7308d689e7f3cfc878c9c7173e43c4aed9362a1e3178455240c38412012c0618906a013515c6b885e31a853cfe79f8eb688c71a7c10486ab05860e1c0af84629ae3354c6b884f51b09350e2f28d549733350c5cc4fdf9aea178c2f288eb1a11350e27b84f31a853ae62948c24973335b475c8529173135b66a784f11ad93c9eab48b7a9a872e042948d429d97195ca774eaf9a5634b42f18bf69d2f14ac2968c229cfb2f0c9548bcc9c9f428482783031f492a8655095589bcf3a5c72783ef1bcd383e1848dce801b0ca40064d5f8b4e0f724f3d0fb13cd2f067cb83032021290e2a784c893873bbc1328f5c813b027407f49b78ab215742af8d5e9367022448349ad8eaa43c2387d13f190d1a5625c813c820f07ec9c0810683270e7c7078192889f1b6486243a183e2175c38742f994b22b0204dc09b0c4e454a171cef904d23e320b2cf7f13a6431204dc2970522002404d8627064a05dc18e8a2b011a02240b282cb0416455c0ba939d0ea6056c5214165803647741f382e308ae130409d816509690b8e3168621136e0b8c757409b85320a44004862f0c5a026c17c820b07ce05dcaa38175011a113c34a42f9813618b431080090f221c9c377409b852e002404d8e7d0c5a1884317840d2b2a3b6c1f38ac109a61dbc6d58fde8137189c165862d0c4218bc14b829905220024376845707ce1a643d884c10c7e465c8ee8177011202342cc809b0c1a103422484250d2a26f44d4817507420ad40ec80af005a04844d9958905f23fac7c69079135926ce4e189b285f30be413395a3209d270e5e08f0504ce419a39bcff505fe415a315d0bd21723de485889c31f59187e30f87370c5512b63b484ac9d3702a474d4dfb8c9e3b2a15cc06d057119de2b4867692371c548044519876237ea055c0ab0a312226132891a8e9313d4444418f8e92063a4b1c55912c520e61e6883894b3088c52c4e5f875a397a72ace5529d918d6ada93ea8c6718cc31a87ee9af7309c2948c2c973f35ec5d08ba90a4e2e7a4dbc2e30d920d5431f89b68a2f078c0f58f2685cf0b9c28b515387ce01726c1c0932786466413c4d7b9af614b42948d829eb70bc47ad82eea29f3e8c83881ab1ecd28b606c804e86a7058c1a9439b8ca203f41cd413785e20bbc09b91a8942f3614a6a8d30860f28b41838a171f1945260469141811200b23b4c7550ed144fe0fe8ae09487290c17a513d83fa543a7efcfdf1fb917fe2ff83a4860f0c141838fb2a2772994899caeb05fb0bf4aae512986da0d9457751219c7a0bb288fc45300b9437e86f8feca237092465549eb9f5a27ac7f9502780d225ba811cb3d168213cc59c42b985720942746d023099a409a539d5991d19237e46f8386947f29cc51f909aa223005c887d42d0b2650c27ffc5a90b4e16947ff4e259c4a06ac6ec50ff9f4a0c2c85050fb87660bb2340c5d10d0143967f590e3a09e0bfc7d250a78fae051a848c2ed0d0a0e92820c4f3194d3676605968d18092f065968bcd17a649cc5e04d899b3a43026bdcd7b1b113bd60fc85729cb730d4616852d168136767d6830320a930e61ff8a84927700dc0208ef4818b031406a8201120d0966932911704b1237e3648496810f0704262405d85220174043829705321124004804f041a43ba329c343068a0e6e1cd833903dd12fe1f694ae8393215444784fe831309a4794411f9fe61b647fc408b870e08349004087810e0174ab04087823e597c848811f08ae112449d848107060afc004811f0c5a1884393862f00ba0a4414b82990c1a0d6487282391c6a537c080860d010e1a2437286530de600241ac808b06fa4cac6ce8e5b289e06246828d5318b24a1c5c24189847e0724685818916dd07260ff88df19aa33e40e48d48810f0d6425f8911010e31fc61c90a71929021e8718f9d007a438c7ce808710b21efc05b93fb208124ee224800905221264165893b1f7a1d1412692652a26006a848c48f023e597c84850f983821302848d091023e017414882cb0c962712874d1e904a1424602e80090c5a188423d842910225a548f045cd86fa204208fc5cd023e0a64224805d00120a4414b804f21dd1736874837f21f2173484850f986ea43a622b862d0c5e551a6cec9c71b3942be31c88b48b9b123c2e64dbd9b7a10a244cc23b1b1919de55487750efe362a329c65303e103de07b88988b9b115c2e6875f215e0f141d8862f09920dfc54d45cda15e0174214845707620f1415e90e90eca00242e684bf09c619fc1bc8f928b9b0ec42e690e90cee006a874c5fd2ac607c2857c457059618bc3cc840d05220a5c14c84c921d24d0c17b8317215d43a616583b70cee1a7433e90e90de10e061c082ca9ca7394c88050f18eae175a877c69502e543a616582b7092f125c1c3460587620af430250e78bc62f12872d5b11762301c5f790a78c724a12852c76909d5194e2b086529e4f02bc0b341cd8b8e07321cdc1ef07363d521ffc75f07fd39be73791589dfb3ef41654ee7925a0b2a6cecda71fea568c84e4cbba6c230ca49dd081059523ceb109117070d1eee0b084eb05271d541494683889223ca088d3ff0221145e172893a85271d743b28a84832f0bc40ad8172823707f4952411184a62a4c6ce856080bb01742a3805d0a92)) (q (ReplayFast.packedGroup 6 0x1ad43a8474f88261d3a5e2c8bb0f85194e7688bc489d32994329440789d613a42e88406a3e73f0419451f18d461bb28f5d1eb0ef61df468251eb9aaa1e0c68451e3a32e5a6430551e1807247661f188590fae37c48e5c00f028902669f680990dea46da8e4c46d29a126e620d89b8836b0254a8c81b50bee3d0c295895ca38b0114afb51c1840257e28ddc04515f146d603491249b0f111c3a240bd8df2149c6c3406fa4ca3ef403780bc9ed714b47b551b18f1a1baa8d1ca9f251d466620695a2a317013c1655183a0ea41c43919072955355dc1628aa885b31bfc16c92fea2ff00f4a3d414b8082052c8bf912ea2fb051c8f593ac818b00240625141809e590a0ddc2012392036c0c5c20100124b8c9ab9149231d027e1008009037606fc8c7809f031601148a05171801208040ba8177011a47243094d6f840216126b5cd6b1add44ce05881088ca70c8489945678ace194a702d6991c0945be1838aeaa2d71184183516592ae46a28adcaa12bc50d263ae87550ac20d228a9c77b09ee020494f42938526139a585cb13161613cc587416382c62a7c1aa488980ae2222098c2ff02613c46788829aa27f01a42c051218dda3ada88dc42712dd1d3e2d4874f29d144262d4826927f143ee1bc82caa1df011c89250d384164e7285ac08116854246a8c88250fe615fca03507bacc6272a832cbe129aa2fa2820c04f013530fe1478c3e93330a3c4cc4ee7851a3b9a572c62515c9402605e87449fbf1b2c8974fcd88fa13627a1c03b27b2532279fd02f1f8e0c048084f23a6f212625eecfcd2b9d194e3298bdc9c73162c2c38e389e37011c57c4f0983824e1499d4e9ba16a1c8c85b4aaf955e23acb564e97884a4992538c66b024e29c2749c4f32a0939a6734877f29f139a66158779185909ee2fc827a9cc341ec7828fe69be300f497d92c08d973a1c3654ddf8eae37c26e9cdd3167a30bc60d84ab1d2d374e6e9852d0a5230842558c289ba72ce45a184ab13811f8e29984ab0fc615dc3ae94f49b4f1d6454284b48123005c00f8090895b019407f4401880212b21a4c34904a535ee32f805c9adb189c88f4d4fa0ca2f52348c7230d2250748844cb782c632da6a1cf3708364282252c87d094932de54f835697933eb47bc81ab21792e5687f8fea954b3c6c4e388ea8cff42f420e8f3289c7138c2e8867f0da12a263ab875f0e7929ee0ad8174942f0d3c749928e930f1704551495d8b5e496ca8c49559af62d0239ccd4f0bc6353230fc7390c3d0e763868a52867302a419c86070739253604a92e89273260459a8b890bc62e1a492c5f90a1d10d6008886f086917fe00485fe90032e14ace8b6e819f0adc544404f823a013c06791f1009d18662d385a30b4a434a1cbc3972241166e400859a8aeb1d6c979450f8b561864891911c809f046402744939e863faa244d04115d5120e29d843f08b9013e08e804f02ed030660280c11aa90afe2f18e18809f047402742099e660994815415d883a3c22061c939090502f693282bb1f7a557a027c48f05862494027820902e6056c93c93a1264e0d6405e82c7057e05741c1831b0992122429280c282bb013c1048173231e4e840af82bf15260a3416380bd00ba24940ad9327020205741c3839f0a1e124c49785751386354401e83df10b21efc9fd81b3996e3c62061c92f0366030cadc4925841205cc993848129790a961528a8e8b6335645c3957d1aa506ce0d985b08aeb36745e2448989920b1c24485330aea2492287c69f0a1e294a492ce69098905760b9815f037a065a027c20902e6123c9938481297a124c0af918f274202f40278359058e017415f82c315260024483815d015a1174292892f2b6256e20aec90702e605740ad9279264e43bc4c38447293902f608e80bc90431b7c47d40bd82ee047405e80cf23e202f2315cfcb1d9106ce0d994d5098d16c654785b126c630b2152c62b29aa0a92315cbb718362f644108c108b63535473c459b972a167a263ce791e4506ce0608d43142d03062f385e31aa502f608e92790412463c4aa817302b600240ae80c10586131c1c39185057e094499393a106b202f45f383e709260fac22980cb088a11440d9859b098629ec890849b2b62406447a8b59179213c4764459b801205cc14283eb0c25131e08e820902e6056c004815d0182131c14681b2894316ac250451f9e62099481444c788a602f41919279041205cc0ad800902ba03048c78955053a0fac2288e830985118e4758d0a859342440cb41b387d625720ccc5ab0bee049c16440f183de38f474d40c39fbe402205ec0bd023a05da05ec1b3023a08240b9815d01861a64353837d032e377c25e961d097658841c2846307ce0fac05e8009120e12040cc8405169203c407989c6817b08246ef8359058e0024483819901e225344e3911b098e2a9427880bc8187124c06140f19b4e3fd482b93e11f5d030e08e8463058e03c41bf879907ce0c6c1ba8317097a12ec2dd820927424c9c8c7817302ba030ca2b851f1ae63c34b3e85b104a245f4157839e8a3f0b1c3cc80090a3a147cb39875d0ebe24941d040c381e2002406182f7097a12ec222862a81e710746e940f188c616ec357951507ce12f42498ddf058e16ec76d86af0b365014a4d868904120b0c1c388df076a057c079817303ca03c479f94572012) (q (ReplayFast.packedGroup 6 0x186418a82f7016e416449093ac816f0bdc18a81f30332082422381a91ec607cc88e88590f7e213c883804103320a5c18d804d0c3202ec18a82f70342069c7288f1d1c9a414c20d80950bee4ba405b81030a1e1c740d191fd02464432104c1a920ad066614b831b009a186405d81f3062a0bdc2928199052a1ef40df8209225e429c42c42098a4a1d0c30c90a1213e1ef417b872314e22e2c7b28f1f216a12820ccc2970636013405d81f3062a0bdc14a80ef83561ef47b88f7f1efa253c7b1404d81760a5c0f9831506360bdc22a844508a201341bf80ef23a200cc0cc81ab1efe3df47b185a50e46446a0ccc1f3017647440198297062a0bdc7bd90b32186415c093828d20860c4408082cb053e05969de93b3101903be02684552a520e0c49c404d858a1974104849108fe0b1c22a952906360a5c0658451088a02ec0f9831506b21984160804d02ca06640778b77160602048e840ef86b203bc8e880810706179c59240ef95762e8c077808107a5066659e8c11176e2fdc6178ad50c821ddc9458fbb035608e486281992151059614b95290636032c05d835902ca0e0c10e88eb258a396a10ecbfd16662fec29684f72aad0596163952901760d641c1816501e653520b2c16523a2020418f404d852e0b041469529063616fc02680bb03e60c5417b821d089d1f866608c47207a33fa227c2c70caa032c1ac84c327421d6428b87e1089e20067ec86e68fc32f24400444fa3d6130c24d87e11616463c1cf8a61089e35745358cf7192e3552227c803089e316468281ab2515145e28b84ed2c261d743184803aa62259c4c947e196de2e145c48aa509e6463c98a8b8089c7271c5574209862a16fc23f82c50636114422a84450922130c3f08fd70caa54a414b80cb009a02ec0f982f7043a0d641468cb70582138c40188db28ae2e4c4e1886d041206ac4e98e9b171521b6a2b89c30cfe21b44e789d3216d236e28f82a490db515c27a84f7172e270a401c4c309964a8c40182090cfe56e2401cdd3173e179c4e347e1863616fc10e878d2c06100c2c88aa28f7b00e42cd47a588ba11fc26c459b80660104778438bacf60b2a05dc37f01750c7e2f38b0682cb2ccc2f38b7a8177059429d80bb063613144ed816f02da013c11a8047062a0874146831f224a2be4b3b80910716158c73a8e85082e379a1c5c19d1d8a584c2cd431f851a02ec18d84c50936059429d854713b60a5c06585250706013c0238077062a089410e8359091a02241658193063e25641c58eaf0c66228c44887a52b2e546c67747a59a4a2fd42f18d268c6719dc2b8438b863e256471588451092210c40188ab107e23641c5863319fa546c6c046338eee33ec43687291af235fc36c91de87170e2c3198ad32b2e2b6a319c5e311d62c921c5c781240a0e2c13682390bc63ef45008d64871732e4617431f8c660c7c5588b3f16862cec59e81fb1f110c7e31987a5174e2af45d2838b063d1e963198781077a21241c588ab1742481455f463396ee2ad45bc8b7516fa3c547c4438b909220fc1c585e32a362e720f0c1f71db1059618d84c901770a54023812b052e07cc18a831b05ee0f9c22880bb217a43047bc9055217e1c8c01c85ab223502ee0279619088a02ec0b290b6817718cc0f080390332051c3de87d111b61ee405d809527be414a0f0cf751efa3dec2d581e0833300e40d590b32186415c8158095033118ce85590511ee642a431985ab035645f2390cb431752179c5c546338db242b22e5c6d922f9172608e8423881a2be451f438b96622db45b541f3801e0a5c7d8400f852a0c6c7d983151f3619ac10d85ab05ee3d34007804707163e9401e87a51f5e108c892806b00d23e9c7cb8fad2852213c0f985f7088e3ea2211cf4d07163e9401e831b1f660c547cd866b05ee10349578fac87170c6c7d982f707150e361468f98871716ac22884451f5e3ea47d681e18db21a42095c06b08464492007cf4d06363ecc18a8f9b0cd6086c2d5828d1f32003c7d2812b0bf207847cb85c70fde0f3c16ec4451f5107ce1e685ca825717e445f88ef0255078688293bd053e537c7d383cd0b8a4fb2007cf4d051a3e6477c803106363ecc18a8f9b0cd60bdc3d2800f071a0e2c04985ab1bca37a409781f3020a040c04985ab079617e4018866b04360f8447f8df10c0a213c39081af0c6644143ed93bd22c61eac45887e10f5a017c2e4412f88323eb2095c4511f5d003e7a68ef900620c6c7d983151f3619ac6f28de905ee1e948c8884f10b205ec3df82dd001e04ac0f0812f2582040c0829282868f0d1c549519ba336204a39cc73918054726b528356855b18e415651b58b26547412b5165809246d289ec5c5082617ba2fec59f0c3617f43a0511b824e19aca3250a3862a4402804c00922c906d62d781b49f8716b4898478981fa4022258c593096114de3c485369e97047488d410f884a4722036c06d021d1b2e1ed86ca9e2b07fc027913c93e707f44f94ec582723c52736c2f7214538ae86e8f4a8ec711147e142e784460b9a1a9d52706a518162d68e2a8acb00242b2453f8e5e3b12258c58b09610886162860483bb088473640d7832214fc00492ab08721d8c0ca80d70402002406381ee81af077406b80f68a87150c06d8204a3f310ac93145378e1614da768c20d0a6615da3b8c3ad0ee2) (ReplayFast.packedGroup 6 0x3e9400789148133168c36d869080c7041477c804f00c60264b0c8fad008e57dc7d3840d00ba3ec41468f990bf20a547a6803d285218144278655220a4ef414f939b2c36434c165409980223e3404c8fa70822041477c8063008601747d885ad009e04bc2c883e32b463c14427885910a6099c88387bf11823e8c0a582af014a0a3c145939b1e9a0d04b24966b035e3ea426c847f21f506be2fb8fc3298a27ec04a8659086e06c4960414b9f1a02647d38411025e568c1338fa300ba3ec42d6804307c6213c8828f0505ee164c2c385c5020a3be403183cb1f3217e447f871b27da1a2c7d986af0296112c1be8fa927360a7c40d414b80ba0a72097c0991f4e171420881051df2018c93a829f055e3e6402e8fb10bf2010c0828ef900c601a42d683cb07c6568c782884f04ce44149f68fa304ee50c41698f9a825716b4403881a8133041477c80630baa537c212810f1fae235c14f8fa908be5a447cc4063820a3be40978047009e018c206841115f23e9a031c12f0256013c0828ef9025e011cafb8fa700ba3ec42d6803d07c6214c46088590f7e213c42d8f970b8e04bc6f28de900c60fe41c69105007a171c2d683cb0bf244b49de8a0d27f64fb41c885ed0cae196415081f50d6e054c04c412f9f2e3e344cb84171f590416097805d1f6216b40f38f4d07c2214c46088590f7e213c883885b006e37946f4814b1f5217dc04a943728723f0ca6284371be2039431b81050ee614ac0c286f9035e1f6c43888910f5622c4a57922109ba4ee20a5c05d1f6216b40f38f4d07c2213c42d910502963e3421581ed1f2e0a347cc93bd053e535ca6f94351f4d07b602b805d1f6216b41f088590f6a00dc132808283cf052c14a8f8c83bf196407092888297089403b82e303a23eb2095c2951e99003e007918480bb0a5c7c685a905323d3401d84530cbe3e9402e8fa304ce08bc3fc88571f5a105c9b640bb9e9a3d5c1828f6680b30ebc857402b80120a3c06c819280234ea40a583db005600448c2402b829638d402c93d1017638240158049097604ac7428e1d01a2385a015c14b1bb250246c981df1b6e12f47128e3504ca015c0158e8483bf11540a540bb8296115402c80bb27a238d46dd882f1b6502ee05d804f126a505205dc059029612f40ef821d03ce06e43ad85771d0a4f7425d80bb27a20d641d983b7076209bc9fa829103da0124095857509c6104c73d41ed9b1e365c6d78da91b42369205dc077274101660f68059062a38d412f814b017636c40278fb3025650547428ec30caa1d3a05dce330ff21ecc71a825f1c6a015c7d980bb1d090c5602c85a91c6a171c12f804f275e505474282f70caa1b64a01405980b238b40f6821d029638d41da83b702563a149d38e170db2104c70c8c0880b338b46c98e3504ca3764742841d00b107b60a581ed03be01240b94311879e0254a3a421d8296109c9d041f3888a11e20ccc5a725ed052e0a581991cea07cc6bd83951c1a141474241f38332384c73a8ded1c6a00f474281a9a88e105ca444199852e052e9d08e7503320a54023828d1b7e39140a58e90833339d471a83b3076e384c6f680b1007a0a749fa804f282a3a1432a841707c6289c4298e291c3623047e1414b823a17e401e83b707620b2c32a8605081a104457c8e7a828700347294125809a4612077cf49083a436a074c3e7093102de05b8fb0805700cc015405980ae02ec36c805881a701349e6801708c102ee20e87c280b322ec13288f0809b0bdc0f980bb009a103402c8011052e0c6c2d380e907de010418a8e511c9a03bc2c186670cca19a409285250e46034c3a191ef0ef2195c2f186d91162123c24588a315b657f461741259e3a10348ff88590fae213c883910520ae11642238f6320a6049404a943725d2142c0cc8895102a0a3491293bd206d03be18a82f703e6013420680590022169c1f791ff10aa23249e7905481d30c6c18a829700220f6c026840d1735004602683e700220c6c8a84011852a03a407780bb03e60c443de909d1ee2016418a904f0cd607cc093821b01763ca42d28447212e0f3c2fb8095260a408400888dd27be426a077c29703e602dc228909e81d301341f3805903e60c5417b904f0352426a02cc31b0622428414a829706360c4430c81f3062a416c09380bb05ee0164077814a80b30c6c86282f7063607cc14b831520b6086c093821d0622186414a804d081a47fc42c884f220e44141e580331d2a431c74c8f7f088e42dc04a94370f364ba40a180e900aa01640c281a70fb221ec1469299277a411a188c3e70099087618d80bb1e6d06a62d285ca8333106c1329386816f3df40d590c2809b02ec14b81f3062a0c6c0268619033202dc10e8f2906224274827909f2142111c10d81270cd6425c1e780950bee4c14810801110de1fb4a1b85c508be06a2008c1270436207c00888d500b20c9c4089094862301340cc80b7213a013405b84591ee1087601c80330b36116479d41a99fae425205bc31b03e60a5c05d8199016e0c5402681a882871f5c0a141a9a18e416c093821b00820f2c30c8295218a111c6a18f7f1e6e42dc8ff8095109e2164008910700ae0164a1b902f215a117c7eb40b7833207cc17b80b708b206a418a90568413178c60540b783e6447442c87d705ee051c0f9911d10aa232414b831b009a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x189e34b8627110237042ad85591d9a37dc0d58531113e21544bd4697910237042d388208c4f151c02ec55b0ab201743138d4b0abe358c23f88c28c4f156c2ac805d0abe11ec6b1405d8a76017229cc04f1575017602e86550a7222046e0855f0ab615742ac847f1722189c46486972322417c427858310fa128c6fc81ab1da51a5e02e847f10dd017602788a111020f6c4178499087211746e08e7f00ba1a5c745482f8a721034417809b11912286440860d07b6228422e48c991923702450c4391141232670181ab1dd1228644083db10de130229cc8a10aa214e423f847b11020f6c2ad855908ba10e46a588c39af2179461147e3809e12621d8c7e30eaa0ec2440cdc11cee10cc25e8445097622042ad85591d9a37dcb148ec6910358ac4358881001e1a5cb128ed29137013c58e43b18ea60ec229cc55f0ab615642438d62840f11f469b41b98a72064410381b890ff11f469c486da2164f4a417c55f0ab220bc245847b172120be2af855916fe11f45c248078b46509a2d5c41707bd14be208880b171d10ce21985ab100e375c2978e99105e373425b8dd5113611146e5482f9d32156c21985ab1b6a444c43f88690866201c2d58dd70a5e11142188dca8b571154297c52f099114de01b80411b2114be21988071d3211642238dd71b8a372c2189107109e44746da44339d3210cc29b803d0b5644bc42a889f0a5e20bc223886d1db920be2d588211cfd14de4178537088a39fa29bc82f1d3210cc75088c9105e3a8421988071d32157c2ae88d51d621c8c297889f1186506472488db1f9a14dc21c84ab1ac1236e46d843910dd236e0568609100e156c2ae8559241235a46be91cf2655235641784471d41232675394b3088e3ac2417ce99086639dc228855f286e21ac44f852f1d151a5e04a855f0ab6588c4174433900e1a5c75984451d9e025440386971d663a642af855b086621ac440889f2c623b54701882f096e3ba234bc8070d2d22ee2558d388d2f00f477186971d31225642f888f0aba156427d486f895626da436c55d0ab21b6420b84f928ba357a34bc55d0ab21a5a417c55b0ab2589a410ca552c55207e20b8edc901744dc1fa4697882e1a5c48f480785323a6422484531b8239dcb1d884f220e58ac73f480388220fd23edc06b084a43ba3e7c03d0b5a0f8a3e1c2bd23e91ef6438889108d61d2c2854599841a05844a442d1a3361eb210ec2d10dea4c8a06ac59901aa08723ddc013003a26ca3b5c9cb2a6a52ba0c6c1fb295503e600480f905021daa0c5d2e3031a062a3b6c0c51cad1dae30981ee836f463c10080c5036d1d9e38492ba8ec31014201801f08c24df23add2d90bae17f23acc24d26f90e4e0c183928e9f59942bd43518e660d4239cc2670e711cce13387328e73098c7e7473384c63d4a1a3c0410c09004600883468bfb00442fe472b8022286238ec01113f11bc60088e048db7004450d429380220a4a36ac0111b4d159e0088566872f00441cb40cf8022033a078c01101e10e6e008839a874300441d0469180221eea334c01118711996008903089df0044277460380223e4a2fdc0111959172e0088f548b4b004471e459b8022180a2c2c0111c1515d60088a848ac7004454a456180222a6a2a1c0111531143e0088a788a0b00445494071802201c205cc0110171000e0088002814b004405244dd80221f3a26cc0110ed9131e008876a894300443b3448f80221d82227c0110eb110de00886f0884300442fd43e180224c321e9c011220504d60088134879f00442b141f1802207c20f7c01103dd0ede04d829c876b004454543b388721d121d8d345095657121cac06b0b0108160d1909c80b303046058c0707620ecc56681fd076e01645f18205076a45da102c5270a86300a02cc3b701820ecc56681fd0762302c33b8395016201649bd857118061494ac740599812030445288d911561bec603855900b246542928527040a300a02cc6fb180e1b5402c82bd17610ede1d98acd076230246038c0b018219dc2ac89391b724cf445188a511b20ed45f183ab0df64e2c39486d51d950ed64c7898d057a27cc5d843b385860ec60278bef18160304566927d12720ec4058920d0a4a149cac78c028763302c5f780c124fa24e410083950b0a2f8a1cac011181603041c88939072a2fbc0278acd241a3a9460c852701ba515c601819114650e560608c0b072224e460382bd1762150c39c852729620b0c56643918a5a07e499e91612cc104de09b91d6871b105cb4d4323898e39e45f7431f859a1a2409741cd8b52073218dc01104021caa18ac80b27590b8e3619344843f16dc10f867d2b2a167c39787330ac10b7671c949a843b002450841ed88a2130a0f3c5a1020a3ffa0d7c1ab23c1052e0268e39046d04be191804d06410416026923a801f003c7c680631f4a01747d8810505c604bc7d7814b1e9a06d416e414b80c611547d2412f80c611447d24105801e3e340318fa5009e01747d88455088a11442138f4d1f523ebc0da825f204e3e5a04cc04f2c69003e04c805d1f62018c7d2800f1f46168c0828ef904d611542108f4d1f5a3e9c0188820820b026403184271f49026602e8fb100c63e940078fa3009e041477c96192c6a46147cb8fa705ee11142288fa91f5e02647d984bb1b463eb47d580d11f35041602e8fb100c6) (ReplayFast.packedGroup 6 0x105c8bc891f0346198c42a8121111e13f426582128ca72454777865308261f6c7b946539ece1a2450a86ed122a3bbc43f84271eba3d9c1318c088747013cb0c42fb801e562418282fb1fa907ce3ca88092cbe2ae4105859507a64ccc0f983a328ae179c2f28d751b0913a6892806b80d61a52236c46d009e05dc2ca842088db011c0bb41f382ee597c3ca906f0746082c8ab87571012013c4c084e91fe6099c24c845f03e600bc0248045290a28fc7bc8bc90fe211b422b9107216250dc85f41f3812200242118af901ef03dc0f944e9809e59dc004804718e50e8e3ca88092cbe2c6c02783a320de0164133826304d63fcc81496191e610e8e10588092cbe57e4a2b84e913e205dc1d1820b009e16544508307008e1082274c20b009e29ec0bb8595100210840238dab0a4628ac9cd82af05ea082c8ab87530b2a0e921d1c20b22ae1d54947965f1636013c0bb859508420e8c02386531b5646cc76d84e89177003c5a48417092522de0ca8a22916b21e420c48b3844a3782458c305001d103e207943f24464db2450c20b10022ae475d489f80124e5418d489d857a0a2c1db4895811202344ab488b9e2a25645bb488193e657f208cc69f023121fe0348f4a90df20049cd43b387661262435c4450851218e021893a90bf010401f94d8905f083499347b982c2491202ec2f700ba0c1a390c3c50f3119de33b85728e3b00e40198eee87a33f4c89483d0854b515c152455f85060b2a1e8cad9160e0d8457a405f80be11547b3405f80be12dc213805f097602c422986ed0196453c0df91830e41017e7d180390162109c08e90270e3a190c25e84450f72157c4b68a03035606840d382150b5e0f440948e7120362f7484385c729d217dc04a87f1104a1e6c3f786590cae016c02f86710cda15622afc445084e12f408e90270abd200e2d78f428fa355b4401455f80721f447f18fe71fc204a42af47d18b5e41ac6d58f428f73111425e8fa3007202c414693a5229e0bdc0a387d10f724f4c9e1903a8e3b3e8c2298039016211442228f6f2112423c84981290356157a144c2b72b65059e2cb81e303d6059c38e8289074920863c18775183d1cd6398873503e1207e27995fc9017165448183208b2b07642ca480384be403a1d1c75307452006105815f29411dc66c384988d77007435d46e98d4e0e0c376418983121b141be944a83130a54147844b08aa0a643c681890b8220020c4c295058a0a3c32e80db091a124422584550ee20a6434f8189135228fc00486550dd20d6471d87e7ab9a383cae046e9a3c61ec20c4c69f08aa0a5416082c501b61234248844b0ee21b4c32a913f04a6170c3748359125e38ec6588feb19620622374c2990f1a1f9c16086e88fcf1a8ca25828f1fb11ba63748af30fb31b146e347ab898e04ba3b8c48d0e7e12341ca8771091a11fc34947718ee2123423f84910d3e0b141ac8fd701b60a54ad88e3a8ee3123422a82c7237655823a8c65d03e11cfea258fb902ed1a5e20b841d1e79057620b815c8d2b019423c464383da131231fc695025d189e14386d48afb00d477d455f87921edc9e9453592e23dac5918529164d11c623884ac866f10f450242f39de63d047858f47036a3d12111d1231cc5081e01282e90515005e2a98017037d05c687a95fc802f30fc29a867d044605c417982ef002e007c10341718cfa0c5c0b8421d853e0cdc31f417184024b648dc8535263205c4247871d008a190c0348354800b001410e455d800a1dc22adc0051d95156600291b68a6f00146454531800a5492297c005272d13ee0028c9e89f3001445944bf800a1f9a0ebc00503ad129600287aa894700143ec445b800a1d42219c00511f110c600288b68833001445a43f5800a22c21efc4bf10c50f5ea988d048763015c9f9407180e2095a103c15f06350466579873e822f1c4c3b4405d8ace23d2002c05d08b6001408c89b91c4101760028dad00ba00141ef8ebc80bb045c02e4119800a017422a8eac800b001408c80410aba156420b83d709f504661ef805d0232115474e41198762017408c8d9f022f045c8e241b984164c9a08cc3b1083a10c42ae85592c5a21aa002c05d0372017408c82070916081c1ef8df32c72001423d886e840f0fd46c88419040e156c2ae85591a8a10cc6a5420787ea364420c855f0aba081c1fa8d91083200142af855b08fa22ea219c4ab00090fd61ef8df3238a0172002c55b0aba15646fc841707ea13ec00284a511150fd62ae855909f6156c2ae888b111e21f442a84a30afa0f8a1efc4330a6214dc1d883ed125e0fd442d884f07bd10ce2988627081e200c42d884f10be223c29784330aba15649b684f91bb61b7c6ca8de28c4f37fc297c52f0a630ec47568413112a0fd222dc29500b910c602e845b08963acc2188ea08763115402e41b988aa37ba02ec627088e22040dc8dff082e0ec4410805d0abe156c43f43b1910206e46ff88210c4e01742af855d082e1a5c6f983b108da34da0dcc05d0a620ec402e8531037211f441088811b82157c2ae8b8d103e34da298c05d08fa20844058627110237042af855b1f9a34e4298881f8356207a298c8811b82464442a889f0ab615642988e371c952086245805c9017189c2248dc1110200f42ad85591dd23b8c464889d0b551a5e44085a71b8200f4208880b07c5)) (q (ReplayFast.packedGroup 6 0x301c6099271108a212442188e30f9223648a1807711862f3c9ce932717b61d2460e48c386d21074a85435b86b20da41ad811727062f6a43fc8ab167e30944378549185521be0fb85292845202ea83810c8fd318dc3bf8886886311bc9cd42fd8df649dc8ea86b1059a3c0c21842ef83061bec2ac4039857a21bc14682950586011c86382fd020a049402681e706f2162c7d98423205e3dfc8509047035e171c01c9191079617e43ce8dcf11fe213c1c486570cb24fb417785310cde416a17ec20b22ae1d5493b880b0ea60a3402382370b163d6c82d91850c3207cc206965f1f660bf40938aeb239a1fa2405c28d041629ec8ab875524ee1d4c40581f30642109c0de47e9a1a21b7c83e47c78a9e187496c4003833a000a0a5c04d0296004c88847bb8a9e026cb28479584d6099419f4793a2022d12393c09b0e851c5605892da89eb013c292961d0a922d748de81170f2613d43688525237a1e4c2a6820d16ba58740278cbb0a562ac45998b3f167257e423e835912562cda368c6d117ea3094569847d29c6303a368c59917e62b4460e94e308fa3032365cc17200e2cda360c7ad25f20aaa247c281091e0eda35dd02111123ca22dcc5b9025d1a5600487ba832306443dc42d585aa0544a6142bb81ba072c88a82ba8ccb178c65e46639e12110a323c1ff03fa2c1a322c1fd22a5104e2c5841288e31c545034113822611c2313c04d294d0e36133838c8023078c00846258d821bba145c6cb0515167600986ba8afb010c2be411d823a57da1cbc1e5072d165e1ed8fde8ab715a45cc45178cb2156a274c3b91c55139e0fe8f8889631ce44fe41cd84be0732237c15f142d113e6ba8d70832700240c9415d82ba29da1cbc1d9072d0d3e16f834e8827165c33e8ac0880f0b049cd43df85961d140744117822e30b4a738117185a15241ef8117185a153423743df8962045e4ed8569022e396c61a8b4107be2fb4203844f1862104c1618ad888271bec0c1923724321f7490280b10c1a2bac88c88a3114a09bc209444f858a101e5fd89db0ad2045c22743df93b615a408b8e5b07be4aa45fd43df87be2eec4ed8569022e396c4d389a305862b6420382c518610f7e08b89db057a0b0423741178ad2139c5fd83df13b6045ca6089552551045e27381172315139e0278ad907be1c3408b8c31134e268c15e8bbb0f8e481429295848903489c93f43df97da276c5a081830ad2045c7348c310e360f7c5fd82c315b2295c31792e70a9e1bcc3858c2712aa1b1c91b90c3085617dc058895d14fa461483c43df87be013c56c43df8ad2045c4ed920d2b3a48f429289551092211c385887907be10e423d84e70a350f7e61881010ad2305407483df0931045e4ed8569134a0b1c3c38ad90c4a0b145fd87830a9e370c91e848110922554455870b247207c408b9375091a515a273c4ab28ad12c62488c2c89034aa4616446f88de1204604804f18622fec56c94e308fa3052240c48b08df2fec616844f9cb64aa2209c83511b20a749bf9195009a0b343448320802f49b400b8b2080c70c1403141a98b4e06a2203c7c724090f3e13f829c87432d642b888eb114632146468b4f1122565a1b8c6c10c890d8e3c2893103e103de00480f709310a4e77586cb003a0a2e7438f5900723e3a0f4c7772c8a16720dac6fb265d059e0c1932e8177007414b8d7b1b55007600e8049084e4494229846f01761154027816f079e019425d8099131659dc81380910b7612f40df8125088a059c1b8857714961d4c3ab82bb0a3657420b3c0090932197433084370eb6059c3ae86e30a361a540da8d732b8d06d6a2b90bf1fe63de40da90b082cf141c1d0819c8177013c237842701761154a94864309321974330844f003a3d2c032812502de0174228845301960fa432a8445079e0244b3b902700120b0414e826f06721d740b384ab24a20a2c2c881e907060dd436841e9a0065734ae195c70d1e07a44e741678c4e067205dc01d1e96109c0b783cf012259dc8138099009200242a683e90922111422893770fd20b2c3ab89ad125a0a0c2cf827f0962067200ec11d003a1bb425e961d08de007437684bb232e12f42dd84450a36109c22a81bf00be003c34f94a708a6002424c865528963ee439385f1204e4e946d5816701760a4c4e381ab08262cb41828fec8527430c4128ff4803b026422a804908a611bc1b1814d0b7612ec25e83e7003a449403380691b56059c8e1945682cf003c85f8ff320de42e45e485a30901007600489ff003a00249ae840709ce0a4c0ed875d25b250140b3831c86c702642df846f08a6012400484270746017c22a844508a254a4892811d046e019c0f991c309320a34330865d02c619941b195bb0a2e257c5e4446f884e0124237844509d11206182926e88df117c22980090eca1d5c239846f0c8e29841f484550c92114423e86630962556c24083a3024a1bbca9490f121863dec85490b32056168c2e285f7286e085c961448188a600241f486492ab611bc22884b108fa120422a86510c8e11cc22887652a52409c165932b2cbe43c434ad0bd0d1e515a329c5af21210d4e0079079060a453a0d1ca9f06a505361928a650dda45ba05dcf671eae099c2d481a30976003c05d814d1eed068e7b386df1efe1bb4a418689064a3d9c3448a1505ee003c3298f710082) (q (ReplayFast.packedGroup 6 0x3fdc6b681768793269c25e84b71fe2003c094801d1e0e00cc7fa84551eae41e40a284450f9a0f247f749a788a2130c25bc00f07ce3fcc00e8f0709763fe425b8ff508aa3d5c20e860d0a4a1c8c0d58743037e2e2a4d2c9a5290e21643fd8e3310a623042d1844722623fba4d2c03d07b602c414e88d7125e18142fb84471e59268e42c87d7239645fa2e5c40d2ce224ba1f2c2b104fe172a111c22307c925c66028bef1b724aa2480d16b05f50db60fe92e122850d96480836506da330a47dc261151d108668484211aa91e167dc944a8de30f141bf837913cd1a8605888368aa74dd499a906086c7013c0048b111aa607f41b18c950d422e1c6b78553040233d46ad92a90a4e46b46a68cd1127a4e4c6a346a19aa6067c95485250a5a57646ad870b0f0a336c91c8d6d0c3a1bc21b1c009070623ec5c38d53255214942968d5b0d420d8a47dc201009225c22b5c5491ab507be008833903dd064655b8191161903ee2b5807701f6098447d8d091e422fba47dc04f04c223ecaaa81fb078221243e49143191d03eeadd815f06b2470cadd80fb26020d6407d91c1134656ec1ac950104c2445c24d89a51a0e2dbc681967f19c126964d192a914ae271a4d1cffb180926865c48b81170a13cc1394261ab760d64130896f8d9e4cac3b2c47f1f810986163826111f61d948f5856b00ee25bc1b68c0528ae51fc23f8bfe92df3f24add815f06b21d94130865f1aaa05d410084211aba1aac58b853d08a216e23b2d5bb02be0d648e14261ab76057c1ac91c31a0a47ac68495bb17de11fc1ac8fc119fe0984194953084c30b1c57d81fd0ae651fc451826122c6167691282c1188d102681294ec81f711fc1ac95bb01f6462c027847d0ee21d1422283b30ad60244a4e40fb809e3f044df92650812167407d876508fe11f44b7838b1e0125bea2b8c188813499420485d124ed23ee566836d16251566a5780b50c2223ea210d27d17110cbe07184330ab2206419787ac845707d40fd8b6e81f348fc8a140f78b5208aa074c04f01d101261f3896f08a25874027914101f2026402480910932194407b40f992de013c8a083e7084246fc228961d231e05cc0ad8499088a42041f580f892df25bc0bb86951e9525be027817502ee019c4b7499d80ce4492210c451084246b44ce86ed07063d3a4ced1ad0d4e3aea210c04f03ca49e421380490841240e012801512050be612682f8932f060c0eb4981807a52321a1c3431d7525ee4ae80c092e31a9c7d0495f8a0257844e08529168525762f089578bca045a4aac45f17c924ee093893a846716bc119411186820f0c1e28110929f0d049cd4949883a222249dc093027e4ef249ad231266a4812170c24d05c2284a304c4c108ba12ac30492089267387c6aa44eb897213aa498c411210509f61c4827c925709fc54e43638f0a0d8a490c091084259dc0ce491f987a08ec63b49178aca131a26cc2bd07861362489c1d7102e0ab2481c2811259240666b83611a2923e671f84592c3923c601a8f1091cf41bc836904d20ce41a42078fdc91bb14642c248db83f607dc55e485f90be3e3a3d5c7ab070d23568808496840f081c49b46eb8b464c0a1d3c2cd074d0d8e54386eb15e60d8c8e748cf89e24dd2464c4f129a9230e21583ed20c10f1eb288d6d078d21fe62394d518b106662e38198904f28fca6895608e4f0d0408846bd95622b542968ada8c3f331435e8d1a8233002430f81188aa703542a98727223d154e2a987bb8d3e1d0a393c69f15c91b4613f8fbc827b056c09e4563a7ae05e42b14523a9be20449328e55222d13d618b891088f304141be858723650d7e225847883371df41b492b482cf13d46158727022e1b440cd84f3183a082cafc84f518561c9c08b819b09e63074368816718661eec1bc837f17b62f3c0c3868d17d6254495c8c2483371b440b38c3309ea30ac3dd852d0e4e045c4a988a3114a458c46c820b104e148c5e7868d234e0d7c467874b0df22f6c5f58c2502be066c0f780dd289e09bc15882ab1771148e41383590da2082c27a8c2b02ce30cc3dd8953114e22142968775009e2b5c4d0899d05ee3f14afc8beb183a24cc5ed9157075a055c26f875309360af45dc80e31202283c0be953918490f561ea828d0a45209e368820b09ea30ac0b38c330f76254c45388e310521c9c08b89a1133a1b845e78fc506fe2facafc8933183a2f6c76f831f262d1b463dd816718661b445fc47278e4e597c5fc47278e4e1eee4ed8b3e8e93036c2a88359122d1c9e0b38c330da313d493e8c2a82cf153c0b3869f104d0d6e82080c282cf13d4615835b240e2fe4489835b0d56059c027872686b7013c0b386d1167e13d46158bcf06b6153c3dd8beb179e013c58d809b06f21ffc3a18bdb278a1c2c1678eb920ad0d6e27a8c2b17f20d6cb008bf909ea30ac0b386d106b64374424811710fe0f9ca9584c10d1212ac3928c1c8da3154c04f416793b6013c27a81171856301c27b8a57179e2b5c7349375114620d459f96a717f2153c31792e716365944379837917d6059c5ed44f58a92230c29284f516ba2fe227ac04f15ae230c23e8c130916301c6198525077207ec2a68b3f0a561b44106961d09ea045c4738bcf0e924e745ed48c39186153459f48c3a9ce2fe40278ad703ea151c106961d0a92122c08b847d1866) (ReplayFast.packedGroup 6 0x13c587847f1a760f1c00b804f161e06d41be83b923d611fc38d836c83ff11fc02780170a9a2c3c1dc81b506fa47ac0af83591a76280403b9144836b0ee416186d304c206d400b804f24ee07fc11c81fb1db221048b1849108fe34ec91283f28627450c23f8d3a858706d400b944b058506d600b804f0d8a07fc0da82c3892235520ffc491161d06d623f83b90d8a09843be8017092234ec48a8a008043208c6ab868d04d20c4a00bc01701aa07fa00bc021038606d4a6a88eb0a4a008432f804f00120b0c00b83751b861e1c2bc81f10e16156c88b847f0f25005e3c3865f002e19740f8870702be45140488937227e06fa161c1b511d61494010865f25b107fe0da94d511d61494010865f25b23d8429287870cbe377c0f8870b12de156a0dac3b906b204067b08260804304043a4815f0202013c3c181ff0ad20efca6a80c7109222ac8a2807700422c2c500847f07390086080815f228a013c3c1819111d6149c29280c70ad20ca401083952b1e11fc69c41018202013c3c1819124fa15a41dc8261084223aca6a84f312b64c045c04101818e0d640278783032249f42b487491ec20ee44b8836116c5031e0c4878d009e1e0c0c881ff0ad20ee41df88eb12ce21142928829018e563c49e8971156e2e0423f8b7f140201dcb1f81010d8a0df4377410196a22d8c784939306322da44958b46818f23ac2b4800912b60804063939f235a0404648419185862c52080c1ff0f060efc420883511d6149c4ad8ccd1ade4b8c678817d03690086027845f09321e0c1dc826102020b04010410191d614940278b1512ce149c0c840218202117c24c846700420ee413088eb0a4a197c21a83ed25b24caa233c10108be12640fd83b9058605842338261077e28044758967108201dc2939163228a2e0c4b88b472602582c5b1446782c207ec49f83ed071e0d641df8a0112ce212403b8879228a4a645a3443582c203940fd83b904c20efc50088eb109201dc29288ab10f2451494c8467168e10ac437926b18ad0f1e1dc826103f60efc60283c707e70b0462c43c79082458c42488792532582c1f68329199d0db60fd83b904c20efc42488ab058615241ce80e506da063438a89a0873b34fc69d8e931a6d0db616181fb077209841df884122c6212443c83a901ca28040c6807701660b041b69457078e0e746aa8c5d11d64a640d2c1a512c50f1e4209163109221e4455865f0caa351462a886f259e48943a78b56873b039432f80090a9e370c4209163109221e43c384f30d66316432092cf0556582c1fa842b04de333c379860b24722a421b6c3b904c223ec6fa887e86c70b0456e42c38586062423f84911a82355c1b1839d06da23ac03b85251cae271a1cec39d18150d8e605847f1a8212446ab82c3031224f41b1839d86b20d9c1b08c9919aa1b1435391b086c7352407281fb07520efc1b688eb031a212403b852510f2563cb1f8b8b034a075c4b1815720c2335421591bf137a22da161c1fb077209846ae83bf109222ac43c82c308fe12446a08d5726ea23ac4c9852502c24a8c255890d0eba230c28d42c3877209842488d5711d612441dc8261138e0b0cb25807708fe28046a042c38922355c1dc82611aba264ca6a419b8e5a1a348d381e90e961bd437b86ea832f16a42d18ff6829f07f4115854d1a0904fe90b92b681af19f416183792ada02440cb40238336008c64a81f306fe066a011c19b04160d8c0cd814f057a008c06b89db2bb204fc1e38d5b2cbe059c6ac836b0d1a41c486283c50e4e55443474363829e035c6a989db170e07e401195d9033604fc6a683631ab6082cb2f81671ab20dac3f2868d20e216c439b90c5089e36549934363aa7e0f1a0a7c02301ae276caec819b027e33d40b3814f059a0b3c66888bd1ab20dac1bc9070829f066c09f802301ae276caec8b8719ea0b0c58882bd18b6038c1d582f71a9a06146a981f92296415c41d91011156075c0a7820b2cbe0d8c6ac8d5b0b1a552c3c592e7222e1d7c26e4363833605d41c28379152d066e0cd80d71aa6008c6a68d5b0a4e4aa4683419b81ae354c683802303364b6caec92a88337035c6a98d070f06008c05880db170e57640cd95ab1ab233d434f862f0739066e06b8d07004635345c395d9030a066c4d9413f809e035c6a98b1103fa008c6a6854f1ab61be43ba8a6314ce12649bd855108be228c45488af170e458c44890f31096061436396bf2b2e49c44728d07057a316c1d780e3054e128c085810d0556015c09680b3016a18f421a40d78ad6539c683854d170e07dc0118d4d0a5649c40f488490d1220fcacb849b0c85008e06b85991a8e14cc4d4847d1a7a03941b18b8703ea008c6ad89b91a0e0ea43bb92711092210476887c910f21d4c9449143016602d403b813f0856463c290413f906a298c53392cf08ce11a462d83f30c76530467a8183197e129413c8153027d008e06b862f004526e6a7380d686c7153406bc9a90202126429d83631ab6354c5318a6701ae494c5c396bf19e90d8e1b18d07136f1c2c29e95849367295c64a43639aa656749548525136626dc6ad8439287a12ac1b1844e936f26cc4d48d5303fa1e0c1e0884911564cf406b8b86936726a408084989353013c58849a78cbe0b2c3e6cd6d0ce341040f944b78cda19c41fa4131864e04c21e4c01d0792)))) (q (q (ReplayFast.packedGroup 6 0x216c0bd887d028604c485585c5081e133482c83f9094e0c5c33e894f28fa002c2c19493053e09f48224143803a35b484f84171fee5734ad141319ada459c408813120b1025e0078007003a009c09480970dbe050c7f585a7008206a47e3841707c6215444791a109fa3fb42658e96828716a41338a3a812f41cc003801d08ae1302013d0bb21323fc46b6838d20d9001e0038f29004e114c79a40278286003c38e802723a2001c79484451e5a17dc7778f3327a61edc3df9107118e505c4778f2f09763cda013c00708a23ca2003c1431dde05dc6b68f352322213c8828097004e3c1c01e828d1e32024c2fc905d04f21954003829f2282045a04bc1431dde05dc6b68f35004e3c1c01e85a72322214c4608f310db21b7436b800f051a3c643ce905d1c6e17b432b81ab0a61009e11283db02863bbc0da8ddd2b62009c6b682f71e6a06c479981c3012e3c6422e88d7055e3cac2e583db02863bbc6b68f35012e3c6401e85a707c6213c429885b11821434302857b1e6e15fc38d8cd90da63b6c8ac825300a20d044aa88b8838708946ee8d6d1e6a009cad881431dde013c32a80071e320abc165811105423c720d8c1431dde08940da8ddd1ada3cd401395b1007a169c02781c30caa196400385e51e320f8c157884f10b2214c16591070f7e23040888f1d088e0c0417f8f2d012a4f4ca1c94c503624ba20e1cd6d134906d60a181c30ff2215c777803d0b563cc20a1c2991e6a0a547838143051e3c6422c84551e663ca402182191e6e003c0da93db1e4a28bc11182f705fe56c438d82dd1e39086602187230445050e14a82331e0e0864ad88027051e0bdc00782ff1e3a11548b38143132108660078f31043209de22a9560843308cc6b68f350b461b4c78394e90fe61e8489e8f2b007e26ec2f78f130432235c78c4219846635b479a85a30da63c1ca7487f30f4244f479587f1220a171c78994df053e206c10c423384660a547834233836a3c9210cc44b1e5903ae1468efc800f168c05885f90c1a086413785e50bb6001c0ff8f2904660a72003c6590cae17942d180b10bf2366c13b866b0cea19bc3398f371e5e0fd44768007001e1c7409382b901d612ec79440eb91fe03ac39442b985ee0b4c8c2879d1e51001e13b8f07000e0a8617f800e84ef02c4306826f053a3c742f285a3012617e40bb812502963ca4789803d0f9e23fc6f88981109e1bd40fa9105277a4f04150880b072508ce092817683ff0f2c90587ce812f17e479485a7007a44b430288bf081a172c49791071e5a50ec7eb40279e0e3774ad88d6d1e6a001c013829f055e3c642fc91731dde115480580431e51009e6b68f351e0e16a4a6f80271dde479c3fa88c122623cb4222892f1bd5009ea6f802708aa37aa013c0f31e61001e6ee8d6d1e6a3c1c12f85a92b62378402786550bca195c32c85db0bc60ae478c81ff004e0a7c15b809715d609dc16182331cb2001c79683cb088a3ca2161cd6d1e6a196432b85a91b360fd4379850f1e6e294c333851713da001a13bc04f0f822104084945b057a2b82119c66f0cda3c744888f2e812f37746f095b11e0e16a412f86550bca35b479a86570cb2176c2f18027053e013c15c81ff1dde3c6404b837710223cac1e68277000f17e410a87ef0fda1fc44078007046509de16182771e390b0e78c8317001e3cdc4468e411e52113479642778cd61a9c79b4097853e013c6b68f350caa0ae40ff8f191b360af404b832706823c7413b82c30ce619bc1fa42c3801e00fc0938dfc84ef013c3e088410212516c58340979ada3cd42fc82151b36204479583cd05861fc4882885b0fde09e413b881b0016025c37f83f907ee1adc45a8468858735b41638f34804f013c6b68f351e0e0ae478c85f9042a537c3ef8f2b02220f1478e802707020dcc1288dc700a21bcc16187f1058f08cc01f800e85870f3442d87ef07f20fdc33781411b1a310a15cc2af03de0d241658aeb07861e441bd85052b7a0ce20ffc0b1044a183414e41ef855e0d24165837307860f1415c95bd03dd070e2d48e3329923bba0dac00f060a22cc4b284551e51066e3c6944b232e0b043ec418d86ce0da408b402188b2008432f874280431234010913f072a1e1c004865f1bbe10dc354875a804305dc0c684550041063606d848d0f0e197c163804502de0634490870b0e81063632f870d1c0d008635486ab031211fc24680211fae0b141c38101925e005a010c6ab03121e1c32f8ddf086e381c38692d908fe1234004875b00120b1406c80c9070e235430991930ec1005e248801706b20b140804017802e0084162818d25ba342a0c6c021058a005c06a837518fe0df4684804f15f6053c682868d23a6340406a837506fa080416288f706520e548fb836280430b1400b8d0516de008487988a9033647ac0c6419b802e4cf40e18d0a8043066c7b0847f002e013c6828cff111600848f5801716de0634451916317de09942ce419b802e2dbc0278d0508fe33fc445802117de0df48f582c1188e063445191631be906366848ef52d0254c49808d028043013c57d914308fe33fa00bc491036a0dd41be81ff06b2005c1dc804f180a2c3c52e8a5f170a35548f58c9303f60784422884910861f2443c88d906260b0c6ab847f1a7603940c68021016606ac0cd42c3836a0df400b83b923d6) (ReplayFast.packedGroup 6 0x455a037c06f1ada0b6c1758ca90c3a10d415b81db043e0d52175c06f1ada0b6caca82b79ada114c224845708fa47cc7b6425988ae15da037c62f0c5a188403781290cbe35b43768413098e1e6417c8a590036547c15b82eb04b2114c49780d514ca24ca263c1292299104e6b6862d0c42131a037c65f1ada16dc33e862f0522526c8cb96990b664e3c00d82f929da26b4037918a85f309348c541298cbe35b40f9918b02520a4432f862882530be4313862d0c4235b4b3484130252148c6fd801a85f335b40f9862f0c5a188432f87990c76131c14482f9025118ee6b681f30522197c8c58629a11a1f8a313c2971ada0c946b682970c370c1c32f8d6d224115562aa95fc8c270f247f5460d9d7e22da251d52312360b1a232c07702ce0f04954959d1092211c29287c910f22334309863712ea128c30685fd083a09c41f380db08ba11942144613836e2cda251d2a90a4a538c93f923112ea02c4018842b0c1a02545278c0a812b0254293886d25d103e60b380f905ea2cf459b8b33047e490a07cc4a317fa07a460b80f92495128e25182dd17e22fdc072852d0291128e925927d1092304479c8232860b0ebc07184a280c7018c7fa830520e1018e7da8f9500c63e8a1b9c1fb0a7109461b982bd04a116666ef85988afb218c2be885e81d7005c4f0404f809e03aa0f7c04f03dd002600491488323013c0c842f980120be2302c04f13ad0b8600482e08c03013c46d44d9809e13622fec04f0d7917b60278646891f013c24744138012104a0d1c0090345172e00489868b93013c79143df809e0f7a2e2c04f111516fe027889c8b63013ca81459f801222522afc04f0abd167602787708767013c1d94535809e14d204ec04f01390cde0048336876f013c1db459980121d6a18dc00906350ed600483b48b1b00242fe438b809e0e2a2c1c009234515d602789988ad7013c585454d809e3b9a048c04f012110060048400895b013c256453380121b52283c0090a0d14c6027870e8a57002446f452180121a4228bc00921490ffe00483fe8a2300243b4450d801219a227fc04f14e913f60278fbe87a3013c1e844f5809e3eda277c0092039131e0049076895f002427744a7801227ba24cc0090ae911a60048d9888cf00246394435801218a2211c0091581103e00486c887f3002448343f7809e25621f9c0091cb9006e004801a879700243d843c780121e8a1dcc009095d075602781d48747013c57c439d801219221c6c0090c350e26004861281ff013c07f4381809e249a1bbc04f12450dbe0278aec86db013c5704369809e2b8a1b1c04f15cd00b6004802c8673013c5684319809e2b0a189c04f15890c060278ac685eb013c55842dd809e2b2a169c04f15ed0b2e0278ac8858f00242cf42c3809e2b3a15cc04f16310a860278afc84fb013c57d4279809e2c52138c04f1599096e0278b04846f013c5744233809e2b52118c04f1625088e0278ade8433013c55941e9809e2b6a0e1c04f15dd06d60278ab48363013c59441a9809e2bfa0bdc04f1605058e0278b06828f013c5934143809e2c22098c04f15a503de0278b0081a3001c13483c881770fac516409b92be30a44e08c22812f0eac4cb4067803a28fa021c0470746013c78d91252cee0244033806500864e948c28237051a162c04d872b012e153406880bb2cd203da05dd1850175034604b854d008e4494032809b0e56010c11b858b051a46149d28067009e0244b3b8f1b06f203da04bc047224a019404d872b008608dc2c5828d230a4e94033804f012259dc78d83a301a2025c1bc89db01ef13142648eb50a2213b40ce875d299d0346023912500ca026c3958043046e162c8c293a500ce013c0488f1b01a257d475a40d1858a4494032872b009e024405dc38706523ad204dc047008608dc2c59185274a013c0488ea908da07cc106809b0b92005c178913a81370e8c02780968087013c1d1804d08da07cc1068043012f03ac24c4043809a07cc3138043052a00741468da3009a011c0278f1b052e0e8c04b84b908460984837904d20da404c0689068812f17241309039229e419c8398e371ecd010e026804f0b2a024478d8297008e0e8c004812f0cc2197402185bf088a0a3414a84510c86058c4d884c7257e389a021c65d0cc204bc023912500ce013c0488f1b046a010c1949613122d010e539812e804f355c68281e91a95002e003801d001e002c01380431fba3fdc7f586df0b4e010420b83e3035221547e3888f09fe15a4007801d1fd601042d383e3109e4414004829102523f4414f8097049a180440d8fee812f04a415a82890cbe013c408809b0d05010e00780270cf600742d4803f0086025c83386df04ce0c1413882310fe21fe43fb87f3220a1f5441987a106de44f41939095102240842e3825b01ee413c09d82f507120a641488f71207e46949438146812f003c01f85a9082e0e341f1884f10b244143fd8097025202ec17d94208253013c4d340bb81760bdca1040bb853e0a4481c800903820934300881b20d5025e007803f0b520f8c42c87fb01760a8a021d09f071a41ca013c01d1ada065c84f8ff70086105c1f188590ff6009cae682a2804f35b47fb801d213e010c1f188590ff613d482c82ff2841002e0078007003a009c09480971ada065c84f8ff70086105c1f1884f220a)) (q (ReplayFast.packedGroup 6 0x1e344ed837d00e213f408a8bf717e22ccc5ea80bd11061f745fa8bf320ca1b0c8a3411589220d6408c837d20c611fca6a8777077a30445ec88451092221443c92950582306c5db8115127d031e1ac811909222fbc0638c0481df0464374865f0d2e111422880ef089212ec24889db231e147404d444988fe1e342488e9f2c6e1a4c3028f4f1ded06466ae8d0b0efa06421a4c2c1069110d60c18aa687e32dbc4758b84814f029c39543d58c263fc48fe800e82e3174c93a40e181c20432010c9db02e2123414782c508aa112c2488395008644fc010865f0caa019c3f389708747342c6ab878303210006000808282e3247424684552ac20e8c225845502e205dc02682f70cbe195440e800704d20a3c6e48fea874711540bb89db058a0d640108e4683cb0794178c269000d05c6246817704ee05c2151c0bf076107b64ed8b76813316bc89888c70ff60a8c216400d801a0074262400d91ea0c1c0f6834505ee0034880916d0e2e051c087400d91ea04ec17b91010d0e0c1c0f68341056e003404c85c105e2462c13f821d053a011449642f1860e0bdc47a800d01320adc0f6930122020d1432a848d2cde0e8c017847f29a21644221814707325aa45ca8309283507b617b81c105e207b4acc42f185ee070417881ed0379043ea60918a80c711142248ffd088e112c031842d1f4606bc7b3406380c6398201ec06b074210b41ed865f1ffa3e8c2cb8859007a25b41ea8a2e807b3e8c0bb966f085a01ac01e83f1021e514c2c885d12546110a1f8c7bf0fae24648e592c0874310b41ed865f1ffa00f47eb8fa3074224c448c81ab1346165a1d0c3f102ed047623f817700d610b408e8fd707420fc600b84068743197c32a803d07425134537411d885a01ac08e803d807a35da08ec42d0cbe195408e8fe9289a3f821d0c41120fd047632f8655145e12c4a2683a080d710b40bb8045023a01ac32a865f09220354010848d089644fc16283db1d4625c42588e65074101ae22583f102ee011408e84350b021f8c03587450eae46ac8c5443588960fc4147906b085a0f6c0948ffd019205dc004840d14f610b41ee884f220a082c8c5829f103640e21f8c177091644fc2c0806529ce0fc49bb442d80be419a209c42700850fc63ab857487ab0d440d58bdc8743405c12f8fe080bf017c0bb436da28644243b5433780aa015c9b2433186f20af487441c98db2072499642d98ac61744377417f81c605fa13dc057012505fe0c1817f0d8105460a8879e83ff18e4071877f03fa52bca5f852d1189024e2fc80930062020c3cf87af220a1fbc16c827a81db0cc40768547074103b620683e7066e0cc42a38c8713b62d3c1d88c8906da0f5429d8c850a9e323437c96870936149431b81f501ca1dfca5f83ed126a10b40c2801b13aa262c64183f1093a13340768ee11ba23aac30881fe866f1164198c01b06620e8419b89db169e0cc464384350a5232141ea801b0742104c64687bb15d60f9c1d88c8906da10ac21e87e909e6320c8ee8372886b0cc41d083b11912321c3bf83d500360db40728423926a10ac3508a4e88270cc41d08c8713b62d3c1ea801b06da0ec4644852d126a10ac19bc337149d0e86643836d13b62d3c0fa83b119120f5431b80e518fe0e84646852d2afe10540a4433189160cc21eacc8108f60cc619883b189220f54646836d190e14c44ed8b4f091a31fc99e88a921e611fc64083b122850f562a483d5190e0db408c8aeb08fe3204072864517850f562468c7e866f02c4643836d01b62d3c19b8c89004211fc646934f19010cde32a833706630cc463f43378896115422c80c9016211ec640836d01ca321c3bf865513b62d3c19b88370a523214214819500110ec60408bc2874331fc08c8aeb0bc232221b9c4ef29b90cde1988c7f07da321c644836d0a620d5464083fb19060cdc5758119191a14b41c890f7296231ec03b8c3704fe3ef42e6817686ab1204a57433789e61acc27081cf02650cc664485e517850bb63f184450e8904660618d6d02310bae0b7804885b727cc2b842cf8cbe18c20f2ca1d0c25053e1bf83d4822707ec0a740a7814e044a0edc58903c900460ed8010856f0bdc00d429780e20e82148c2650761001635c800484b31cbc3b342118cbe1e920f2c591066d071620686510fc50626167854a81d7114451f80ea828f19843a84029985e051c66e8d67005231aa0bccc2311360b5c6b14171831203aa09bd18d026d05a61d783310666244a099c171038904a68208d6d025205da038c3f71e2a0dcc2e2406f804a118200dd041052e006c6b6861a803735b4338862f0b6e01bc00d86af1db6410433d8453026611f40b48403147e410403841338cbe006c22990410b6e1abc33d806f0f3204a43f1856108e624bc038d5bb00e1006e32f918b0036197c148806f208218a200dcd6d2d321e3c3128437003501be0378d6d0b6e1884211407180de35b414b88e680df05e40f2806f02660bc42c98d6d041a01c20bcd04100de04cc6b682f102520bb40bc858b0b2608420f2c06f02660bc434281e505d9087e6c28ba51a6240546bf41e583ca41042c585931ada04a40bc8211852217fa0f2c65f042208348c5829126920794787825880e346cc0bc80708423084410f41339ada04cc82081771ada470c094406fa08201ba10fcd6d0f2e) (q (ReplayFast.packedGroup 6 0x4204cc49106b2406400591eb08fe01c40378191138e1084160809911d61f842b84099999e34ec6a580ab18b1023e013853b0991009e23f8011009a0c5c04784b90a7614943568a570042197c1628491001601bc4ed8071053a09bc160868906b2026405684e303220a1c210852107ae23ac01340ad80e200a405684f7018e045a056cbf7189a34b46978d23198a3444abb80ab8df21ad444c402991d600a43bb83bf1092210c3e488d902f229a459e8b9105ae14e204cc011009a0bdc700408f8042197c23f80d080df0dd40084063885a0f6c02180210cbe11fc22e803d00c5004623f808f002e004404c800b0042197c14e82c5058201bc1ac80ab01de1b343678345080602b408080f3081e16ec075845c8203003477b40f38f8e5012077c15f028e0d5c34286070732081a063c0c71a2a058c62880811411031e86e884910821f248b180c718c6121415c40c785ae4b2411140ab8016124457583b10efa4b145e6836301023182037c177011e3f0403380168023023c23f80171fae02ac06380f3069a051c07782c500de0044497406f80421c34037853e81df03bc8b2817681e703bc06380ab0d120b14248808f002e002c5759127133e0ec44ed928f00e21ac496982a316c903be1ac800b018e2bac23f8fd7011e005c2488329058a179c31540c788fe3f5c04780170132031c07780f3169103be0478099002e031c8b288ba818f11fc7eb808f002e0d041a6834b028e031c0bb80210cbe59bc048916526723b02063c451147d02ae0478099015623d41a083068157026432f80ab08a21704223847f1fae023c0778101018e10c415785828203002c07540ef88fe3f5c05582c50cba1984047834d018e024400885790941031e2288101011d0046047834d028e0d2c1a0847f0132002c24889db0122004499c82a3018d02ae23f8fd7011e005c33080990042197c0778341069a0d2c0a3830701561174497859b2cde024499c844281df026447a847f0132008432f80ab01a302b422e40ab858a124423f91651fae023c00b8099015603cc5b240c7813639f2056c0210cbe0b045f2829c8157459406840a7804254a204cc08f002e461408a408f88fe002c4f080210cbe0b143b7808f01320a74330865d0582004423f800b13c23c04048811d13ce2f9204cc00b13c20262047c00b13c2023c04cc04302ed023e00589e1058a1dbc010865f053a0b0423f80210cbe19548398f671fba0264412906b0be2111c056866317c9002e16289db00150046010811d088e0e82005c0a702ee023c00595b10cba02ac06380a702ee143c37983590d3e1a240cd847f092208e47eb892f002e0e8c16082530022584c4b58e111a09023e32e80ab051a0b0434f8689014e066c063800b08fe143c02693cd0de606fc009802f0a7612e4047892f2c421012047c49100e2195400b83a3004e47d404781b320ba3542055c6ed01561e3406380a708fe1a4c49783591d3e2f9c32f86190336002c369849100421954160828d1b8e06cc1f889c3146e35444c080b519b102ae3c686e7018e029c23f8693125e1bb41ac8be70336002c32e84910cbe172c06180ef088e14ec305847104de138a053c0c70f1a024405386e72c6e1afc10940a78cba029c2238043018e002c3c680210cbe19540559197023a16cc31285570e720d2439940ab8cba1e3421b869f014e010c23f850f0dc60df40b6853b09d6514c35180ab080e141a055c0210cbe3f9414e40a78086066c063800b0cba11fc3c680210cbe117410882cf232e02ac16080a6859f16cc287855717b9084606380210cbe1174167893f0122010c3c683508337031c3c680210cbe149422e819b00860244167893f04220d463b185ca8423066c06380210cbe010c005878d0cba195410891970b6618942ab84b106a20d266b5905f0be20f2a108c65d018e149423f8210859f59bc32e847f0f0a3ee4a2986930a1e4a8c4f1419b8cbe14943dd80c70cba11fc0cd869302ee084628781bf8042197c22e81bf0a2613020dfc0210cbe117410889e3053a00549e6419b818e24bc00b80210cbe149422e8491138e0b04241843d03361a9c1e58f0906e259248fa92ba83370b0424883a3002e031c005878d0cbe19545f385cb1b8e0a3476b8b93000e24a40d940ef86923c32063c01d018e0494068800a818f1974222800b0f1a1bb48cb84370b761894167828d003a066c780400b892203bc22284510232002c37691970976146c06389710136007433f40c7804206fa005c6e9018e03bc8c2800b0da6008432a801d0792001c20e86531ef103be374849113b60ef47b088d312e20e3c160847f01de4e6c1b88826877b03bc51f80c6871f0e3c0bb40ef88fe3f5cb3480ef28a61cfc1c7d561018d03be2489621071e070406389db01de0456021956081df58dc34f84cb2c42374c45d8e7c801711fc077807700860ef408a841100161a4a208c41101de02443c686e90cba0ef41be89e7022a031c021847f0922197c49f90010c0a105c5414411803a03ba1dec0ef0dd20ef4224801d0821112600b8c008823197c0778785215603bc32f878500423e0c0218ffd200253243f987a10da619542f543bd81de1e144ed84910cbe0464842842d082225c2077c1770dd2197c063811501de461434b411586b20464248865d20c61ba476480c708fe) (ReplayFast.packedGroup 6 0x539c6ab401984f2101c03b80230312243c62f83f1003106261048569025214940c48409138e10142078595232e3bfa202c40700ee0fc466a82790162042487988470822082c685840521b910462038189008a26740ba4409831214944ec4189880e01dc1f88cd50412008c3bf827906b20e141c184091a1632646b790dd2bfe062467c440787e23354203852502ee1db4204c2090706326429285691716271c49e84091a91103e201845c8813055c104827900460d641c28d0b21ba54f44228d411052494caa68cf8880f08240bb8359070a118a202c36118150fc6104837d07e205da201c43905710fc61049669227e15a4094820900864e3cb3483df8c460b02104cd5d0412008a13dc27b0559006600c8cd487af1dfcb4088a9119a43cc451883522c622bc0c2852903fa038c18282ad22f6136c48792a5273201542e385a30125006615e8c0b0032342a1dfc74b100e196a0d2c11902ce45c41df848b07ae1dfc0388bfd03d22d0c1d483df013624f4610923d10921f2443c847b182e0394a5781a524fd0f7e1df8bfd09164aa41ebc119185d0efe8b8848b02ce1dcc38d83df16660f5c22f8b33167a01c41df80f887bf45c4245807102ce1b4c1ef927d05ba0fa41f5c47b17e10fa699e88a9119a43cc29687730c6e03949a794bf22864d9c05a967487bf45c424580710e361b4c0b3823317ee492c1eb884908be4e444da88790ab203e21ebc3d708f62cda1ebd27d08f630421e8cbc324fa2cb2087c95d02cd002e005810e838b002c0e242eb80160baa07cc00b01f10efe0058464843f002c10f42ed80160bb20f7c00b03dd008e0058022809f002c0274049801601221dec00b12f50ece00586008763002c48f43a3801623e20b3c00b02cd0e860058664871f002c2e4438d80160f7a1c5c00b0ced0e26005872086e3002c2af4365801616721abc00b076503a600580e880b3002c02c4351801618ca1a7c00b07150d3600585748697002c2a64349801639a2060c00b01810c8e0058938860f002c24442fd80160c8a17cc00b089d0b7e00584e885af002c75b423f801608fa167c00b2ad50b1600589428583002c8c542b980161f8a152c00b0f310a8e0058b5a850f002c63b4285801631f2130c00b189d096e0058c3c84a7002c64e42378016344a109c00b18c90846005825a840f002c11b41db80162de20dfc00b194d06c60058cc6835b002c698419d801632d20cdc00b1a5506460058cea82f3002c6924171801631b20b5c00b0361051e0058c44823b002c65e41158016319a080c00b188103ce0058d7e81df002c6c240eb8016337a06cc00b148103460058a44815b002c4f240ab801627a2054c00b1a39029e0058ba48133002c699408f801631ba037c00b1b15018e0058cae80531aa4014403daa7a13543b54029ab0a1e2c33c8598804f50bc3c5837909b9008620e85c700ae2f142f7401780164502001c0d90a9e000a008c429233a180a001c00b0042152409487430d361aa458b8ddf002e0a3c08c8003070e009c17c844b0021009e00592790ae9000e010854902521d0c34d86a925b2377c00b82bd0f16594428c83c3229a276c2c689d10bae000c01283f88007276c0648003005900860bb8017851e15240948295002e295c2a783e725b2008408c808916364024abc928f0ede01aa010c00b0a9204a42a792d901961a6c354801707ce295c064828f023202241c4800902de40242609579027204d4010918b056a125a010d2d90f160cc426c858d07fa166200bc5490252449489f839500ca002c065854f0d521a6c6ef85990f1615d2008c38d0c160b1a005c48d007a0b142488011014e01c452b806308a211fc00b8027001601dc01082610c6a0f4401488210ae24dd471784f70b2a1ee45cf4063802e0044005849108fe0b1452b80a700e200f403b802104c218d441080290ae615c471784f70a4a13042558b9e80530f4445488af21e6212c8a183650d950086021802700c6009c223811c802f005c013801105ee023ca8e81770086024403180291f4610b429d8f050b4e47f425a8fe2802f02ac4ed82c500de057c013804300420044005826108fe114404c834f002e35ac20b95d6813301bc04c82c102e10266010806f0cc2004454682c100d214ec737406f80de002c01082c504c21144497408f82d61b3c27680270811008601e801d007a0b04008802708de0b7c02180210cbe1174430829c80df009c3b240178922002c01394ed28ae005c08b8655058a0b040389577178e01bcace81ad166626144c496be80df30445f48b3d176e0eac32082fc807b009c0bb4029804e11fc08e84470079009e0108011009a197c14e826f05820b144ed80270cc21144222865d01560fa41f5808f08e249441428099071200a4097839905ca14cc3214029804e0fa4005806f058a114423f849113b601c41ac80210d1212ec28b82a501a200a40568bc91061023e008804d004e0b04010865f053a114404784bb01d6276c70a80a9231e076c048819c81d7009c16084510156111423f800b058a276c248851d013203ac33f966f018d03ae04d80d18bce2e7a047c06f002204bc9e58642804f0b140108011009a023c013865f0cc2197480680d1053a04bc1438399093216e2068c65d0cc2002c0378011004e04bcacc87aa818f12b439540ab94ae))))) (q (q (q (ReplayFast.packedGroup 6 0x47458d8379050e018cb05825308f6008a031c169013e03b4103819315d60af40b380ab023a2c6c1bc83b1050e0d644ed82a30ef607f40948813102e20a445593730ae25a040df852502aa018a055c16903262bac0b38207013e03b415e825b01c6191401189db05461dec0fe80ad015614b499e96bf106e228c45488af050a02d40599163112243cc0868079033a513c031818524c6565c182812d0f4e11ec406890b04a5067612d826f259211ec1294193813e597c076409f82d2027c08e923d109222ac0c9409f833a2bac0b4809f115e212caf58166813f2bac3c1820703fa09cc2b8830709ee14940b08023238e068c04f82a283475a04031871307ce0dca0cec169247a21244558193023204720c9c20703fa4dec99e8063112e0a8a0c7c0e50efe108a0bfc219054648c45a9416986c6063c07681fb033a1e040bf8bcd078221243e4826b0bca450c0b48c92831f597c0ce89c91799043e37d81830756043c199832d03ae54b2087c6fb075610cc087883d06564dfa0bfcbcd031e064c0bf418f833a0d8c0d180ed1396212443c818f07da52bc0b4418f86c606740768781034607741b1819d179a03b44e58845105205fc0ce85e304ca2bac1be893f031e31d20eeca0102d1068e0ce8c930bca2f320c9c19d070a27220c7d373194905fe837817700d610b420b8c9282d311ec64d415380d605da09ec4ab05c6078c28e410f83ea0bba021c24700ae2a0201cc0390085042e239956e81eb179c08740d583d60d0a067c0cf1a6a058c0d680d51a5a225c5bd933d11522334451883522c614b43bf85ed149a29240858c510c72038c48794b1254a0ab41559399006202cc02b85f90c2214ec0bf80f519da063c297410b819e34d40d680d51a5a225c5bd933d114a236445188350a5a1dfc14f853b01ea33b43ee911924e61bec1c88393277a184418a872881eb033c69a80d51a5a225c5bd852d02c606b492992511a2a10ac49a40cf81aa34b42f68163035a15040678b7b255a151468a842b01ca48c443d87cb0216450c05880771cad033e52b80f50e16033c68f92a30e261d5491c8510819f03546968163035a1c6c62888c501c6150409480cf1a2a56fc917842b02a5033e0d6847b019d03d607a854101aa04a409e8d1f02ab4b64951413d83c6150406a8d2d0bda058c0d684cb027a50f4306849b02aa3e7c45388a9110a43cc26f8cc902d23424b428d150e8a1e2493291c9051a079408b41698a820354696812902c611ec5278a0b1a2905562a080d51a5a04a427881539a12000c527413d8a8203546968163035a10e428a8d152d0a3424082c3e7098103d638d81ad01aa34b43bf85ed02c6293452489450c2e49742158d1501ca18dc3f4923110f621c443b88c50f96232c6289247095633b468f83ab03065a1425f815502a6135c22d86ff0e06042c9b391430b4644d405a80b30bb61e7a06ac1ad0916033e4ab8d08815f18e407183af02d20cba035d04120e600e4216840d00da16d49b688510f4202bc0358853118221643fd8fa320de22b42bd86151ece15fc2f985f50bd21b5c36e8e67008e0fd40d5864c815f00e405785e3084a01ac036842d081a4db442a888f20de3d9c83491a120da01b4206842d1f464db442c87fb115a41d4036840d085a3c147d1803909720d4c02340af885a4664036c0391fb9011e020840d0b5a476201cc40d0072011c0368d95274a3e8c21682f71f164132023c413081a011c03680af05ee003c36f80ce815f4e9401c406d9b4600e2023c0391b4600e402393a30d3a00e46ca8595008e2ae414a806d051a082c23380af22ae0af421885bd01aa1f6c4d640d588820b1a036c039008e4e8c14a85bd1b2a104c820840d01aa1654036846f237e057c8ea951d03ba2bc494791c303461104004813d01ea111c96c40f582420bdc00784b30c7e2e7c102406d807236542ca8089008e4e8c14a85bd0826410403684d321d246d42c885cf11d203d4355848b054a0ed438c8a6d090600b207ac4950071033e82a8f8b213501b601c8d95008e2ae49d185bd05820d3c34e821c80730a3414a8413008e410403b840d0112062c065806d03260b841ac816d020a01340f3848b099213142c385890a4a14ec24d90ed01ea2e6c01c82c1019e53f423c834f0696240c02780dd077245a40908443146e0c2414b821f1b110a5e5ac88eb01d9087e0078e4f0082266c65883d911fe052447587dd05a5033e160800f009a0d641c48aeb070e393c6c480cf00824af41ec80dd043e23ac0a4816280731034820829508262e6c007804d0072597c5758e4f1b120c0c0208f63206e0f644928e370fba1e7207ac0cb020a104c264853b21da104c262849b099214ec29281050b1201dc0078b9b01ea00e436c909b07de415207ac00f01961b4c1c48aa9009a0d64160838700e2033c95e804f01ea110c184829701f2393c2f1834685c3011c209808900da064c1908ea9227508d61d08bd283270a54acc84c5037a29ccab890a32796238411a859515720b845df406d88260224023944f0b3e064c95f83a50eba1d4c3af871100da08d42dc91dd058d01b60238413011256642038009052a48ec4f3858724ee01b4ab984470991101e026910f0de20d2a202c28313ed0fc623e838e866f0cdc070420984120064b6a8d5684f30a7c16041898032) (ReplayFast.packedGroup 6 0x1ec0f6416188f628a2067c16105fa01ec09481b11a5a06fc69a80cf1a4e17b49bd88a921e6228c438852702c6070423d8d148383063ca57914307da01dc03f41bf8362033c0b0807b1a5a058c17e812925ba3c9c2a7847b031e34520d8c1610bc6002a0d6c47b16e1068e23d8d16833b1be4acb919509361a24556419388f6343a0b0c07b0016066c06c80d1035a058403b81b703b606c401e836b03260264b5f86e10d1a064427992b9033a02a20c9c16100ee05dc00181b105fa058403b81b703b601ec0d682cf0336084409483870a9e293c23d842b10d608dc1f6855309e602a40d181928363058403b81b703b606b40bb8375009a06c40df8a57013106fe03d82cf01a203640cd82110252002c29696bf267a06444538829037e02c414e827f058106fe35a8837039e1e520b0c2fd00f6066c10881ad02c202a42799505115243cc0df81db2266062a0dfc1ad00f6066c1088161015213cca8288a711c61acc17e81bf06b23b7c34481c1007a536c04c83e71485070610884f32a0a229c47183591dbe1a2444283750362137c24d8aac837f034406c807b0336002c0a982c506d600f40bb8039095206447e295dd0131058617e807b035a0b3c0cd800b02c206fc0a9912b058a0dac0ed86cf2b924c0401e8a8d046e10d40c941bf85fa01ec0d682cf033608440fe81bb03b611ec1f381a3046e450c0c990f3070e22a4aef933d0131068e0c18185032206764a881788327084407293010652445c0bc83ed09365a0429487bd1145061e58f814682ff00e489f83de82475a2c16040e7872a061a03dc48b2daa0bf2005c00b17ee122c073406381b605fa005c5690252059c16e81fd01ce103403d8779130a2624160829f00c62f8413f800b17ea064c90288a3114a457c4ed8b330e760614a5280b1016a02cc1db8039000e048c3a68e8f1d12390c3638451025639ca0c9c06317c2002c5fa82c10a52149c599934b17f9018e4ed8b33032614b40318bfc8327059c03d877905ba276c5998183075607f4073840d130a2624902820f246e228c45480b5016643cc091914307d5048e08184a502462582031c5690252039c03d86d305ba059c2948bf507ce000c23d8a7d17e210ac3f48063148d061e2a3933681cf01ec36982fc80ff1144214407b822e261416e8167030e2fcc0c9877f03fa06745f780e70232233cb42807700f601fc5fe88a3114a2fc4448915f13b62ccc296963f007a1f740668be1260e2fd493194a506224d6a0cec19d03762cca0cec3eb022e064c0b382dd03fa0fa41ad8bfc83272fdc245811717ee08341f84187822e58840c38bf7041a581cb0e80492bf20e0c01e81c109162fbc41780390972260a0c3c117127e0fb4b10816109960b740b385690efe07f40c383fb17e2039431b9309297e01dc8a281191ba5061e0b381172c42126c0b086c301ce046403b8bfd228a4d14599968917e9039e16e811702322ff40b380e72c42126c27384ab17e9039e5f782dd022e04645fe81670efe15a45f984f1119e5a142aa88a711462fc40e580e3110a22445d780e707da4994b348d4e81cf1d141ab842b01ce2fd20bfc551149d03d636980f482d3219ca0841558d4e00f20a3c31d05f600f2080d1e30795023e0b8808f028e061c08040fd8ca203f41af40ed8e1a4b9a055d33d114a236445188350a5a1bec3ee937f232a0c7c01e40958b3e463a01ec095091600f204ac03d2daa0b5a031c53d02a900f60558aeb007a025403140ab807a276c10c811906de05a4b2f927d01d902562f18312807b00f416080632cbe2bac2f090e713b605fc04a80aa82ff178c59640958a9e0252055c095136e082c3c5803d13b62c6c1bc89d106b2018c0b481fd2cbe2bac2f081292b0a1d0c6ef87090d121aa48e9850d01550256b2f8aeb012a08d2065c54f01964b64354858c812b00f403180951756597c4e4409593b605fc07180630c722cb42f2809516a2205c3d691550bc6098c5a68aeb06f6054a0bfc16903fa018c31c852d267a52c4487922911464a942d19163106a25f44bc917b0f5a171c02b8093041610344ae841d082a106c3c88385009227d416c90c8812b018c0b488ab0f9221e4902933d09b6149412480b1012900f615e803c812b04a404a8a4f16a10256215843902fd00f603180ed02d2068c04a819f24fa04640ce803d0bca006201ec19302d214a4031927d1966149423d8ca1127a32ac0df803d29a906fe23d835906c247c463c815f237e59a4306824d087a10fc0ba81d9094d02560d18119032602544ed9564812b03b40d181930a4a225c0ce8b5f127a2d5404a835906c22d348df96690c1a093421e83cb0dd90256031819302d207f44e588c91092211c5a887c910f2233423d8b5302fe450c93f897500fa02520d1c169032603b40318aeb03464b74292812925b2178c596852917964a8c7e5959c8347276c57580630bc606760b483d117a5064e0b482bd241a03b20b2c4ef01a61d62096d205114a23648af88a3106a07f43bf96612716476c88c937f016a049c0b2411d8c1e17643bf87ed0fd61ed43d4811d269e20dc06f9432823b481445490f3114621c40fe80b5282252bc2f193fd228502b603c80e08157018c0b4836913be277461d83d71945027e1fd898a80c705a40c98aeb013e03b41038167057a096c07186450156)) (q (ReplayFast.packedGroup 6 0x11ec29d83e7036a3b9401e87dd05a60b04061c71712564e149898f09027600247c39668817b033c03f893d01ed02b627880ad095606a203fc07f13b606d203fc07d02861be41088031000a033cb43849b015a01fc13e40ad89e202b203fc00500fa050c03d83f726f6228c43886f9047e0844b43849b115600c4067847b054218dc03f80adac4206a203fc4cd099e11ac0e9841880fb0464067403180f600c40678129018500c603e800b00f6033c002803113b601c403f80bd1a1e03a406f823f154215bc0bc92a5189622a469485df146a28c45ba90f3015a22948af88a3106a040c87b80b50dd2058401e8ce704fe03343cd87a7109e203489782752092114482541038396040c19a40e982f21554040847b1a0502f6018807f1a52117c074407f800a08fc03d89db00e200c4550856f115243cc00580cf00fa02b445288d91146224403f80d901a202640ed86f924c6565c24d8133046e49fc21780b52c4202a424f879b017a241445f9130826701fc04c8005047e01ec4ed807100622a842b788a31122076cacb849b24c610ac06c80d100fa5afc0c888a921e611ec00580230102043407182610e8a3da4368407f80fa001411f807b13b601c40188aa10ade22a487988a310e204a403f845f0237070415c407f80fe002c2f283ed000a08fc03d89db00e200c4550856f115243cc005807d015a22e442e885b10d2213c005800500f6276c0188aa10bbe046c16083dd219a0f9c176411b8252114422c844707ba432c867943729963e0203fc07f00f6276c0388005047e002c0188aa10ade01f44518871025252bc2f2811b21ae436422884590c1e111c8648f8521aa05a4a65411b8016001403d89db00e201f42f2823f00622a842b788a310e252bc03f92a51122046c67f8b6f188e565c24d8f691f7a1b4413796aa8237001403d89db00e201f411f8031154215bc4518871295e01fc448847b16e2565c24d8e6b0016109428f407f80fa001411f807b13b601c40188aa10ade228c438800b00fe52bc2f28d1708f6006203fc00b000a046c4ed8b7d047e01ec0388031154215bc45490f300fa02b41f681330bca51fc92f801900ee001401889db1542033c374807e82670fb4528823f1a2e1d1421586c70dfa1c042ef85db0bca20e2074c03113b62dd40bc807d000a08fc0058d0f0bca51fc0cd8d0280fb0844005807d08f6058a03ec9db036a001411f807b00e200c4550856f1146224407b81432b2e498c00582110bbe22948af82a101d218dc21788d10bb60b0414f94a525fa3aac25b8e592232412413f82d280f302040844031800a002c09e80310266225c04081fd047e008c2b992a5188e22948af88a3106a00645108a1f00f201f45b78161298233820b0c52d038e476c88c937f12760e42099c0310016058c1084031827a01dc0b08031036e06d2018c13d000a05840188077036e076c09980e5035905860188005033e02640a1813301ca068a018c0310581046e04c814318a6046cafe4031800a08fc0bd813d030200c4280847b0362076c0b08b70836300140d880d901a20264b5f94c1032106c60bd818108f601ec0388501000a08fc005819f1a2e18dc44388d10bee25342ef90fc833f04f40cdc0050a5a033c03b800b04d609a4837838306fa01fc408851e80ff10a403f918520090606067813d000a002c0a181b512a6229c414826b04ca41bc1be893d03864dcc0d4417b827a01dc0db416183fa18dc44388d110da253209ec005047e0584a3f817b027a11ec11b413d800a0584afe88a921e60424058813d02f6121c11f947f035905ee09e800b02f62dbc2f281da82f70584002823f03fa15cc45490f3021202c42434161827a225c0da413d801604f4108816102c7179413e4161881a001409e8143033e13d41088377070201ec1fb800b08f60a8446886110c1e176c1f3853b02c63d141ee8039109e3a043f786f50d164ca209ec005047e51fc005813d0132345c23d85e5041104f603d83f7019e0014005813d047e14b42b988a921e60434a3f847b144a08dc0b0840d021202d406f80ad114a457c2ef817b07c6213c3cd80cd020105ee296816387ce14ec866413d80f60fdc0678005047e15cc45490f3021a038c084800b114e21940b1813d0bca107c13083ed06ad04f620182b9047e0fdc2b988a3106a311c32883570a764c1c09e8ce124ca1bec15d4163816201ec1ed8157825214ec207400580f60014682800b0bca066a002c07b019e06c4067800502031ba401e400588f6058c03d800b03020404662835d000904060ab816300f611ec68883f7033605ec067812900161b140a9928f24ee0b3411c826b0dda450c3e09163106a21c4912937f24623134674842b049a09fc080418182ae058c03d847b1a220fdc0cd817b019e002c0c08329224e0fb416694af261209ac13488750dda208c344830e8303055c03d800b198a0d740a9415780f6066c23d8d1102c605ec067800b06b20df400286c32c4224fc24d83ed295e21cc44995972546348a002ccc5075a05ec0cd87731a22039431b83f7147a28e468d861f02ae0bbc0028ce9037e0764416882b105221e40eb88cd09f206140c093670dee184498141d982ae1e520dfc157075a05ec68880e5033618dc8a195910f8a1f046268829094a0fd413f83a7262d06c61ad8d2e82c7) (q (ReplayFast.packedGroup 6 0x30bc3b9823303ea2fa45558e23021e4c944fa8c1a8033122c0088b1b240e0de400c8025136e308a012d65f022e2f6435a803d0692059c31c933101da2fa200cd20716360de41ac848b2cbe0d2408b801102ce18e44ed83af004a0bd418081f9003200a40e789b702621ad40b39177114e228c41483f5067a1c1416682cb012a46ba00cc5250a520062014d65f022e0c0435a83490f16059c0948203114600a44db813080df45dc0b3402982ce18e41d7916307ea0aac379870504de1cf409b82ca804b2c6c1bc83592cbe045c38d81670022038c4628029004a0f3494c847b132900a60b38217043625fc15693592b41009610589db0f162c6c1bc89d106b2597c08b801102ce18e42458129081a00a429294b1004a48a2014c1670e3623140fe965f022e1e2cac287430e121c1c34486a909de16648e983ff07da0ff494c8c0c804b038c902890f1146168c2ec9163106a007e13d917a802b2e4c01c95cc80230b0403e837f007a005c02483c506f2082c037801101020f9c2648aad0d2a39b429d8039264e49e48ce80b880230b0403e837f06f2082c00a80112ada3aec012801f01fe11ec160837f0416035a00ac099058201f400b8049078a0de41bf820b00de00e414a93cd264e004c00a808100724674214847b0a8610dc29f86028023026416094e700fa0dfc01e801700920f141bc820b13b61f34037808106622d2434a847b0442004403b84250052023c04e84ff053900a63e685e304462d2c634931f02921494296802918e1004610586950f9a06e40b980bb07f236f4008815b0192120c76d87312939023e08a817109e6084c8ee932707a6032c2cf808e813301f400b804900de0f9c040cc5d0bc6008a03ec07d058205dc03fc0390416455c53d81f300124384018407d858201e60af820b02e901be160806f29ce2eda037c2c1063207f40b3897312ee276c5958079022e01f401e806f177a1a3429680ab1f224ae45d68611027e2ed437a9307023a24d45d9406f80f2276c59581670efe26dc5da85292d02228c454887121e601245d8856902520c640fe806f02cd01f603e9207177901f603c89db1656059c0558bad029e082c1bf82e522ae01248708bb100f700240bb4079acbe0b02037c1c108f62eca033c2bd0a09018e20e80068093002c024882f0016103402480e72cde00e400e8067128235b414e85470c1101260318d6d009203d408b840d12ba05ac0408007007200740bf95c7082e5702031c0f5022e002c106840d02ee11b42068dab24ca019a024d4e7001703d40054031830e0532005c9db006200140058117081a105c4ae832301de0be493e806f14ae02fc21688eb11e614a425580f280630af416089db022e00c44ae80ef02e205ac053808103ea038c08687c121e6458c454857106a21d1c58d87ad06f208ec075403192ba03bc05385290a5a03cc4db806e80330754ac2400b822e002c160895d025203bc0b8816b01c602040fe810d21e622a41c5856d0f1614943a0870b01e614a496e80a68017257407782bd2b3a0016054807d00620014067807b0252018c05680490d461a9c34c839d007a002c694809913b624fc2008b75087611c43ee8ce68017033c05680490d12002c002803100fa01fc054806308be006427889db154201e424d9621017a4ae45b94019815a01243448063000a01f400c92b913b62dba056c07b00c60ae2024c063015201fc03e8005019e002c22f80c308a20124261820109362a8405640c388be018c054800500fe01f400584c9098a14942a8849b015b01e468185e502f101e60fe823f0ae222a446690f31146224403c80192b2e2dba03cc08100f204340e580ac8133340c2788d1880c702a4002807f03fa01f403d81290132018c0bc9205114622a443890f30382064a031c07b00fa02a403180998376456a031c00500fe07f403e823f00f604a42b888a3115221c48798063013207040d14063800a01fc0fe807d047e15c445490f31146224403d812908f6018c11b914300ee06dc0ed95972572126c344864280c707f42b888a921e6229446c88a3112221c40e080c30856018c0ce8b708187498c9a88b711ade338a056d2210a1614241df80988153225c29d80cf127a001403f81fd00fa08fc018807b0252002c05481db16fa2dcc2788b6f08f60f9c5b88ee50c6e063c01e80ad085648c443a887b10e2208c3e588cb22864d9c92f826504d61c7c391830f02820b348df8b60815b00f40ed847b16e218dc49e8b7316fa14ec11f8a4f24a20654306829501922d9c00491bf1bc21bec9928b608153033c49e807f00fa00c4002807b001602b423d9307017a14b406684f1010202a4672890f0185033699e852d03fa008c67092a501871f7409640bd9a4213c410440ad8a7624f40fe8129015a02646908d1709e2039400c83e7031e3b9401e80bd0856293c92880b119de0d541d5818309aa13ea05ec09903fa48c443a887b104620a43e5927f2286497c0d5826504d60c349b982cd237e332a056c53b127a07f499e88a3115221c487980ad01b20344b5f80a9046e0644278914324a2008c03b842b07ce59e483040ada67a22a487988a310e214b429d893d03fa4a940568d0d189213c467f83e71dca00f43ee80c319c502b60fe8129023501fe03e8031000a033c0a1807f01ee02b413e80bd112e) (ReplayFast.packedGroup 6 0x8947fe806500bb00c411280072b62568c02e406580ca00f401d82c1022201e41e18031081a0124497938f071e11d475d40798062089403c90ff2b62568a03ec0310d7501e60188225172a106c0034065807601861bf82c080bb0974810403b82ee00c60308427006200f401d805d044a018403280792332438a03cc6890cfa01e400f82bd02ce045c3bc801f011202340b6816f06b200f403b8005070e38c424783e5068a3ef40048469076e0ba4b4e80dd0162041c165833905861acc392863728b608cc42085490a5e07a203cc67d02da05bc03b8017070a1a7c0dd86e50dc60e6c245805680cb0174030840d006200f4ad190fe803300640d24061803a018202fc8b100bd0186018803d00ba01dc03080b1116200ec032804904e201e4014c0db2b1a000c014407982ce41ec0024065a27e0a3c00b8fbd0745018601d809102de0894018801b007a017403080492b46019414e807901ae439203cc03d058209fc23090e480cb00c487f803c80c300ec0488225051600c400d803d00ba0df403089691ffa08bc3fc88571176003c426849280c300ec018803d044a017403e89832b463e7201dc031007a22c402e8064806300ec018816d00ba01dc1bf847b09160234044889f00c100ee018837f07060dd44ed800500ba045c3be816706b201dc1608049053e2f5c59a827104561ad40f08845109220a43e495ff20f603840e7803b039a0cfa018c079091600c203cc05d0062009403b81530e9211ec030ca5700af01c407c4031844a0184018880900ba28bc02b4031841a0c943c796070d4a165453d9699006218942b2405780ae10b2032ca2f0859018602e82b900c20194903965f00160162032c09100ba0bdc11282c10da201fc024805717a210b2030c095025205fa02ec05d058201e4032822500c2006c043406185ee01e403093db0859021e3118daa80c30174030800506ce00f4374805680ff59a4018406180c201e66b68065044a0a7403c838300920bdc02e82c1044a0abc782807e80f30174160816f00ca089403c8087011a022404783871c620d1404c82b1014a11a204cc22500ca0edc043408f85820df41db82b1072e1caa043c03d00ba0894006805d00f202441608065044a35b41e7846080fb02441be956d010d01e601e805d058235b403282250c46023a02ec07700ba01e41bc8385009201f4011407980ba024404c82f704be099c7d1830b05fe01e404d87d1203d026e04c82f700f20174048809b28da46ca04dc2bd0861017602e806184ce054a02ec099044e103400e822504160de41c283c500ba020411483e310b201943e682bd053a02940048121013609bc00883af04be05b41ac8089011a0bdc00a823d2b8e003c02382ff034e068480880f11d064f1406e85b108ee0e64153809f03e2204c40b86810d6220a40eb90df1d1a0cec030815881370894ae18015047a4604007405d8112023417b828914b64e6c8d988fd056a161c2c9872b00ba1abc1e387350b09026601e809586fe009203fc01d2b810196032826702a6103403f803d1e0a0dfc04a84550101025616081530db600240b782b5026a1164082407f80ca099c0a986db001205bc03f82c1012a0ad409a8459003a130204ac07f05ee036c032826700ee054c36d800902de08941f3800314da122c04991ad011e116487c409380e2001405882df10921f2422c81090a6a1a3a047c25f0107003c17f901080ff099c0328153057a0de49cd807f07ce020611295c080ff0af4133806502a61b6c004816f00fe04d423d85b080ff0f6c4c8407b8776516c1d9406580ee0194b2f8049004601ec1bc807d8bc608c466989db057a0c8c00881f52b2101ee0f980658b02019489f82c1069a1d5c32882b908b246f2037c2c1227e1604032834d0ca20e8a02bc04901f500a60b38c0504e2082459a898d131e4cf4055802917c5006615e801880530af44f98010804b200403f401f858200664ed848b081a00440b38019004a1dfc400802905ea2d0c4a58947165e07f4b2f8117003e2cc416d888101362544811401f8d6a07f431c80e30efe0ebc37d852f0aba14dc21987c1102a17742ec883d09b6007c08640298916006440080250022597c0fc81670efe18e44ed83af022e00a40f485fd06021ad403788a322c614bc1fa82cb0df204c4a27826f259211ec161402993b600a40b38639081a038c03d852d267a02ac91494b1121e228c30780b500ae020c8b187af233e0aaa03dc16701c6085c0fc877f0c7210344d78bdf0486090403d88a31152458c41a90f3119a0aac26d810d27321774049407b82ce481440f8dd3184211ec4c58c1707da07fa014c1f902ce18e4206802901c61eb44098817105222ac3e495fd267a136c08686df0dae26bc4d58bdf016602d419f833702a100a60b3877f0c720ebc0f485fd06021ad403788a322c614bc1fa82a905961be4137944f0261009600888010466059c61789db167a1dcc0fa80e30c72082c5ec802506fe455c03e8c2300f62fa45558183021e00a203dd0e12c920b9403d407d82ce1dcc11981f501c618e437c8185015e00a672f806b22ba306a012cbd90466059c61789db167a038c31c803d004a597c08b80290df2308c29d8f5080531ad40b38c2f0ee608cc31c83af0aba0fd440a88ed22f6469c137944f0135009601e8bd902ce)))) (q (q (ReplayFast.packedGroup 6 0xf141e1812524f20e140dc8695233a00dc96c88dc806f0bdc2a184c8805f0084016c029057a56c400f401b800256c43098007006e006a010c2c10052103400b82f724f2463c202802d005e1b4c1be86e500664f140108125069e4e8c2de84290ebe004c257810a80670b0413f83a50ebe048a010c0011692003cad88197000e00847e3402f8d1249e400b82f706b20e1c045815f006600bc0929188806700041ac800500e20b7c422882305ee4b640198496805f0004002807105be211441182c1005e00ce166830e805f0a7c95e800f2b620a3c776801a805b49e4160829f0052103401694fd069e0d3414995b1003500b60168125099100b600095b1023e045a014c029024a10a4a6f82bd0052049421494df053e47a452d82550baa052c1468017052a00b4292840d06b200144758033005e12e4b1090ea805f00bc0034033824a005c17b82950116001c01787350712150a017c00f00662e6c7278d890b5607244278f7f29d6411a016c029024a10a4a6f82bd00520494214881106fa00a4092842929be0a7c2ea828d002e0a540028125081a0bdc1ac808b00e20b7c42288230992000417b81250b7a461c38d93a3005e1a241ac800f061e049c34d800f0b7a0b1c2f8802d0b4e23fc05b899a805b45d484e903f0356360a014c029005900d60008ff71fa204ac7f7403180020f22016c2c1053e00b41478001081a11542be8feb00023fdc7e8812b08963fba016c3df00530f0c8c7837900cd005e01e801706fe00a41c1811700920b04002816706ea01dc0268359005a05fc5eb827103f6272c422884910521f248a18bff0da22f8c16a8030805b00f41bf802902da05bc1c18049058201340468089091e00b409080318002065c30991cd001d00ae000819707a900a600b803d06ea0e0c0b380050582012401580b1051e00c4138939100522ffa018c017007a0e0c0248375009a0b0414f83e70afa10a4408801a805700f41608017070601240268eeb053e188c00dc001000e010c7e34017807a0dfc01e804d002e0e0c02480311ffa006c160803504fe0dd401587d3025d00d601e804d06ea0a74022803d009a3ff401a802b862e00aa01ac0011ffa00f409785c105ce4f2c1ea4031800201341e4401b80020e0c1ba8077009a0d6411c806927360ad413682510c4620140bf8005008a211c0b6831b091601c416f4017802e00f402681ef2b61005e000803d009a006c18b80171ffa0574015c0010c26003c8f68fd48037006c1bf803c803700f400b82c1009a170403c812e802f00f402684550539000600082b7002d0006000803c802f00ec00b840d006a0bdc782801b0056020401883752405006e00b802b081a568c00d83750062480c1128ffd00b9006e00d90e3007900d60328017081a568c01e801b21c600ae1f380178036089400b81468053422c07e4017802e01941ac80db02ce00a408c965f000a516c42487c900562cd4104805124fa11f4602402b806209da014c359009200a4024827101b62cd40fa8167051e02c400d8031000a0b0403d9391000e21245ff85a901fa3ef49fb807500a60154015809717c5005e01d80170706089414e801703de0bdc031826f00c20af413f8065000a008c0188215131e045c4ed8be3166a001c9aa87030dfe23c42d485d90df644d48164017807e00d411280310096005a01fc03500c6089414e80311ffa00fc025c62300ca012c003403f8062507c16083c504de0de40328023002218e41d7803104e2568c08b822f17ae45ec3bc87f90d6a20643d984330de6371c810829b000d00d6112803f007a00d40318225053a006c03e82bd0c460a0c29585a10b76097479f407d806a018c01183590062004416086390b5209a47198271022e1fe48a687b305364fdc5eb80550d6a0b42031c04907060124112803f802e188c01f405f8412271c1b292a908ba2e148fc8d4a80a3008c002827117fe044c1b6404b80a2012c0e8807c80a300c4ab0404b911240a201fc03d003608945a48035083a222400d8082806b00c4003401b806a000401e805f007e0f0c018801b006a012c0008379231e49e41fc85a501420b2201fc035000200f402f80350002006c01f82c10cfa16ec10e828f00a200c48b3834129a62424226838c80a300c44e2403f80360a640588001007a00142d48031044a27ac00380652d52018c9fb808503be059a00dc001003600fc45080310002006c01f83c301aa05ca01fc225029a16a400d8001007a00c4003800f0616597c024825d221240bc8b390ac8037000401a8031044a01fc00d82c1053a188c13f8461278a048419384bd00a2001c047801b006208944e68bc9088a00fa047c031044a3baca4287f90faa25240078145205606ac7ae407f8002089401d8d6d0582188c01e8031044a003c4f580070616018c444902e807f00c411282f31c661fc43fe9341206a40cc4018f5e8003019417b803b0b5208b43fc87b30faa0e0c0248031001e00fc0008006806b00d4032c03105e1014601882252b6100d603282bd00fe089401d8d6d1ffa00c404783870da6001cab0803527ee140c02885c304ae0172047c225007635b47fe834106fa012402e407f80ca00ec6b68225062e1704018807986ea49e48c782bd2b3213140de93cb043a53042518123096a17541278fda80cb00ec16081111ada) (ReplayFast.packedGroup 5 0xbdc006817f002a007c230401585ee163c24b400b8002001c002801300720d6400586d305d63ff40bf86131fe63f1c007804103320f64037823d035e23aa005c0010026005c17b800705820a7c0118039070e0c9c0bf86131fe63f1c0078029008221342e3856907b2213c2f18244800f002c00383850091002e4ed8007003a002c09283c3037205cc0ad89b70a9e5272005c007070a00741468007002e004c1e18295024a0bdc1bc87c300160de40c482f7231e49e400d839f19e629fc6ce87dd002900764ed801c80430bdc544802711e9007600383850016004c1e181b902e6056c00e854f002e004c1c2801d06f2008c3ff870b23ca2d241de832328ae15ac0fc855b00410076000802303123fcc00e83bd064601642b5852503f2008615e92d5002100760008ff5077a14b4191400ba9ce001e0db80070582007400b82f7231e49e4010802d001624bc0e2837d10220d3a016c0710582001414682950026005c1ac80232b4a212441f802d06fa0464325834f1022055c02f402d85ee0e1c0af80292352290c53e816508760ae2014c0050412030493e8322804308349bc808a803f0b0400183ce800f000400e8ffd0afa057400f80010026184c00383e307be0a3c42782b90896441c22f8f16803f000400b82f70ad23fcc30983d90da6022a00ec001024a0f22009c01d0026007c36d8009057a0f9c23d80c70272264200fc0130072008414e80a5003a005c1bc801f1cda0e1417b80290b7e4fd453e94048053167c23d80c680430af400e401f884e004a00ec1bb003e004c0b6816f058200e42478009002e003414f8077081a0d6400e828f00063ef41f3848b14da0084325850f13c600047f5800f008200d2010c09300ad0076000801302da05bc1608039091e002400b800d053e0a741b882b1056609fc39585a5026a0f840be8b49003a0a2c7f585ab109e1ff443e8021023217ea010c00100722d2400283a905ee0d641c383271faa3d5c0078fc71fee3fc403d804704964ed4268884903ee016c0eb401f802605b40b782c10072123c00483df056a04d401889908027004c062818b0025001e00080070c25006e2d282c8800f001c7e3829107c5004e00983850036004c0108029003e005a00ac9c3002a06cc3ce8d50803f049421483c507860bdc93c8379037205cc34a919d0ace0af400f802d0a8610dc2728734805b001c1328bc1205d006e0168013803604942148029002e0bdc017804f058249e41a784050c9e53f403993a30b7a004c1f9840a805f0a3409282c1002e0bdc1c39279231e057c95e80332272034c539401b85820a7c014840d0035008601780170042)) (q (ReplayFast.packedGroup 3 0x14003802502ed001e8208012800b001c820800302ee01ac0028100800f4104003400f85ee2402006c0fb0079002e17b8fc880134d24008400180023f72003c0090072001a004c007001a002c00182c10002051c14f840d0c26003c7f9802b00821b7c09d81170012021c14080a300690036000800300da05da002c00506ce0062005c18d0009001e0bb8003802e0bdc009800700720244001804905d60df41c2800d2ada22ea001c9db000e004cb378039002e002c00a8021057a000c97380ed04b100560008013000e002c1bc8385004600e415e939b1f8e539c15f80588017002c08c800b000e004c0488039002e) (q (ReplayFast.packedGroup 1 0xc8cb85950012003a000c049000a001c00181f300160002006c00302ed001e001814d02aa000c00281f3000a000c024800d0001000e6b68002800b) (ReplayFast.packedGroup 0 0x8039001900060068005000e0004b2f82790122)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33336 : (runProg 6 (evenMask 217) (s33336,get4 s33336 0) p33336).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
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
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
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
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 43] [30] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6305 := (m.poolC false [20, 29] [30] 0 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6449 := (m.poolC false [27, 29] [30] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [30] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 45] [30] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 57] [30] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  intro h30 h52 h74 h76 h84 h86 h88 h94 h102 h104 h106 h108
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u116 := (R u52 Z2647 52)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33336 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3506,Z7263,(R u1 Z3 1)⟩,⟨(R u79 (R u76 Z785 76) 79),Z4460,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1808,(R Z5271 u84 84),Z1808,Z1808⟩,⟨(R u113 Z2732 113),(R (R Z6152 u74 74) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z160,Z3703,(R Z7655 u108 108),Z160⟩,⟨(R u86 Z1052 86),Z4676,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5534,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u113 Z2953 113),(R (R Z6504 u30 30) u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z353,Z3884,Z353,Z353⟩,⟨Z1297,Z4854,Z1297,Z1297⟩,⟨Z2295,Z5711,Z2295,Z2295⟩,⟨(R u63 Z3138 63),Z6748,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4202 u84 84),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1433,Z5151,Z1433,Z1433⟩,⟨(R u49 Z2515 49),Z5867,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3273 63),(R Z6996 u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3563,(R (R Z7343 u30 30) u94 94),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4515,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z1845 104),(R Z5302 u84 84),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u102 (R u86 Z2789 86) 102),(R Z6215 u108 108),(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩⟩,⟨⟨(R u65 Z226 65),Z3756,(R (R Z7696 u30 30) u94 94),(R u65 Z226 65)⟩,⟨Z1141,Z4718,Z1141,Z1141⟩,⟨Z2099,Z5565,Z2099,Z2099⟩,⟨Z3004,Z6539,Z3004,Z3004⟩⟩,⟨⟨Z406,Z4002,Z406,Z406⟩,⟨(R (R Z1337 u74 74) u94 94),Z4896,(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2345,Z5742,Z2345,Z2345⟩,⟨Z3188,(R Z6813 u108 108),Z3188,Z3188⟩⟩,⟨⟨Z676,(R Z4243 u84 84),Z676,Z676⟩,⟨(R Z1495 u94 94),Z5188,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2541,Z5992,Z2541,Z2541⟩,⟨Z3320,(R (R Z7102 u74 74) u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3614,(R (R Z7436 u30 30) u94 94),(R u1 Z44 1)⟩,⟨Z934,Z4541,Z934,Z934⟩,⟨(R u102 Z1907 102),Z5440,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u63 Z2826 63),Z6292,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u86 Z276 86),Z3813,(R (R (R Z7726 u30 30) u94 94) u108 108),(R u86 Z276 86)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z4767,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u108 108),Z5598,(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R u106 (R Z2184 u74 74) 106) u108 108)⟩,⟨(R u127 Z3049 127),Z6596,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z476,Z4044,Z476,Z476⟩,⟨Z1369,(R Z5071 u84 84),Z1369,Z1369⟩,⟨(R u102 Z2382 102),Z5767,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R Z3227 u94 94),(R Z6858 u108 108),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R (R Z723 u74 74) u94 94),Z4346,(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5223 u84 84),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R Z2593 u116 116),(R (R Z6059 u30 30) u94 94),(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3392,Z7173,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3649,Z7604,(R u1 Z103 1)⟩,⟨Z978,Z4576,Z978,Z978⟩,⟨Z1989,Z5484,Z1989,Z1989⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6436,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u15 Z305 15),Z3858,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1264,Z4815,Z1264,Z1264⟩,⟨Z2214,Z5653,Z2214,Z2214⟩,⟨Z3094,(R Z6681 u108 108),Z3094,Z3094⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4168,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1399,Z5116,Z1399,Z1399⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5827,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3255 127),(R (R Z6935 u30 30) u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4400,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1735 u38 38),(R Z5247 u84 84),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u52 Z2664 52),(R Z6120 u74 74),(R u52 Z2664 52),(R u52 Z2664 52)⟩,⟨Z3455,Z7230,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3521,Z7294,(R u1 Z7 1)⟩,⟨(R u79 (R u76 Z789 76) 79),Z4470,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1815,(R Z5275 u84 84),Z1815,Z1815⟩,⟨(R u113 Z2745 113),Z6182,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3724,Z7665,(R u76 Z176 76)⟩,⟨Z1069,Z4688,Z1069,Z1069⟩,⟨(R u104 Z2065 104),Z5539,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2965,(R (R Z6517 u30 30) u94 94),Z2965,Z2965⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3903,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1304,Z4858,Z1304,Z1304⟩,⟨Z2317,Z5715,Z2317,Z2317⟩,⟨(R u127 Z3152 127),Z6754,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4211 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1447,Z5155,Z1447,Z1447⟩,⟨(R u113 Z2526 113),Z5871,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3293 127),(R Z7022 u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3575,(R (R (R Z7348 u30 30) u94 94) u108 108),(R u65 Z31 65)⟩,⟨Z879,Z4523,Z879,Z879⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5306 u84 84),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u102 Z2796 102),Z6226,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u65 Z237 65),Z3761,(R (R Z7701 u30 30) u94 94),(R u65 Z237 65)⟩,⟨(R Z1151 u24 24),Z4726,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2108 u42 42),Z5575,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u106 Z3008 106),Z6548,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u1 Z415 1),Z4008,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1343,Z4901,Z1343,Z1343⟩,⟨Z2352,Z5746,Z2352,Z2352⟩,⟨(R Z3200 u30 30),(R (R Z6829 u30 30) u94 94),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z684,(R Z4248 u84 84),Z684,Z684⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5192,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u52 (R u49 Z2545 49) 52),Z6006,(R u52 (R u49 Z2545 49) 52),(R u52 (R u49 Z2545 49) 52)⟩,⟨Z3326,(R (R (R Z7120 u30 30) u74 74) u94 94),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3618,(R Z7448 u108 108),(R u65 Z65 65)⟩,⟨Z941,Z4545,Z941,Z941⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5456,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u127 Z2846 127),Z6311,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3823,(R Z7736 u108 108),(R u102 (R u86 Z283 86) 102)⟩,⟨(R u88 Z1228 88),(R Z4772 u84 84),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u108 108),Z5606,(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R u106 (R Z2188 u74 74) 106) u108 108)⟩,⟨(R u127 Z3057 127),Z6608,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),(R Z4122 u84 84),(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨Z1376,Z5098,Z1376,Z1376⟩,⟨(R u106 Z2386 106),Z5778,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u63 Z3237 63),Z6879,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4358,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1659,(R Z5229 u84 84),Z1659,Z1659⟩,⟨(R u49 Z2609 49),Z6068,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3397,Z7178,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3665,(R (R Z7634 u30 30) u94 94),(R u65 Z117 65)⟩,⟨(R u52 Z986 52),Z4580,(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R Z2001 u40 40),Z5504,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2920 49),(R (R Z6452 u30 30) u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3866,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1273,Z4823,Z1273,Z1273⟩,⟨(R Z2237 u108 108),Z5659,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3119 u116 116),Z6695,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u79 Z556 79),Z4178,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1407,Z5128,Z1407,Z1407⟩,⟨Z2454,Z5853,Z2454,Z2454⟩,⟨(R u127 Z3259 127),Z6973,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4411,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5254 u84 84),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u52 Z2668 52),(R (R (R Z6127 u30 30) u74 74) u94 94),(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3462,Z7236,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3536,(R (R Z7321 u30 30) u94 94),(R u1 Z18 1)⟩,⟨(R u79 Z794 79),Z4482,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u52 Z1821 52),(R Z5288 u84 84),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2764,(R (R Z6192 u30 30) u94 94),Z2764,Z2764⟩⟩,⟨⟨(R Z190 u84 84),Z3733,(R Z7680 u108 108),(R Z190 u84 84)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z4696,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5546,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R Z2988 u42 42),(R (R Z6526 u30 30) u94 94),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u88 Z385 88),Z3934,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R Z1311 u30 30),Z4865,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2328,Z5728,Z2328,Z2328⟩,⟨(R u127 Z3163 127),Z6767,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4216 u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1469 u30 30),Z5168,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2530 113),(R Z5959 u74 74),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3297 127),(R Z7044 u74 74),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3582,(R Z7357 u108 108),(R u1 Z36 1)⟩,⟨Z888,Z4533,Z888,Z888⟩,⟨(R Z1892 u38 38),(R Z5310 u84 84),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2806,Z6244,Z2806,Z2806⟩⟩,⟨⟨Z247,Z3765,(R (R (R Z7707 u30 30) u94 94) u108 108),Z247⟩,⟨(R u88 Z1158 88),(R Z4751 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u106 Z2115 106),Z5579,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3018,Z6555,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z426 1),Z4028,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1350,(R Z5061 u84 84),Z1350,Z1350⟩,⟨(R (R Z2370 u38 38) u42 42),Z5750,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3209,(R (R (R Z6834 u30 30) u94 94) u108 108),Z3209,Z3209⟩⟩,⟨⟨(R Z695 u30 30),Z4314,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5212 u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2549 49),Z6026,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3352,(R (R (R Z7126 u30 30) u74 74) u94 94),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z88,Z3633,(R (R Z7579 u30 30) u94 94),Z88⟩,⟨(R Z964 u84 84),Z4549,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5462,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u127 Z2852 127),(R (R Z6407 u30 30) u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u102 Z288 102),Z3831,(R Z7762 u108 108),(R u102 Z288 102)⟩,⟨Z1239,(R Z4778 u84 84),Z1239,Z1239⟩,⟨Z2193,Z5614,Z2193,Z2193⟩,⟨Z3068,(R Z6656 u108 108),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z524 15),Z4138,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1389,Z5105,Z1389,Z1389⟩,⟨(R u106 (R u102 Z2392 102) 106),Z5782,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u63 Z3247 63),(R (R Z6896 u74 74) u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4370,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5233 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2634 113),(R Z6081 u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3415,(R (R Z7191 u30 30) u94 94),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3680,(R (R Z7639 u30 30) u94 94),(R u65 Z128 65)⟩,⟨Z1037,Z4588,Z1037,Z1037⟩,⟨(R u104 Z2007 104),Z5508,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u49 Z2929 49),Z6477,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3875,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1285,Z4832,Z1285,Z1285⟩,⟨Z2247,Z5667,Z2247,Z2247⟩,⟨(R (R Z3123 u108 108) u116 116),Z6721,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),Z4186,(R u76 (R Z612 u74 74) 76),(R u76 (R Z612 u74 74) 76)⟩,⟨(R Z1420 u12 12),Z5140,(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨(R Z2478 u40 40),Z5857,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3265 63),(R (R Z6982 u30 30) u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4426,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1782,(R Z5260 u84 84),Z1782,Z1782⟩,⟨Z2700,(R Z6132 u74 74),Z2700,Z2700⟩,⟨Z3488,(R (R Z7242 u30 30) u94 94),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3543,(R Z7338 u108 108),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4502,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1833,(R Z5298 u84 84),Z1833,Z1833⟩,⟨(R (R Z2778 u22 22) u38 38),Z6200,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z211 1),Z3741,(R (R Z7691 u30 30) u94 94),(R u1 Z211 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z4710,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u104 Z2081 104),Z5550,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u106 Z2994 106),(R (R Z6531 u30 30) u94 94),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3980,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1323,Z4881,Z1323,Z1323⟩,⟨Z2341,Z5738,Z2341,Z2341⟩,⟨Z3175,(R (R Z6782 u30 30) u94 94),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z659 79),(R Z4238 u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1491,Z5181,Z1491,Z1491⟩,⟨(R u113 Z2537 113),Z5980,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3316,(R (R (R Z7071 u30 30) u74 74) u94 94),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3593,(R (R Z7423 u30 30) u94 94),(R u1 Z40 1)⟩,⟨Z917,Z4537,Z917,Z917⟩,⟨(R u102 Z1899 102),Z5421,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z2815 63),Z6256,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3794,(R (R (R Z7718 u30 30) u94 94) u108 108),(R (R Z271 u22 22) u38 38)⟩,⟨Z1167,Z4763,Z1167,Z1167⟩,⟨(R u106 Z2168 106),Z5583,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u63 Z3031 63),Z6572,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4036,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1357,(R Z5067 u84 84),Z1357,Z1357⟩,⟨Z2378,Z5763,Z2378,Z2378⟩,⟨Z3220,(R Z6843 u108 108),Z3220,Z3220⟩⟩,⟨⟨(R Z719 u74 74),Z4328,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1606,(R Z5219 u84 84),Z1606,Z1606⟩,⟨(R u113 Z2574 113),Z6036,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3375,(R Z7136 u74 74),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3641,(R (R Z7586 u30 30) u94 94),(R u1 Z92 1)⟩,⟨Z969,Z4568,Z969,Z969⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5469,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u52 Z2870 52),Z6416,(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z3847,(R Z7789 u108 108),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1254,(R Z4782 u84 84),Z1254,Z1254⟩,⟨Z2203,Z5641,Z2203,Z2203⟩,⟨(R u52 Z3085 52),Z6670,(R u52 Z3085 52),(R u52 Z3085 52)⟩⟩,⟨⟨(R Z536 u12 12),Z4152,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1394,Z5111,Z1394,Z1394⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5786,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3251 127),Z6907,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4380,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5243 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u52 Z2652 52),(R Z6102 u74 74),(R u52 Z2652 52),(R u52 Z2652 52)⟩,⟨Z3430,Z7218,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z147,Z3686,(R Z7647 u108 108),Z147⟩,⟨(R Z1046 u22 22),Z4640,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2029,Z5520,Z2029,Z2029⟩,⟨(R u113 Z2943 113),(R (R Z6496 u30 30) u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3880,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1290,Z4844,Z1290,Z1290⟩,⟨(R Z2263 u42 42),Z5671,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u63 Z3127 63),(R (R (R Z6737 u30 30) u74 74) u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R Z4197 u84 84),(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R u76 Z1426 76),Z5145,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u49 Z2509 49),Z5863,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3269 63),(R (R (R Z6987 u30 30) u94 94) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4450,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1789,(R Z5265 u84 84),Z1789,Z1789⟩,⟨(R u49 Z2707 49),(R Z6147 u74 74),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3495,(R (R Z7247 u30 30) u94 94),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3510,Z7264,(R u1 Z4 1)⟩,⟨(R u79 Z786 79),Z4462,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1812,(R Z5272 u84 84),Z1812,Z1812⟩,⟨(R u113 Z2738 113),(R Z6163 u74 74),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z165 u12 12),Z3716,Z7656,(R Z165 u12 12)⟩,⟨(R u86 Z1053 86),Z4678,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u104 Z2062 104),Z5536,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u113 Z2955 113),(R (R Z6512 u30 30) u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z354,Z3885,Z354,Z354⟩,⟨Z1298,Z4855,Z1298,Z1298⟩,⟨Z2300,Z5712,Z2300,Z2300⟩,⟨(R u63 Z3139 63),Z6751,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4206 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u76 Z1436 76),Z5152,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u49 Z2518 49),Z5868,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3274 63),Z6999,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3566,(R (R Z7344 u30 30) u94 94),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4516,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1848,(R Z5303 u84 84),Z1848,Z1848⟩,⟨(R u102 Z2793 102),(R Z6216 u108 108),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u65 Z227 65),Z3758,(R (R Z7697 u30 30) u94 94),(R u65 Z227 65)⟩,⟨Z1142,Z4720,Z1142,Z1142⟩,⟨(R Z2104 u42 42),Z5572,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u106 Z3005 106),Z6540,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u1 Z408 1),Z4005,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1339 u74 74) u94 94),Z4897,(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2347,Z5743,Z2347,Z2347⟩,⟨Z3194,Z6817,Z3194,Z3194⟩⟩,⟨⟨Z678,(R Z4245 u84 84),Z678,Z678⟩,⟨(R Z1496 u94 94),Z5189,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u52 (R u49 Z2542 49) 52),Z5996,(R u52 (R u49 Z2542 49) 52),(R u52 (R u49 Z2542 49) 52)⟩,⟨Z3321,(R (R (R Z7107 u30 30) u74 74) u94 94),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3615,(R (R Z7440 u30 30) u94 94),(R u1 Z45 1)⟩,⟨Z935,Z4542,Z935,Z935⟩,⟨Z1923,Z5441,Z1923,Z1923⟩,⟨(R u127 Z2834 127),(R (R Z6305 u30 30) u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u102 Z277 102),Z3814,(R (R Z7728 u30 30) u94 94),(R u102 Z277 102)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z4769 u84 84),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u108 108),Z5600,(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R u106 (R Z2185 u74 74) 106) u108 108)⟩,⟨(R u127 Z3050 127),Z6598,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z480 u12 12),Z4046,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1370,(R Z5072 u84 84),Z1370,Z1370⟩,⟨(R u102 Z2383 102),Z5774,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R Z3228 u94 94),(R Z6869 u108 108),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u15 Z726 15),Z4350,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u88 Z1649 88),(R Z5224 u84 84),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2594,(R (R Z6060 u30 30) u94 94),Z2594,Z2594⟩,⟨Z3393,Z7175,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3651,(R Z7623 u108 108),(R u1 Z104 1)⟩,⟨(R u52 Z979 52),Z4577,(R u52 Z979 52),(R u52 Z979 52)⟩,⟨Z1990,Z5486,Z1990,Z1990⟩,⟨Z2912,Z6444,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z308 15),Z3860,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1265,Z4820,Z1265,Z1265⟩,⟨Z2229,Z5655,Z2229,Z2229⟩,⟨Z3101,(R Z6683 u108 108),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z550 79),Z4170,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1401,Z5117,Z1401,Z1401⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5828,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3256 127),(R (R Z6960 u30 30) u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4406,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1736 u42 42),(R Z5248 u84 84),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u52 Z2665 52),(R Z6123 u74 74),(R u52 Z2665 52),(R u52 Z2665 52)⟩,⟨Z3456,Z7232,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3522,(R (R Z7296 u30 30) u94 94),(R u1 Z8 1)⟩,⟨(R u79 (R u76 Z790 76) 79),Z4472,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1817,(R Z5276 u84 84),Z1817,Z1817⟩,⟨Z2750,Z6184,Z2750,Z2750⟩⟩,⟨⟨(R u76 Z178 76),Z3725,(R Z7673 u108 108),(R u76 Z178 76)⟩,⟨Z1075,Z4690,Z1075,Z1075⟩,⟨(R u104 (R u102 Z2067 102) 104),Z5540,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨Z2972,(R (R Z6519 u30 30) u94 94),Z2972,Z2972⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z3907 u84 84),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1308,Z4862,Z1308,Z1308⟩,⟨Z2318,Z5716,Z2318,Z2318⟩,⟨(R u127 Z3153 127),(R Z6759 u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4212 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1464,Z5156,Z1464,Z1464⟩,⟨(R u113 Z2527 113),Z5872,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3294 127),(R Z7041 u74 74),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3577,(R (R Z7349 u30 30) u94 94),(R u65 Z32 65)⟩,⟨(R Z885 u22 22),Z4524,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1871,(R Z5307 u84 84),Z1871,Z1871⟩,⟨(R u86 Z2797 86),Z6228,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u65 Z238 65),Z3762,(R (R Z7703 u30 30) u94 94),(R u65 Z238 65)⟩,⟨(R Z1153 u24 24),Z4728,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2110 106),Z5576,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u106 Z3010 106),(R Z6549 u108 108),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u1 Z420 1),Z4012,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1344,(R Z5058 u84 84),Z1344,Z1344⟩,⟨Z2358,Z5747,Z2358,Z2358⟩,⟨(R Z3201 u30 30),(R (R Z6830 u30 30) u94 94),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z689,(R Z4249 u84 84),Z689,Z689⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5208 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2546 49),Z6008,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3327,(R (R (R Z7122 u30 30) u74 74) u94 94),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3619,(R Z7479 u108 108),(R u65 Z68 65)⟩,⟨Z943,Z4546,Z943,Z943⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5459,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u127 Z2847 127),Z6335,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z284,Z3826,(R Z7743 u108 108),Z284⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4773 u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2189,Z5607,Z2189,Z2189⟩,⟨(R u127 Z3061 127),(R Z6612 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4123 u84 84),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1381,Z5100,Z1381,Z1381⟩,⟨(R u106 Z2387 106),Z5779,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u63 Z3238 63),(R Z6884 u74 74),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4362,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5230 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2610 49),Z6071,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3399,(R Z7183 u108 108),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3666,(R (R Z7635 u30 30) u94 94),(R u65 Z118 65)⟩,⟨(R u52 Z990 52),Z4581,(R u52 Z990 52),(R u52 Z990 52)⟩,⟨(R Z2002 u40 40),Z5505,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2921 49),Z6454,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z317 15),Z3868,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1274,Z4824,Z1274,Z1274⟩,⟨(R Z2238 u108 108),Z5660,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3120 u108 108),(R Z6713 u74 74),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z557 79),Z4180,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1409,Z5135,Z1409,Z1409⟩,⟨(R Z2475 u40 40),Z5854,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3260 127),Z6976,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4418,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z5255 u84 84),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u52 Z2669 52),(R (R (R Z6128 u30 30) u74 74) u94 94),(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3464,(R (R Z7238 u30 30) u94 94),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3539,(R (R Z7332 u30 30) u94 94),(R u65 Z19 65)⟩,⟨Z811,Z4492,Z811,Z811⟩,⟨(R u52 Z1826 52),(R Z5289 u84 84),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R Z2774 u38 38),Z6194,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u1 Z200 1),Z3735,Z7683,(R u1 Z200 1)⟩,⟨(R u86 Z1108 86),Z4698,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5547,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R Z2989 u42 42),(R (R Z6528 u30 30) u94 94),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u104 Z386 104),Z3958,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R Z1314 u30 30),Z4866,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2338,Z5729,Z2338,Z2338⟩,⟨(R u127 Z3164 127),(R (R Z6768 u30 30) u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4222 u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1470 u30 30),Z5171,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2531 113),Z5962,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3298 127),(R (R Z7048 u74 74) u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3585,(R Z7372 u108 108),(R u1 Z37 1)⟩,⟨(R Z889 u22 22),Z4534,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R Z1893 u38 38),(R Z5311 u84 84),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2808 63),Z6248,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z249,Z3769,(R (R Z7708 u30 30) u94 94),Z249⟩,⟨(R u88 Z1159 88),Z4754,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u106 Z2116 106),Z5580,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3024 63),Z6563,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4030,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1351,(R Z5062 u84 84),Z1351,Z1351⟩,⟨(R u106 Z2375 106),Z5751,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3214,(R (R Z6835 u30 30) u94 94),Z3214,Z3214⟩⟩,⟨⟨(R Z696 u30 30),Z4318,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5214 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2550 49),(R Z6030 u74 74),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3357,(R (R (R Z7127 u30 30) u74 74) u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3635,(R (R Z7580 u30 30) u94 94),(R u1 Z89 1)⟩,⟨(R Z965 u84 84),Z4550,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5463,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z2855,(R (R Z6408 u30 30) u94 94),Z2855,Z2855⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z3832,Z7768,(R u102 (R u86 Z289 86) 102)⟩,⟨Z1242,(R Z4779 u84 84),Z1242,Z1242⟩,⟨Z2197,Z5615,Z2197,Z2197⟩,⟨Z3071,Z6659,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z525 15),Z4142,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1390,Z5107,Z1390,Z1390⟩,⟨(R u106 Z2393 106),Z5783,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3248 127),Z6901,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z738 15),Z4374,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5234 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2635 113),(R Z6084 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3417,Z7194,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3682,(R (R Z7641 u30 30) u94 94),(R u65 Z129 65)⟩,⟨Z1038,Z4634,Z1038,Z1038⟩,⟨(R u104 Z2009 104),Z5510,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u49 Z2930 49),(R (R Z6493 u30 30) u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3876,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1286,Z4833,Z1286,Z1286⟩,⟨Z2248,Z5668,Z2248,Z2248⟩,⟨Z3124,(R Z6726 u108 108),Z3124,Z3124⟩⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u108 108),(R Z4193 u84 84),(R (R u76 (R Z613 u74 74) 76) u108 108),(R (R u76 (R Z613 u74 74) 76) u108 108)⟩,⟨Z1421,Z5142,Z1421,Z1421⟩,⟨(R Z2479 u40 40),Z5859,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3266 63),(R (R Z6983 u30 30) u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z758,Z4428,Z758,Z758⟩,⟨Z1783,(R Z5262 u84 84),Z1783,Z1783⟩,⟨(R u49 Z2701 49),(R Z6135 u74 74),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3489,(R (R (R Z7243 u30 30) u94 94) u108 108),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3553,Z7339,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4506,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u52 Z1834 52),(R Z5299 u84 84),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6202,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z213 1),Z3742,(R (R (R Z7692 u30 30) u94 94) u108 108),(R u1 Z213 1)⟩,⟨(R u86 Z1121 86),Z4712,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2083,Z5562,Z2083,Z2083⟩,⟨(R u106 Z2997 106),(R (R Z6532 u30 30) u94 94),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u88 Z396 88),(R Z3982 u84 84),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1329,Z4889,Z1329,Z1329⟩,⟨Z2342,Z5739,Z2342,Z2342⟩,⟨Z3177,(R Z6788 u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z660 79),(R Z4240 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1492,Z5182,Z1492,Z1492⟩,⟨(R u113 Z2538 113),(R (R Z5985 u30 30) u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3317,(R (R (R Z7096 u30 30) u74 74) u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3595,Z7426,(R u1 Z41 1)⟩,⟨Z922,Z4538,Z922,Z922⟩,⟨(R u102 Z1900 102),Z5425,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u63 Z2820 63),Z6260,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3799,(R (R Z7721 u30 30) u94 94),(R (R Z272 u22 22) u38 38)⟩,⟨Z1181,Z4764,Z1181,Z1181⟩,⟨(R u106 Z2170 106),Z5584,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3036 63),Z6580,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4038,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1363,(R Z5068 u84 84),Z1363,Z1363⟩,⟨(R u106 (R u102 Z2379 102) 106),Z5764,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3224,Z6844,Z3224,Z3224⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),Z4332,(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5220 u84 84),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2575 113),Z6050,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3376,(R Z7144 u74 74),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3642,(R (R Z7587 u30 30) u94 94),(R u1 Z100 1)⟩,⟨Z972,Z4572,Z972,Z972⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5470,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6420,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3848,(R Z7844 u108 108),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1259,(R Z4783 u84 84),Z1259,Z1259⟩,⟨Z2204,Z5648,Z2204,Z2204⟩,⟨(R u52 Z3086 52),Z6672,(R u52 Z3086 52),(R u52 Z3086 52)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4158,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1395,Z5112,Z1395,Z1395⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5787,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3252 127),Z6920,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4384,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1712,(R Z5244 u84 84),Z1712,Z1712⟩,⟨(R u52 Z2654 52),(R Z6103 u74 74),(R u52 Z2654 52),(R u52 Z2654 52)⟩,⟨Z3451,(R Z7222 u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z148,Z3688,Z7648,Z148⟩,⟨(R Z1048 u22 22),Z4644,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u104 (R u102 Z2057 102) 104),Z5521,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u113 Z2946 113),(R (R Z6498 u30 30) u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3881,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1291,Z4849,Z1291,Z1291⟩,⟨(R (R Z2264 u12 12) u42 42),Z5699,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨(R u63 Z3128 63),(R Z6738 u74 74),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u108 108),(R Z4198 u84 84),(R (R u76 (R Z617 u74 74) 76) u108 108),(R (R u76 (R Z617 u74 74) 76) u108 108)⟩,⟨Z1427,Z5146,Z1427,Z1427⟩,⟨(R u49 Z2510 49),Z5864,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3270 63),(R (R Z6988 u30 30) u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4454,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1796,(R Z5266 u84 84),Z1796,Z1796⟩,⟨(R u49 Z2719 49),(R Z6148 u74 74),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3496,(R Z7252 u108 108),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3512,(R Z7283 u108 108),(R u1 Z5 1)⟩,⟨(R u79 Z787 79),Z4464,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1813,(R Z5273 u84 84),Z1813,Z1813⟩,⟨(R u113 Z2743 113),(R Z6168 u74 74),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z167 u12 12),Z3719,Z7658,(R Z167 u12 12)⟩,⟨(R u86 Z1057 86),Z4680,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u104 Z2063 104),Z5537,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u113 Z2956 113),(R (R (R Z6514 u30 30) u94 94) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z364,Z3886,Z364,Z364⟩,⟨Z1302,Z4856,Z1302,Z1302⟩,⟨Z2303,Z5713,Z2303,Z2303⟩,⟨(R u63 Z3140 63),Z6752,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4209 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u76 Z1439 76),Z5153,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u49 Z2524 49),Z5869,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3291 127),(R Z7004 u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3572,(R (R Z7345 u30 30) u94 94),(R u65 Z28 65)⟩,⟨Z864,Z4521,Z864,Z864⟩,⟨(R u104 Z1851 104),(R Z5304 u84 84),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u86 Z2794 86),Z6218,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u65 Z232 65),Z3759,(R (R Z7699 u30 30) u94 94),(R u65 Z232 65)⟩,⟨Z1145,Z4722,Z1145,Z1145⟩,⟨(R Z2105 u42 42),Z5573,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3006,Z6546,Z3006,Z3006⟩⟩,⟨⟨(R u1 Z411 1),Z4006,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1340 u74 74) u94 94),Z4899,(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨Z2348,Z5744,Z2348,Z2348⟩,⟨Z3198,(R (R Z6818 u30 30) u94 94),Z3198,Z3198⟩⟩,⟨⟨Z680,(R Z4246 u84 84),Z680,Z680⟩,⟨(R Z1497 u94 94),Z5190,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u52 (R u49 Z2543 49) 52),Z5998,(R u52 (R u49 Z2543 49) 52),(R u52 (R u49 Z2543 49) 52)⟩,⟨Z3324,(R (R (R Z7118 u30 30) u74 74) u94 94),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3616,(R (R Z7442 u30 30) u94 94),(R u65 Z62 65)⟩,⟨Z939,Z4543,Z939,Z939⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5451,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u127 Z2837 127),(R (R Z6306 u30 30) u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u86 Z281 86),Z3816,(R (R Z7729 u30 30) u94 94),(R u86 Z281 86)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z4770 u84 84),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),Z5604,(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,⟨(R u127 Z3051 127),Z6600,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4048,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1371,Z5091,Z1371,Z1371⟩,⟨Z2384,Z5775,Z2384,Z2384⟩,⟨(R Z3229 u94 94),(R Z6874 u108 108),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z727 15),Z4354,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u88 Z1650 88),(R Z5225 u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u52 (R u49 Z2597 49) 52),Z6063,(R u52 (R u49 Z2597 49) 52),(R u52 (R u49 Z2597 49) 52)⟩,⟨Z3394,Z7176,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3654,(R Z7626 u108 108),(R u65 Z115 65)⟩,⟨(R u52 Z980 52),Z4578,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R Z1998 u40 40),Z5496,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u49 Z2914 49),Z6448,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3861,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1267,Z4821,Z1267,Z1267⟩,⟨Z2235,Z5657,Z2235,Z2235⟩,⟨Z3110,(R Z6684 u108 108),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z551 79),Z4174,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1403,Z5125,Z1403,Z1403⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5833,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3257 127),Z6961,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4409,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5250 u84 84),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u52 Z2666 52),(R (R (R Z6125 u30 30) u74 74) u94 94),(R u52 Z2666 52),(R u52 Z2666 52)⟩,⟨Z3458,(R Z7233 u108 108),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3524,Z7299,(R u1 Z9 1)⟩,⟨(R u79 (R u76 Z791 76) 79),Z4474,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1818,(R Z5286 u84 84),Z1818,Z1818⟩,⟨Z2753,Z6186,Z2753,Z2753⟩⟩,⟨⟨(R u76 Z182 76),Z3726,Z7674,(R u76 Z182 76)⟩,⟨(R u88 (R u86 Z1103 86) 88),Z4692,(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R u104 (R u102 Z2068 102) 104),Z5541,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨Z2978,(R (R Z6520 u30 30) u94 94),Z2978,Z2978⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3927,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1309 u30 30),Z4863,(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨Z2319,Z5726,Z2319,Z2319⟩,⟨(R u127 Z3154 127),Z6760,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4213 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1465,Z5166,Z1465,Z1465⟩,⟨(R u113 Z2528 113),Z5930,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3295 127),(R (R (R Z7042 u30 30) u74 74) u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3578,(R (R Z7351 u30 30) u94 94),(R u65 Z34 65)⟩,⟨(R Z886 u22 22),Z4530,(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z1885,(R Z5308 u84 84),Z1885,Z1885⟩,⟨(R u102 (R u86 Z2798 86) 102),Z6230,(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩⟩,⟨⟨(R u65 Z239 65),Z3763,(R (R Z7704 u30 30) u94 94),(R u65 Z239 65)⟩,⟨(R Z1154 u24 24),Z4730,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2112 106),Z5577,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u106 Z3011 106),(R Z6551 u108 108),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u1 Z421 1),Z4018,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1345,(R Z5059 u84 84),Z1345,Z1345⟩,⟨Z2364,Z5748,Z2364,Z2364⟩,⟨(R Z3203 u30 30),(R (R Z6831 u30 30) u94 94),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R Z692 u30 30),(R Z4250 u84 84),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5210 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2547 49),(R Z6011 u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3328,(R (R (R (R Z7123 u30 30) u74 74) u94 94) u108 108),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3620,(R (R Z7567 u30 30) u94 94),(R u65 Z71 65)⟩,⟨Z961,Z4547,Z961,Z961⟩,⟨(R u102 Z1957 102),Z5460,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2849 127),(R (R Z6405 u30 30) u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u86 Z285 86),Z3829,(R Z7759 u108 108),(R u86 Z285 86)⟩,⟨Z1235,(R Z4774 u84 84),Z1235,Z1235⟩,⟨Z2191,Z5612,Z2191,Z2191⟩,⟨(R u127 Z3062 127),Z6615,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z4130,(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨Z1382,Z5102,Z1382,Z1382⟩,⟨(R u102 Z2389 102),Z5780,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3240 63),(R (R (R Z6890 u30 30) u74 74) u94 94),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4364,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5231 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2632 113),Z6079,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3412,Z7184,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3668,(R (R Z7637 u30 30) u94 94),(R u65 Z126 65)⟩,⟨(R Z991 u24 24),Z4584,(R Z991 u24 24),(R Z991 u24 24)⟩,⟨(R u104 Z2004 104),Z5506,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u49 Z2926 49),Z6460,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3873,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1282,Z4825,Z1282,Z1282⟩,⟨(R Z2240 u108 108),Z5661,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3121 u108 108) u116 116),Z6714,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u76 Z599 76),Z4182,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1412,Z5136,Z1412,Z1412⟩,⟨(R Z2476 u40 40),Z5855,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3263 127),(R Z6977 u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4419,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1765,(R Z5256 u84 84),Z1765,Z1765⟩,⟨(R u52 Z2670 52),(R Z6130 u74 74),(R u52 Z2670 52),(R u52 Z2670 52)⟩,⟨Z3465,(R (R Z7239 u30 30) u94 94),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3540,Z7333,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4494,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u52 Z1828 52),(R Z5290 u84 84),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6196,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z201 1),Z3738,(R (R Z7688 u30 30) u94 94),(R u1 Z201 1)⟩,⟨(R u88 (R u86 Z1114 86) 88),Z4700,(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5548,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R Z2990 u42 42),(R (R Z6529 u30 30) u94 94),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u88 Z391 88),Z3959,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1316,Z4867,Z1316,Z1316⟩,⟨Z2339,Z5730,Z2339,Z2339⟩,⟨(R u127 Z3165 127),(R Z6774 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4223 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1471 u30 30),Z5178,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2532 113),Z5968,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3299 127),(R Z7049 u74 74),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3589,(R Z7390 u108 108),(R u1 Z38 1)⟩,⟨(R u86 Z908 86),Z4535,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R Z1894 u38 38),(R Z5312 u84 84),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2811 63),(R (R Z6250 u30 30) u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z258,Z3773,(R (R Z7710 u30 30) u94 94),Z258⟩,⟨(R u88 Z1161 88),Z4757,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2135,Z5581,Z2135,Z2135⟩,⟨(R u63 Z3025 63),Z6566,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4032,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1355,(R Z5063 u84 84),Z1355,Z1355⟩,⟨(R u102 Z2376 102),Z5752,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3215,(R (R Z6837 u30 30) u94 94),Z3215,Z3215⟩⟩,⟨⟨(R Z697 u30 30),Z4322,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5217 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2551 49),(R Z6031 u74 74),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3359,(R Z7133 u74 74),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3637,(R (R (R Z7583 u30 30) u94 94) u108 108),(R u1 Z90 1)⟩,⟨(R Z966 u84 84),Z4552,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5467,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2859,Z6410,Z2859,Z2859⟩⟩,⟨⟨(R u86 Z290 86),Z3842,(R Z7771 u108 108),(R u86 Z290 86)⟩,⟨Z1247,(R Z4780 u84 84),Z1247,Z1247⟩,⟨Z2198,Z5616,Z2198,Z2198⟩,⟨(R u52 Z3073 52),Z6667,(R u52 Z3073 52),(R u52 Z3073 52)⟩⟩,⟨⟨(R u15 Z530 15),Z4146,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1392,Z5109,Z1392,Z1392⟩,⟨(R u102 Z2394 102),Z5784,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3249 127),Z6905,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4377,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5236 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2636 113),Z6087,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3418,(R (R Z7216 u30 30) u94 94),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3683,(R (R Z7642 u30 30) u94 94),(R u65 Z130 65)⟩,⟨(R Z1044 u22 22),Z4636,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u104 Z2010 104),Z5517,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u49 Z2932 49),(R (R Z6494 u30 30) u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3878,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1287,Z4836,Z1287,Z1287⟩,⟨Z2250,Z5669,Z2250,Z2250⟩,⟨(R u63 Z3125 63),(R Z6731 u74 74),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u108 108),(R Z4194 u84 84),(R (R u76 (R Z614 u74 74) 76) u108 108),(R (R u76 (R Z614 u74 74) 76) u108 108)⟩,⟨(R u76 Z1423 76),Z5143,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u104 Z2494 104),Z5860,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3267 63),(R (R Z6984 u30 30) u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4432,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1786,(R Z5263 u84 84),Z1786,Z1786⟩,⟨(R u49 Z2705 49),(R Z6136 u74 74),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3491,(R (R Z7244 u30 30) u94 94),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3560,Z7341,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4510,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u52 Z1838 52),(R Z5300 u84 84),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u102 Z2787 102),Z6210,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u65 Z221 65),Z3745,(R (R Z7693 u30 30) u94 94),(R u65 Z221 65)⟩,⟨(R (R u86 Z1127 86) u94 94),Z4714,(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨Z2095,Z5563,Z2095,Z2095⟩,⟨(R u106 Z3001 106),Z6535,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3998,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R (R Z1335 u74 74) u94 94),Z4894,(R (R Z1335 u74 74) u94 94),(R (R Z1335 u74 74) u94 94)⟩,⟨Z2343,Z5740,Z2343,Z2343⟩,⟨Z3182,(R (R Z6807 u30 30) u94 94),Z3182,Z3182⟩⟩,⟨⟨Z669,(R Z4241 u84 84),Z669,Z669⟩,⟨Z1493,Z5184,Z1493,Z1493⟩,⟨(R u113 Z2539 113),(R (R Z5988 u30 30) u94 94),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3318,(R Z7097 u74 74),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3596,(R Z7429 u108 108),(R u1 Z42 1)⟩,⟨Z923,Z4539,Z923,Z923⟩,⟨(R u102 Z1905 102),Z5428,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z2821 63),Z6272,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3800,(R (R (R Z7723 u30 30) u94 94) u108 108),(R (R Z273 u22 22) u38 38)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z4765,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u106 Z2179 106),Z5585,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u63 Z3037 63),(R Z6583 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z455 u74 74),Z4040,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1364,(R Z5069 u84 84),Z1364,Z1364⟩,⟨(R u106 Z2380 106),Z5765,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R Z3225 u94 94),Z6846,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R Z721 u94 94),Z4338,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z5221 u84 84),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u113 Z2576 113),Z6052,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3378,(R (R Z7163 u74 74) u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3645,Z7595,(R u1 Z101 1)⟩,⟨Z973,Z4573,Z973,Z973⟩,⟨(R u102 Z1975 102),Z5471,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6428,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z300,Z3849,Z300,Z300⟩,⟨Z1260,Z4808,Z1260,Z1260⟩,⟨Z2205,Z5649,Z2205,Z2205⟩,⟨(R u52 Z3088 52),(R Z6675 u108 108),(R u52 Z3088 52),(R u52 Z3088 52)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4160,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1396,Z5113,Z1396,Z1396⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5788,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3253 127),(R (R Z6921 u30 30) u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4397,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1733 u38 38) u42 42),(R Z5245 u84 84),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u52 Z2658 52),(R Z6104 u74 74),(R u52 Z2658 52),(R u52 Z2658 52)⟩,⟨Z3452,(R (R Z7227 u30 30) u94 94),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z153,Z3697,Z7651,Z153⟩,⟨Z1049,Z4646,Z1049,Z1049⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5529,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u113 Z2947 113),(R (R Z6500 u30 30) u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3882,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1292,Z4851,Z1292,Z1292⟩,⟨(R (R Z2266 u12 12) u42 42),Z5706,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨(R u63 Z3136 63),(R (R Z6743 u74 74) u108 108),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z618,(R Z4199 u84 84),Z618,Z618⟩,⟨(R u76 Z1430 76),Z5147,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u49 Z2511 49),Z5865,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3271 63),(R (R Z6990 u30 30) u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4456,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1797,(R Z5267 u84 84),Z1797,Z1797⟩,⟨(R u113 Z2727 113),(R (R Z6150 u74 74) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3498,Z7255,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3517,(R Z7286 u108 108),(R u1 Z6 1)⟩,⟨(R u79 Z788 79),Z4466,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1814,(R Z5274 u84 84),Z1814,Z1814⟩,⟨(R u113 Z2744 113),Z6172,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u76 Z172 76),Z3721,Z7663,(R u76 Z172 76)⟩,⟨(R u86 Z1058 86),Z4682,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u104 Z2064 104),Z5538,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u113 Z2958 113),(R (R (R Z6516 u30 30) u94 94) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z374 u24 24),Z3895,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1303,Z4857,Z1303,Z1303⟩,⟨Z2304,Z5714,Z2304,Z2304⟩,⟨(R u127 Z3151 127),(R (R Z6753 u30 30) u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4210 u84 84),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1442 u84 84),Z5154,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2525 113),Z5870,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3292 127),Z7007,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3574,(R (R Z7347 u30 30) u94 94),(R u65 Z29 65)⟩,⟨Z878,Z4522,Z878,Z878⟩,⟨(R u104 Z1857 104),(R Z5305 u84 84),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u102 (R u86 Z2795 86) 102),Z6220,(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩⟩,⟨⟨(R u65 Z233 65),Z3760,(R (R (R Z7700 u30 30) u94 94) u108 108),(R u65 Z233 65)⟩,⟨(R Z1150 u24 24),Z4724,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2107 u42 42),Z5574,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u106 Z3007 106),Z6547,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u1 Z414 1),Z4007,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1341,Z4900,Z1341,Z1341⟩,⟨Z2351,Z5745,Z2351,Z2351⟩,⟨(R Z3199 u30 30),(R Z6824 u108 108),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z682,(R Z4247 u84 84),Z682,Z682⟩,⟨Z1499,Z5191,Z1499,Z1499⟩,⟨(R u52 (R u49 Z2544 49) 52),Z6000,(R u52 (R u49 Z2544 49) 52),(R u52 (R u49 Z2544 49) 52)⟩,⟨Z3325,(R (R (R Z7119 u30 30) u74 74) u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3617,(R (R Z7443 u30 30) u94 94),(R u65 Z64 65)⟩,⟨Z940,Z4544,Z940,Z940⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5454,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u127 Z2840 127),(R (R Z6308 u30 30) u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u102 Z282 102),Z3817,(R (R Z7732 u30 30) u94 94),(R u102 Z282 102)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z4771 u84 84),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u106 (R Z2187 u74 74) 106),Z5605,(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R u127 Z3056 127),Z6607,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),(R Z4121 u84 84),(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨Z1375,Z5092,Z1375,Z1375⟩,⟨(R u106 (R u102 Z2385 102) 106),Z5776,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨(R u63 Z3234 63),(R Z6876 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4356,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1655 u94 94),(R Z5227 u84 84),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u52 (R u49 Z2598 49) 52),Z6064,(R u52 (R u49 Z2598 49) 52),(R u52 (R u49 Z2598 49) 52)⟩,⟨Z3395,(R (R Z7177 u30 30) u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3661,(R (R Z7633 u30 30) u94 94),(R u65 Z116 65)⟩,⟨(R u52 Z985 52),Z4579,(R u52 Z985 52),(R u52 Z985 52)⟩,⟨(R Z1999 u40 40),Z5503,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u49 Z2917 49),(R (R Z6449 u30 30) u94 94),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3864,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1268,Z4822,Z1268,Z1268⟩,⟨(R Z2236 u108 108),Z5658,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z6688 u108 108),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z555 79),Z4176,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1405,Z5127,Z1405,Z1405⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5834,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3258 127),(R (R Z6971 u30 30) u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4410,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z5252 u84 84),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u52 Z2667 52),(R (R (R Z6126 u30 30) u74 74) u94 94),(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3460,Z7234,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3525,Z7320,(R u1 Z12 1)⟩,⟨(R u79 Z793 79),Z4476,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1820,(R Z5287 u84 84),Z1820,Z1820⟩,⟨Z2755,(R (R Z6190 u30 30) u94 94),Z2755,Z2755⟩⟩,⟨⟨(R u76 Z185 76),Z3729,Z7676,(R u76 Z185 76)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z4694,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u104 (R u102 Z2069 102) 104),Z5545,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨Z2983,(R (R Z6525 u30 30) u94 94),Z2983,Z2983⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3931,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1310 u30 30),Z4864,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2327,Z5727,Z2327,Z2327⟩,⟨(R u127 Z3162 127),Z6763,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4215 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1467,Z5167,Z1467,Z1467⟩,⟨(R u113 Z2529 113),(R Z5958 u74 74),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3296 127),(R Z7043 u74 74),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨Z35,Z3579,(R (R Z7352 u30 30) u94 94),Z35⟩,⟨(R Z887 u22 22),Z4532,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1886,(R Z5309 u84 84),Z1886,Z1886⟩,⟨(R u102 (R u86 Z2799 86) 102),Z6232,(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩⟩,⟨⟨Z244,Z3764,(R (R Z7706 u30 30) u94 94),Z244⟩,⟨(R u88 Z1156 88),Z4732,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u106 Z2113 106),Z5578,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3013,(R Z6552 u108 108),Z3013,Z3013⟩⟩,⟨⟨(R u1 Z423 1),Z4020,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1349,(R Z5060 u84 84),Z1349,Z1349⟩,⟨(R (R Z2369 u38 38) u42 42),Z5749,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3208,(R (R Z6833 u30 30) u94 94),Z3208,Z3208⟩⟩,⟨⟨(R Z694 u30 30),(R Z4251 u84 84),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5211 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2548 49),Z6014,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3351,(R (R (R Z7124 u30 30) u74 74) u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3632,(R (R Z7578 u30 30) u94 94),(R Z87 u74 74)⟩,⟨Z962,Z4548,Z962,Z962⟩,⟨(R u102 Z1958 102),Z5461,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u127 Z2850 127),(R (R Z6406 u30 30) u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u86 Z287 86),Z3830,(R Z7761 u108 108),(R u86 Z287 86)⟩,⟨Z1236,(R Z4776 u84 84),Z1236,Z1236⟩,⟨Z2192,Z5613,Z2192,Z2192⟩,⟨(R u127 Z3063 127),Z6623,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z512,Z4134,Z512,Z512⟩,⟨Z1388,Z5104,Z1388,Z1388⟩,⟨(R u106 (R u102 Z2391 102) 106),Z5781,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u63 Z3245 63),(R Z6891 u74 74),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4366,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5232 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2633 113),Z6080,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3413,Z7186,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3670,(R (R (R Z7638 u30 30) u94 94) u108 108),(R u65 Z127 65)⟩,⟨Z1023,Z4586,Z1023,Z1023⟩,⟨(R u104 Z2006 104),Z5507,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u49 Z2927 49),Z6472,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3874,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1283,Z4827,Z1283,Z1283⟩,⟨Z2241,Z5662,Z2241,Z2241⟩,⟨(R (R Z3122 u108 108) u116 116),(R (R Z6720 u30 30) u94 94),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u76 Z608 76),Z4184,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R Z1418 u12 12),Z5138,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2477,Z5856,Z2477,Z2477⟩,⟨Z3264,Z6980,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z753 79),Z4422,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1770,(R Z5258 u84 84),Z1770,Z1770⟩,⟨(R u52 Z2671 52),(R Z6131 u74 74),(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3467,(R (R Z7240 u30 30) u94 94),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3542,Z7335,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4498,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u52 Z1832 52),(R Z5291 u84 84),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6198,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z206 1),Z3739,(R (R Z7689 u30 30) u94 94),(R u1 Z206 1)⟩,⟨(R u88 (R u86 Z1115 86) 88),Z4706,(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨(R u104 Z2073 104),Z5549,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R Z2991 u42 42),(R (R Z6530 u30 30) u94 94),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u104 Z392 104),Z3978,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1318,Z4878,Z1318,Z1318⟩,⟨Z2340,Z5731,Z2340,Z2340⟩,⟨(R u127 Z3166 127),Z6775,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4234 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1490,Z5179,Z1490,Z1490⟩,⟨(R u113 Z2534 113),Z5978,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3300 127),(R (R (R Z7057 u30 30) u74 74) u94 94),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3591,(R (R Z7412 u30 30) u94 94),(R u1 Z39 1)⟩,⟨(R Z914 u84 84),Z4536,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z1896 u38 38),Z5420,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2814 63),(R (R Z6252 u30 30) u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3774,(R (R Z7711 u30 30) u94 94),(R (R Z270 u22 22) u38 38)⟩,⟨(R u88 Z1162 88),Z4758,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2167 106),Z5582,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u63 Z3030 63),Z6568,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4034,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1356,(R Z5065 u84 84),Z1356,Z1356⟩,⟨Z2377,Z5762,Z2377,Z2377⟩,⟨Z3217,(R (R Z6838 u30 30) u94 94),Z3217,Z3217⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),Z4326,(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5218 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2572 113),Z6034,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3372,(R Z7135 u74 74),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3639,(R (R Z7584 u30 30) u94 94),(R u1 Z91 1)⟩,⟨(R Z967 u84 84),Z4560,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5468,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u52 Z2860 52),Z6412,(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨(R u102 Z291 102),Z3843,(R Z7787 u108 108),(R u102 Z291 102)⟩,⟨Z1248,(R Z4781 u84 84),Z1248,Z1248⟩,⟨Z2199,Z5630,Z2199,Z2199⟩,⟨(R u52 Z3079 52),Z6668,(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨(R u15 Z531 15),Z4148,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1393,Z5110,Z1393,Z1393⟩,⟨Z2401,Z5785,Z2401,Z2401⟩,⟨(R u127 Z3250 127),(R (R Z6906 u30 30) u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4378,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5237 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2645 u116 116),Z6095,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3420,Z7217,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z141,Z3684,Z7643,Z141⟩,⟨(R Z1045 u22 22),Z4638,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u104 Z2013 104),Z5518,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u113 Z2940 113),(R (R Z6495 u30 30) u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3879,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1288,Z4838,Z1288,Z1288⟩,⟨Z2259,Z5670,Z2259,Z2259⟩,⟨(R u63 Z3126 63),(R Z6735 u74 74),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),(R Z4195 u84 84),(R (R u76 (R Z615 u74 74) 76) u108 108),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,⟨Z1424,Z5144,Z1424,Z1424⟩,⟨(R Z2503 u108 108),Z5862,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3268 63),(R (R Z6986 u30 30) u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4448,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1788,(R Z5264 u84 84),Z1788,Z1788⟩,⟨(R u49 Z2706 49),(R Z6139 u74 74),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3493,(R (R Z7246 u30 30) u94 94),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3561,Z7342,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4513,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1840 u40 40),(R Z5301 u84 84),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u86 Z2788 86),Z6212,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u65 Z225 65),Z3746,(R (R Z7695 u30 30) u94 94),(R u65 Z225 65)⟩,⟨Z1129,Z4716,Z1129,Z1129⟩,⟨Z2096,Z5564,Z2096,Z2096⟩,⟨(R u106 Z3003 106),Z6536,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4000,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R Z1336 u94 94),Z4895,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2344,Z5741,Z2344,Z2344⟩,⟨Z3185,Z6808,Z3185,Z3185⟩⟩,⟨⟨Z671,(R Z4242 u84 84),Z671,Z671⟩,⟨(R Z1494 u94 94),Z5185,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2540 113),Z5991,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3319,(R Z7098 u74 74),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3613,(R (R Z7434 u30 30) u94 94),(R u1 Z43 1)⟩,⟨Z924,Z4540,Z924,Z924⟩,⟨(R u102 Z1906 102),Z5429,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z2824 63),(R Z6276 u108 108),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z275,Z3810,(R (R (R Z7725 u30 30) u94 94) u108 108),Z275⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4766,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R (R u106 Z2183 106) u108 108),Z5586,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u127 Z3045 127),(R Z6584 u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z465,Z4042,Z465,Z465⟩,⟨Z1366,(R Z5070 u84 84),Z1366,Z1366⟩,⟨(R u106 Z2381 106),Z5766,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R Z3226 u94 94),(R Z6851 u108 108),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R (R Z722 u74 74) u94 94),Z4340,(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨(R Z1629 u30 30),(R Z5222 u84 84),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2577 113),(R (R Z6058 u30 30) u94 94),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3380,(R (R Z7166 u74 74) u108 108),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3647,Z7596,(R u1 Z102 1)⟩,⟨(R u52 Z974 52),Z4575,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1977,Z5472,Z1977,Z1977⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6432 u108 108),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u15 Z302 15),Z3854,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1262,Z4811,Z1262,Z1262⟩,⟨Z2212,Z5650,Z2212,Z2212⟩,⟨(R u52 Z3091 52),(R Z6676 u108 108),(R u52 Z3091 52),(R u52 Z3091 52)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4166,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1398,Z5114,Z1398,Z1398⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5824,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3254 127),(R Z6927 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4399,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5246 u84 84),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u52 Z2660 52),(R Z6108 u74 74),(R u52 Z2660 52),(R u52 Z2660 52)⟩,⟨Z3454,Z7228,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z154,Z3701,Z7652,Z154⟩,⟨(R u86 Z1051 86),Z4648,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5532,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u113 Z2952 113),(R (R Z6503 u30 30) u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z349,Z3883,Z349,Z349⟩,⟨Z1296,Z4853,Z1296,Z1296⟩,⟨(R (R Z2268 u12 12) u42 42),Z5709,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨(R u63 Z3137 63),(R Z6747 u74 74),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4201 u84 84),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u76 Z1432 76),Z5149,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u49 Z2514 49),Z5866,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3272 63),(R (R Z6991 u30 30) u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4458,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1799,(R Z5269 u84 84),Z1799,Z1799⟩,⟨(R u113 Z2731 113),(R (R Z6151 u74 74) u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3501,Z7256,Z3501,Z3501⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33336 ok33336)
