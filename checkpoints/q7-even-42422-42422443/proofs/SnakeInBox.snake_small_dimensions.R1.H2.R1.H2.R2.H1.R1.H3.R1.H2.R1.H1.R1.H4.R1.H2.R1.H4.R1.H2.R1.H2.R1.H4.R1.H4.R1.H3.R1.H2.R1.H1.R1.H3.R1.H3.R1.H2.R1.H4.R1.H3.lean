import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s22859 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490125) (lf 57349) (lf 57349)) (node (lf 15101075617) (lf 1116976278525280280) (lf 15101075617) (lf 15101075617)) (node (lf 12175328519691862294538) (lf 1098989372571549770) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 139104396091621)) (node (node (lf 84122371432581) (lf 878285499884830736) (lf 84122371432581) (lf 84122371432581)) (node (lf 1053944578863022218) (lf 7896071247040891846696) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 64327135043605) (lf 7674692288364302270476) (lf 64327135043605) (lf 64327135043605)) (lf 13724918087124272316500)) (node (node (lf 1543675923) (lf 954870335063883822) (lf 1543675923) (lf 1543675923)) (node (lf 1548467) (lf 123158187999296) (lf 1548467) (lf 1548467)) (node (lf 68725987057693) (lf 7453331372673524531236) (lf 68725987057693) (lf 68725987057693)) (lf 114852675792886373586534460)) (node (node (lf 12550627475) (lf 85771570872336) (lf 12550627475) (lf 12550627475)) (node (lf 4362575931) (lf 891817739512496148) (lf 4362575931) (lf 4362575931)) (node (lf 16443580645) (lf 8707854098070271393852) (lf 16443580645) (lf 16443580645)) (lf 3375385))) (node (node (node (lf 1335435) (lf 3490139) (lf 1335435) (lf 1335435)) (node (lf 30239724216359) (lf 9150341751067296202780) (lf 30239724216359) (lf 30239724216359)) (node (lf 51132458639373) (lf 6051198663690790535176) (lf 51132458639373) (lf 51132458639373)) (lf 16040943791)) (node (node (lf 13624254603) (lf 878287699444989976) (lf 13624254603) (lf 13624254603)) (node (lf 892941) (lf 8855446054063609479208) (lf 892941) (lf 892941)) (node (lf 12618104422856248573974) (lf 8560235083095773691916) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 16712130775)) (node (node (lf 1220629) (lf 963877535123947578) (lf 1220629) (lf 1220629)) (node (lf 16443220133) (lf 138554572243056) (lf 16443220133) (lf 16443220133)) (node (lf 1135030266232520860) (lf 9002947946860493013028) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 115457138689183988937637950)) (node (node (lf 86322065875085) (lf 100065222246416) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953559197) (lf 936853736860024868) (lf 12953559197) (lf 12953559197)) (node (lf 16577798375) (lf 9003074068540780544074) (lf 16577798375) (lf 16577798375)) (lf 3309861))) (node (node (node (lf 10000343173) (lf 3309929) (lf 10000343173) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 8855301932278463594524) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62128917192721) (lf 9003001974662858768392) (lf 62128917192721) (lf 62128917192721)) (lf 141303419347153)) (node (node (lf 85771370446980) (lf 878301993364799516) (lf 85771370446980) (lf 85771370446980)) (node (lf 8781505959233624260750) (lf 116559910174766) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123159665344664) (lf 8117414150532183326740) (lf 123159665344664) (lf 123159665344664)) (lf 2040055)) (node (node (lf 12282175639) (lf 16644595832) (lf 12282175639) (lf 12282175639)) (node (lf 1499305) (lf 108864469721158) (lf 1499305) (lf 1499305)) (node (lf 843877) (lf 7674692304856976687146) (lf 843877) (lf 843877)) (lf 8658067521)) (node (node (lf 221207) (lf 6715317487938654404632) (lf 221207) (lf 221207)) (node (lf 12953559201) (lf 1062954526829281322) (lf 12953559201) (lf 12953559201)) (lf 136905372803303) (lf 3359031))) (node (node (node (lf 10134560903) (lf 3219847) (lf 10134560903) (lf 10134560903)) (node (lf 11342766217) (lf 8264925063722461151272) (lf 11342766217) (lf 11342766217)) (node (lf 133605092925651) (lf 8117306059743079727116) (lf 133605092925651) (lf 133605092925651)) (lf 16577896691)) (node (node (lf 2214731785) (lf 864783498371137576) (lf 2214731785) (lf 2214731785)) (node (lf 7583834153) (lf 1080963973643862070) (lf 7583834153) (lf 7583834153)) (node (lf 1126020317460381850) (lf 8560036937906308562980) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 16980599019)) (node (node (lf 10268876937) (lf 1008926176385433690) (lf 10268876937) (lf 10268876937)) (node (lf 1116998272919339160) (lf 860268902083624972) (lf 1116998272919339160) (lf 1116998272919339160)) (node (lf 1925283) (lf 7748515319844572790844) (lf 1925283) (lf 1925283)) (lf 3162371)) (node (node (lf 2214830097) (lf 6862972505321892069400) (lf 2214830097) (lf 2214830097)) (node (lf 11953940565910645915652) (lf 1044940129527726140) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16846266603) (lf 3547567)))) (node (node (node (node (lf 90119) (lf 3162451) (lf 90119) (lf 90119)) (node (lf 352291) (lf 9150666008041444212760) (lf 352291) (lf 352291)) (node (lf 44535388921869) (lf 1098993770618060882) (lf 44535388921869) (lf 44535388921869)) (lf 138554573168874)) (node (node (lf 684626317392527492) (lf 878294295977984016) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 352269) (lf 9298023796645367906344) (lf 352269) (lf 352269)) (node (lf 14295916693) (lf 8707709956493916209164) (lf 14295916693) (lf 14295916693)) (lf 16712114389)) (node (node (lf 3422740499) (lf 1080971124630487086) (lf 3422740499) (lf 3422740499)) (node (lf 12685041829) (lf 1080969471202000960) (lf 12685041829) (lf 12685041829)) (node (lf 68725718491165) (lf 8560136017098110894116) (lf 68725718491165) (lf 68725718491165)) (lf 141304224653533)) (node (node (lf 14698373275) (lf 8855193839290336739344) (lf 14698373275) (lf 14698373275)) (node (lf 8389107771) (lf 1044940126843371540) (lf 8389107771) (lf 8389107771)) (node (lf 15906676933) (lf 7674755369545411149892) (lf 15906676933) (lf 15906676933)) (lf 3490077))) (node (node (node (lf 1089541) (lf 3440993) (lf 1089541) (lf 1089541)) (node (lf 56628540203047) (lf 8264925057125391384604) (lf 56628540203047) (lf 56628540203047)) (node (lf 100344827939109294114897932) (lf 8560027915313891016712) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1974385)) (node (node (lf 13624500363) (lf 878297595049787416) (lf 13624500363) (lf 13624500363)) (node (lf 7315365901) (lf 9298239969427482083368) (lf 7315365901) (lf 7315365901)) (node (lf 16577650887) (lf 8707908114877520871436) (lf 16577650887) (lf 16577650887)) (lf 16577650871)) (node (node (lf 10182981046450943836164) (lf 1116999922454822970) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 30239992635415) (lf 1080987063388209228) (lf 30239992635415) (lf 30239992635415)) (node (lf 778331) (lf 9003056033251550101540) (lf 778331) (lf 778331)) (lf 2105535)) (node (node (lf 103914654638221) (lf 8855301925681393827856) (lf 103914654638221) (lf 103914654638221)) (node (lf 1135012671898730652) (lf 1062954526426628132) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16577781959) (lf 8707908158857985982556) (lf 16577781959) (lf 16577781959)) (lf 3309863))) (node (node (node (lf 11074117765) (lf 3482023) (lf 11074117765) (lf 11074117765)) (node (lf 57727112241189) (lf 131951865233436) (lf 57727112241189) (lf 57727112241189)) (node (lf 16175079633) (lf 8117234002149041668108) (lf 16175079633) (lf 16175079633)) (lf 1085498367919587536)) (node (node (lf 3154239499) (lf 107212853313564) (lf 3154239499) (lf 3154239499)) (node (lf 925743) (lf 138550143057966) (lf 925743) (lf 925743)) (node (lf 136354475966616) (lf 7748515297854340235284) (lf 136354475966616) (lf 136354475966616)) (lf 17249018089)) (node (node (lf 12282159239) (lf 119859854393420) (lf 12282159239) (lf 12282159239)) (node (lf 12953510041) (lf 860264503768612872) (lf 12953510041) (lf 12953510041)) (node (lf 942183) (lf 8707800044979138199594) (lf 942183) (lf 942183)) (lf 8657969249)) (node (node (lf 1319063) (lf 8855139800492854706200) (lf 1319063) (lf 1319063)) (node (lf 565315) (lf 891817741525762098) (lf 565315) (lf 565315)) (lf 1117024664621465828) (lf 3522871))) (node (node (node (lf 11208417415) (lf 3441021) (lf 11208417415) (lf 11208417415)) (node (lf 128104447385737) (lf 100066832859176) (lf 128104447385737) (lf 128104447385737)) (node (lf 8043744303020015894674) (lf 6272640659568023879692) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16577880275)) (node (node (lf 114908697059469) (lf 1008898681950502947) (lf 114908697059469) (lf 114908697059469)) (node (lf 63225878470707) (lf 7822284280641524072506) (lf 63225878470707) (lf 63225878470707)) (node (lf 68725987057755) (lf 7305676355290286866468) (lf 68725987057755) (lf 68725987057755)) (lf 16846315707)) (node (node (lf 10805780617) (lf 1080987068958376032) (lf 10805780617) (lf 10805780617)) (node (lf 103916399648939) (lf 860285394758287372) (lf 103916399648939) (lf 103916399648939)) (node (lf 1876069) (lf 9002893916859104002108) (lf 1876069) (lf 1876069)) (lf 3293443)) (node (node (lf 4362346521) (lf 7895990173451506008088) (lf 4362346521) (lf 4362346521)) (node (lf 116561454579844) (lf 1098983325056270396) (lf 116561454579844) (lf 116561454579844)) (lf 16846250187) (lf 3260741)))) (node (node (node (node (lf 1138821) (lf 3342675) (lf 1138821) (lf 1138821)) (node (lf 1400995) (lf 6862945485923151052828) (lf 1400995) (lf 1400995)) (node (lf 59929625469003) (lf 1062977068226936936) (lf 59929625469003) (lf 59929625469003)) (lf 7584211051)) (node (node (lf 756688309946753156) (lf 864780748316999696) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 7315218469) (lf 136350717116456) (lf 7315218469) (lf 7315218469)) (node (lf 14832803989) (lf 8117450174931155845132) (lf 14832803989) (lf 14832803989)) (lf 2023543)) (node (node (lf 12013707411) (lf 954870335600754742) (lf 12013707411) (lf 12013707411)) (node (lf 16443138197) (lf 9298276011418640646208) (lf 16443138197) (lf 16443138197)) (node (lf 121510733455517) (lf 7748515306650433257508) (lf 121510733455517) (lf 121510733455517)) (lf 139104664395965)) (node (node (lf 51129237069837) (lf 7084333429808762830864) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723839311901) (lf 860280998322323492) (lf 68723839311901) (lf 68723839311901)) (node (lf 15369543845) (lf 8707854102468317904964) (lf 15369543845) (lf 15369543845)) (lf 3440927))) (node (node (node (lf 4630585349) (lf 3539297) (lf 4630585349) (lf 4630585349)) (node (lf 100617059377319) (lf 819740899189112860) (lf 100617059377319) (lf 100617059377319)) (node (lf 130855844004038) (lf 8707610875103090622472) (lf 130855844004038) (lf 130855844004038)) (lf 7584194641)) (node (node (lf 5167620109) (lf 107212584878104) (lf 5167620109) (lf 5167620109)) (node (lf 3154436111) (lf 105564793733166) (lf 3154436111) (lf 3154436111)) (node (lf 15101255893) (lf 7231862348601457147924) (lf 15101255893) (lf 15101255893)) (lf 70926621122665)) (node (node (lf 7822122132367603810436) (lf 1080971125838446656) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11437512784544503480342) (lf 1135043453861691468) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12986944728738600452128) (lf 7231970444888118886438) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 2023663)) (node (node (lf 121506572181645) (lf 123154966773776) (lf 121506572181645) (lf 121506572181645)) (node (lf 516151) (lf 1062954526560845862) (lf 516151) (lf 516151)) (lf 1908841) (lf 3506477))) (node (node (node (lf 7231862348606289805445) (lf 3309941) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 2751766537) (lf 9150593952646429409308) (lf 2751766537) (lf 2751766537)) (node (lf 131956429430928) (lf 6272631652368769122316) (lf 131956429430928) (lf 131956429430928)) (lf 1990771)) (node (node (lf 1187983) (lf 1008913529384468508) (lf 1187983) (lf 1187983)) (node (lf 7583686673) (lf 837769591349788726) (lf 7583686673) (lf 7583686673)) (node (lf 104576584825608357357895706) (lf 8707773011286746021908) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2056315)) (node (node (lf 1253401) (lf 963886881576763476) (lf 1253401) (lf 1253401)) (node (lf 1581209) (lf 860285394489851912) (lf 1581209) (lf 1581209)) (node (lf 1990885) (lf 8560136024794692288562) (lf 1990885) (lf 1990885)) (lf 17249050849)) (node (node (lf 1269903) (lf 7084306412609045069848) (lf 1269903) (lf 1269903)) (node (lf 1614019) (lf 990896933328093234) (lf 1614019) (lf 1614019)) (lf 1117024664621465768) (lf 3522875))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (node (lf 3959808043) (lf 7084387486198430908456) (lf 3959808043) (lf 3959808043)) (node (lf 51132995625029) (lf 6936741460621285212172) (lf 51132995625029) (lf 51132995625029)) (lf 16309182643)) (node (node (lf 114909770817677) (lf 1080971124227833896) (lf 114909770817677) (lf 114909770817677)) (node (lf 11289920813158002606098) (lf 8265096210403906191418) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 51133398294557) (lf 8707628904894762926116) (lf 51133398294557) (lf 51133398294557)) (lf 9298289549712696230074)) (node (node (lf 3959660571) (lf 1135043458626453624) (lf 3959660571) (lf 3959660571)) (node (lf 138001260109995) (lf 945860934504169484) (lf 138001260109995) (lf 138001260109995)) (node (lf 7047258149) (lf 8707773033276978577468) (lf 7047258149) (lf 7047258149)) (lf 3326217)) (node (node (lf 10805813401) (lf 9297942723055982067736) (lf 10805813401) (lf 10805813401)) (node (lf 1468229559387742274) (lf 1044942878508122180) (lf 1468229559387742274) (lf 1468229559387742274)) (lf 1941613) (lf 3211591)))) (node (node (node (node (lf 1138823) (lf 3490135) (lf 1138823) (lf 1138823)) (node (lf 11342749829) (lf 7822176177757792567324) (lf 11342749829) (lf 11342749829)) (node (lf 59928820162629) (lf 6051162634893771505672) (lf 59928820162629) (lf 59928820162629)) (lf 16175194343)) (node (node (lf 80396297311661228071944203) (lf 963877532305375248) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 303117) (lf 1116985074618302504) (lf 303117) (lf 303117)) (node (lf 121510330671253) (lf 7674755338759085572108) (lf 121510330671253) (lf 121510330671253)) (lf 8121147447)) (node (node (lf 12013756563) (lf 1135014320695902262) (lf 12013756563) (lf 12013756563)) (node (lf 1351829) (lf 131956428636256) (lf 1351829) (lf 1351829)) (node (lf 139103322218653) (lf 8707755005684329529380) (lf 139103322218653) (lf 139103322218653)) (lf 9445872513900345000124)) (node (node (lf 85837127663781805736280084) (lf 8264925050528321617936) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 139101174472891) (lf 846766896274964516) (lf 139101174472891) (lf 139101174472891)) (node (lf 7047274567) (lf 9003002008747719229510) (lf 7047274567) (lf 7047274567)) (lf 3178789))) (node (node (node (lf 2483200005) (lf 3309923) (lf 2483200005) (lf 2483200005)) (node (lf 6715398561535624495238) (lf 7822257242551085383708) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 130855441318030) (lf 7231970428395444469768) (lf 130855441318030) (lf 130855441318030)) (lf 132507192107217)) (node (node (lf 702640716170477700) (lf 1135014318682636312) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 855780147877691534) (lf 8855301942174068244526) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15101255833) (lf 8707601874500905631764) (lf 15101255833) (lf 15101255833)) (lf 1693423836756607080)) (node (node (lf 5838675991) (lf 14362894422) (lf 5838675991) (lf 5838675991)) (node (lf 100617327796375) (lf 9298276037806919712880) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101305041) (lf 9003001991155533185062) (lf 15101305041) (lf 15101305041)) (lf 2105473)) (node (node (lf 8117414157133615939732) (lf 1080943082922934288) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1564855) (lf 891817740988891178) (lf 1564855) (lf 1564855)) (lf 13282160193960349040680) (lf 3309873))) (node (node (node (lf 2617319431) (lf 3424633) (lf 2617319431) (lf 2617319431)) (node (lf 10920940888539839889416) (lf 95668786282536) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 102158438020456222141603906) (lf 7305649320498383061004) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 7986896979)) (node (node (lf 1433743) (lf 878297596123529256) (lf 1433743) (lf 1433743)) (node (lf 532497) (lf 7822284278442500816950) (lf 532497) (lf 532497)) (node (lf 1126020867820241098) (lf 8707854076080038838292) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 8389615675)) (node (node (lf 84122774184073) (lf 981902379597906006) (lf 84122774184073) (lf 84122774184073)) (node (lf 2039961) (lf 945860934235734024) (lf 2039961) (lf 2039961)) (node (lf 1990887) (lf 9003001997752602951730) (lf 1990887) (lf 1990887)) (lf 17248952545)) (node (node (lf 1564815) (lf 8855193843688383250456) (lf 1564815) (lf 1564815)) (node (lf 1613893) (lf 882810542942093372) (lf 1613893) (lf 1613893)) (lf 7315742763) (lf 3440961))) (node (node (node (lf 9740061028098951421958) (lf 3539327) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 129205167055019) (lf 8855274917277769089064) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327135158293) (lf 8560090967907697573900) (lf 64327135158293) (lf 64327135158293)) (lf 66528306159701)) (node (node (lf 936836693155233932) (lf 11678277678) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 16308986035) (lf 8855446063959214129210) (lf 16308986035) (lf 16308986035)) (node (lf 68725987057749) (lf 8560090981101837107236) (lf 68725987057749) (lf 68725987057749)) (lf 68727329235005)) (node (node (lf 10537361555) (lf 83572547584016) (lf 10537361555) (lf 10537361555)) (node (lf 9224227824150620029082) (lf 860280997248581652) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7852564549) (lf 8560235109484052758588) (lf 7852564549) (lf 7852564549)) (lf 3178773)) (node (node (lf 10805780625) (lf 8265006119719660945432) (lf 10805780625) (lf 10805780625)) (node (lf 58829979623499) (lf 945864786217418822) (lf 58829979623499) (lf 58829979623499)) (lf 8389533805) (lf 3162443))))) (node (node (node (node (node (lf 90117) (lf 3211601) (lf 90117) (lf 90117)) (node (lf 8265006124671490523280) (lf 1134990677303197720) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1053962173196812426) (lf 990907379560972370) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 1135039063399416036)) (node (node (lf 92918464454789) (lf 734172510832263184) (lf 92918464454789) (lf 92918464454789)) (node (lf 8633913991695749628042) (lf 8265006128515753967656) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14832804051) (lf 7748479264659274694668) (lf 14832804051) (lf 14832804051)) (lf 13724936101522781798484)) (node (node (lf 1812111379) (lf 963877534318641198) (lf 1812111379) (lf 1812111379)) (node (lf 1466533) (lf 131954281152576) (lf 1466533) (lf 1466533)) (node (lf 68725718556749) (lf 7674692301558441803812) (lf 68725718556749) (lf 68725718556749)) (lf 139105067245805)) (node (node (lf 14698111123) (lf 6420223621556246741008) (lf 14698111123) (lf 14698111123)) (node (lf 35738222026781) (lf 909832138022010900) (lf 35738222026781) (lf 35738222026781)) (node (lf 15638241477) (lf 8707908141265799938108) (lf 15638241477) (lf 15638241477)) (lf 3424537))) (node (node (node (lf 1597579) (lf 3318163) (lf 1597579) (lf 1597579)) (node (lf 30239321546759) (lf 9297915703657241051164) (lf 30239321546759) (lf 30239321546759)) (node (lf 59928551661581) (lf 6125057697579801018376) (lf 59928551661581) (lf 59928551661581)) (lf 1958119)) (node (node (lf 11476787339) (lf 756688302966595608) (lf 11476787339) (lf 11476787339)) (node (lf 4093943821) (lf 9150593959243499175976) (lf 4093943821) (lf 4093943821)) (node (lf 14430134471) (lf 8707809035685718540300) (lf 14430134471) (lf 14430134471)) (lf 16577880279)) (node (node (lf 15944596496403) (lf 981891933633462330) (lf 15944596496403) (lf 15944596496403)) (node (lf 16443220117) (lf 138555109113976) (lf 16443220117) (lf 16443220117)) (node (lf 1135028616763703452) (lf 8707809048879858073636) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 2105595)) (node (node (lf 103914386186381) (lf 8264961079325340647440) (lf 103914386186381) (lf 103914386186381)) (node (lf 16980123837) (lf 945860936114782244) (lf 16980123837) (lf 16980123837)) (node (lf 15638257863) (lf 9003074071839315427408) (lf 15638257863) (lf 15638257863)) (lf 3326245))) (node (node (node (lf 11074084997) (lf 3342697) (lf 11074084997) (lf 11074084997)) (node (lf 1384489) (lf 9150449837458353291292) (lf 1384489) (lf 1384489)) (node (lf 1513271052884082704) (lf 8707908112678497615880) (lf 1513271052884082704) (lf 1513271052884082704)) (lf 141303419314385)) (node (node (lf 85771571798148) (lf 878304192388087836) (lf 85771571798148) (lf 85771571798148)) (node (lf 385065) (lf 123156980039726) (lf 385065) (lf 385065)) (node (lf 1117015867253227672) (lf 8560136008302017871892) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 141303956283625)) (node (node (lf 14429659287) (lf 16913031292) (lf 14429659287) (lf 14429659287)) (node (lf 1499289) (lf 115461539487826) (lf 1499289) (lf 1499289)) (node (lf 942181) (lf 8560136020396645777450) (lf 942181) (lf 942181)) (lf 8658034801)) (node (node (lf 516119) (lf 7084252369413516525592) (lf 516119) (lf 516119)) (node (lf 17248559293) (lf 1098983323848310826) (lf 17248559293) (lf 17248559293)) (lf 132506789404841) (lf 3408183))) (node (node (node (lf 11208302727) (lf 3375485) (lf 11208302727) (lf 11208302727)) (node (lf 15637749927) (lf 8855220874082240544808) (lf 15637749927) (lf 15637749927)) (node (lf 118211795902611) (lf 8560027917512914272268) (lf 118211795902611) (lf 118211795902611)) (lf 16846332147)) (node (node (lf 5435957257) (lf 878307491728326696) (lf 5435957257) (lf 5435957257)) (node (lf 7583834129) (lf 8855446061760190873654) (lf 7583834129) (lf 7583834129)) (node (lf 1810525) (lf 8707610890496253411364) (lf 1810525) (lf 1810525)) (lf 16980599003)) (node (node (lf 10268876937) (lf 1080983770423492698) (lf 10268876937) (lf 10268876937)) (node (lf 1531963) (lf 860277698176778252) (lf 1531963) (lf 1531963)) (node (lf 1990851) (lf 8117450201319434911804) (lf 1990851) (lf 1990851)) (lf 3187075)) (node (node (lf 4362346525) (lf 7084333434206809341976) (lf 4362346525) (lf 4362346525)) (node (lf 97926681115943859833552900) (lf 1062952873400721468) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15906726091) (lf 3178821)))) (node (node (node (node (lf 155655) (lf 3227987) (lf 155655) (lf 155655)) (node (lf 417827) (lf 9298239960631389061144) (lf 417827) (lf 417827)) (node (lf 51132458688581) (lf 1044956072647655516) (lf 51132458688581) (lf 51132458688581)) (lf 138554371817700)) (node (node (lf 756683911430455428) (lf 878297594512916496) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 892971) (lf 11274911784) (lf 892971) (lf 892971)) (node (lf 134705007206611) (lf 9002857861673805905932) (lf 134705007206611) (lf 134705007206611)) (lf 16980549861)) (node (node (lf 5570453523) (lf 878304194132918326) (lf 5570453523) (lf 5570453523)) (node (lf 12685041813) (lf 1135012667535753280) (lf 12685041813) (lf 12685041813)) (node (lf 139103322218715) (lf 8707709969688055742500) (lf 139103322218715) (lf 139103322218715)) (lf 141304224653501)) (node (node (lf 8043618171440365453450) (lf 9150341744470226436112) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860061) (lf 1062954525352886292) (lf 68723570860061) (lf 68723570860061)) (node (lf 15906676901) (lf 8117477227315245695044) (lf 15906676901) (lf 15906676901)) (lf 3522845))) (node (node (node (lf 872488965) (lf 3473761) (lf 872488965) (lf 872488965)) (node (lf 88858040197222780681601030) (lf 8855220867485170778140) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027415751) (lf 8707601867903835865096) (lf 14027415751) (lf 14027415751)) (lf 62129856946281)) (node (node (lf 1155085) (lf 878304192119652376) (lf 1155085) (lf 1155085)) (node (lf 11068532865973654683660) (lf 7822239238048180518958) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 14430036119) (lf 9003056020057410568204) (lf 14430036119) (lf 14430036119)) (lf 9150697582724241866934)) (node (node (lf 10182981046451145187332) (lf 1135014320964337722) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 65424633258023) (lf 1117015860944044108) (lf 65424633258023) (lf 65424633258023)) (node (lf 778327) (lf 9003074047650059616292) (lf 778327) (lf 778327)) (lf 2056439)) (node (node (lf 121506840682637) (lf 9150449830861283524624) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564735) (lf 1098983323445657636) (lf 1564735) (lf 1564735)) (node (lf 16577781927) (lf 9003074078436385194076) (lf 16577781927) (lf 16577781927)) (lf 3506473))) (node (node (node (lf 13221601413) (lf 3178869) (lf 13221601413) (lf 13221601413)) (node (lf 2751782921) (lf 138548935098396) (lf 2751782921) (lf 2751782921)) (node (lf 15101206673) (lf 8559955859918876213260) (lf 15101206673) (lf 15101206673)) (lf 1153054011731837136)) (node (node (lf 9731956875) (lf 954870333855924252) (lf 9731956875) (lf 9731956875)) (node (lf 4362461225) (lf 1080959575597350958) (lf 4362461225) (lf 4362461225)) (node (lf 1794139) (lf 8117450179329202356244) (lf 1794139) (lf 1794139)) (lf 17249018089)) (node (node (lf 14429642887) (lf 123158389325900) (lf 14429642887) (lf 14429642887)) (node (lf 16711688375) (lf 860268901815189512) (lf 16711688375) (lf 16711688375)) (node (lf 106994141370981130044981282) (lf 8707854088174666743850) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 8657838145)) (node (node (lf 1319055) (lf 9297861658262689251352) (lf 1319055) (lf 1319055)) (node (lf 581699) (lf 909832140035276850) (lf 581699) (lf 581699)) (lf 9150666052579048063144) (lf 3359035))) (node (node (node (lf 13355901063) (lf 3506557) (lf 13355901063) (lf 13355901063)) (node (lf 15637749897) (lf 819747496258879528) (lf 15637749897) (lf 15637749897)) (node (lf 8929188018558074372242) (lf 6936723446222775697420) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16577880243)) (node (node (lf 114908697059465) (lf 1008898681950724136) (lf 114908697059465) (lf 114908697059465)) (node (lf 63225610002451) (lf 9298023806540972556346) (lf 63225610002451) (lf 63225610002451)) (node (lf 53332555816989) (lf 7674611236765148987428) (lf 53332555816989) (lf 53332555816989)) (lf 16846250203)) (node (node (lf 1253513) (lf 1117015865977405536) (lf 1253513) (lf 1253513)) (node (lf 103916399583387) (lf 860290892316508172) (lf 103916399583387) (lf 103916399583387)) (node (lf 7315726437) (lf 8707755018878469062716) (lf 7315726437) (lf 7315726437)) (lf 3178761)) (node (node (lf 6509830169) (lf 8264925054926368129048) (lf 6509830169) (lf 6509830169)) (node (lf 125357547602052) (lf 891820491177246788) (lf 125357547602052) (lf 125357547602052)) (lf 16846250155) (lf 3293509)))) (node (node (node (node (lf 1204357) (lf 3359063) (lf 1204357) (lf 1204357)) (node (lf 1466531) (lf 7084306414808068325404) (lf 1466531) (lf 1466531)) (node (lf 51132458688525) (lf 1099005865245966440) (lf 51132458688525) (lf 51132458688525)) (lf 7584210991)) (node (node (lf 1138699) (lf 13087408144) (lf 1138699) (lf 1138699)) (node (lf 4093992973) (lf 138549740404776) (lf 4093992973) (lf 4093992973)) (node (lf 14295802005) (lf 8560172032700990390284) (lf 14295802005) (lf 14295802005)) (lf 8121147507)) (node (node (lf 14161191059) (lf 963877534855512118) (lf 14161191059) (lf 14161191059)) (node (lf 1548453) (lf 16107044940) (lf 1548453) (lf 1548453)) (node (lf 139103053766813) (lf 8560172045895129923620) (lf 139103053766813) (lf 139103053766813)) (lf 139104127525053)) (node (node (lf 33537319477269) (lf 95667175669776) (lf 33537319477269) (lf 33537319477269)) (node (lf 8389107741) (lf 860285396368900132) (lf 8389107741) (lf 8389107741)) (node (lf 9003074085041038983332) (lf 9003002007648207601732) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3473695))) (node (node (node (lf 1409392645) (lf 3162467) (lf 1409392645) (lf 1409392645)) (node (lf 96218610196615) (lf 8855256896282189807644) (lf 96218610196615) (lf 96218610196615)) (node (lf 114362766901390) (lf 6936741458422261956616) (lf 114362766901390) (lf 114362766901390)) (lf 7584161873)) (node (node (lf 81000833945388945089052676) (lf 954870333587488792) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 61026049777679) (lf 7822284274044454305838) (lf 61026049777679) (lf 61026049777679)) (node (lf 16711868629) (lf 7674584206371291693076) (lf 16711868629) (lf 16711868629)) (lf 13872528070710259515496)) (node (node (lf 1237015) (lf 1135012670153392192) (lf 1237015) (lf 1237015)) (node (lf 12282388647) (lf 9150666047623862812768) (lf 12282388647) (lf 12282388647)) (node (lf 12987084341976450695200) (lf 7674692302657953431590) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 2023615)) (node (node (lf 121508719730829) (lf 131951059927056) (lf 121508719730829) (lf 121508719730829)) (node (lf 516143) (lf 860285396771553322) (lf 516143) (lf 516143)) (lf 66528037642343) (lf 3178801))) (node (node (node (lf 1105927) (lf 3252619) (lf 1105927) (lf 1105927)) (node (lf 7046766629) (lf 9150666010240467468316) (lf 7046766629) (lf 7046766629)) (node (lf 1728595) (lf 6567779557548658819084) (lf 1728595) (lf 1728595)) (lf 7986913395)) (node (node (lf 11745222795) (lf 1080953531236483100) (lf 11745222795) (lf 11745222795)) (node (lf 532521) (lf 7822257256844736544822) (lf 532521) (lf 532521)) (node (lf 121510733439179) (lf 8117513229723985657876) (lf 121510733439179) (lf 121510733439179)) (lf 8389615731)) (node (node (lf 18143619751945) (lf 1008922877850550356) (lf 18143619751945) (lf 18143619751945)) (node (lf 2040001) (lf 860290892048072712) (lf 2040001) (lf 2040001)) (node (lf 1876163) (lf 8707709977384637136946) (lf 1876163) (lf 1876163)) (lf 17249050817)) (node (node (lf 1564827) (lf 92369177608216) (lf 1564827) (lf 1564827)) (node (lf 1630403) (lf 1044940128856637490) (lf 1630403) (lf 1630403)) (lf 1117024664621449384) (lf 3350935))) (node (node (node (lf 22541666230281) (lf 3408255) (lf 22541666230281) (lf 22541666230281)) (node (lf 3959775243) (lf 102265856147496) (lf 3959775243) (lf 3959775243)) (node (lf 64327672045651) (lf 7231889365801174908940) (lf 64327672045651) (lf 64327672045651)) (lf 9224480056519836713138)) (node (node (lf 114909770817673) (lf 878301994572759086) (lf 114909770817673) (lf 114909770817673)) (node (lf 11289920815357025861650) (lf 9150539925943575281722) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 68725718605901) (lf 6936777502612443775012) (lf 68725718605901) (lf 68725718605901)) (lf 2072701)) (node (node (lf 6107144219) (lf 6198790635077291409424) (lf 6107144219) (lf 6107144219)) (node (lf 138001260044443) (lf 1062954524816015372) (lf 138001260044443) (lf 138001260044443)) (node (lf 7852630117) (lf 8560226102284798001212) (lf 7852630117) (lf 7852630117)) (lf 3457291)) (node (node (lf 10805813393) (lf 9297978751853001097240) (lf 10805813393) (lf 10805813393)) (node (lf 1468229558381068294) (lf 1062957277017636932) (lf 1468229558381068294) (lf 1468229558381068294)) (lf 62129722712141) (lf 3260743)))) (node (node (node (node (lf 1204359) (lf 3359067) (lf 1204359) (lf 1204359)) (node (lf 15369314469) (lf 7895963154052764991516) (lf 15369314469) (lf 15369314469)) (node (lf 44535388872717) (lf 6272523563778688778248) (lf 44535388872717) (lf 44535388872717)) (lf 1974511)) (node (node (lf 9597722763) (lf 981891930814890000) (lf 9597722763) (lf 9597722763)) (node (lf 892965) (lf 1134999473396219944) (lf 892965) (lf 892965)) (node (lf 9003002017000365523092) (lf 8117477196528920117260) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 7986667575)) (node (node (lf 14161240211) (lf 864793393975787578) (lf 14161240211) (lf 14161240211)) (node (lf 2007205) (lf 136354475212896) (lf 2007205) (lf 2007205)) (node (lf 139103053717661) (lf 8707773020082839044132) (lf 139103053717661) (lf 139103053717661)) (lf 9445872513899808129212)) (node (node (lf 85837127663781805736280076) (lf 8855220860888101011472) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685107357) (lf 882810541331480612) (lf 12685107357) (lf 12685107357)) (node (lf 7047274535) (lf 8707800062571324244042) (lf 7047274535) (lf 7047274535)) (lf 3195173))) (node (node (node (lf 4630683653) (lf 3342691) (lf 4630683653) (lf 4630683653)) (node (lf 8486322024707362447522) (lf 9297996768450533867548) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1712209) (lf 8560136001704948105224) (lf 1712209) (lf 1712209)) (lf 132507192074449)) (node (node (lf 702640716170477700) (lf 756694358065217564) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1071961176664260774) (lf 9150449847353957941294) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16711868569) (lf 8117333085738890510356) (lf 16711868569) (lf 16711868569)) (lf 136905775554793)) (node (node (lf 5838921751) (lf 14631329882) (lf 5838921751) (lf 5838921751)) (node (lf 135801968418983) (lf 105012756471820) (lf 135801968418983) (lf 135801968418983)) (node (lf 17248821469) (lf 8707908129171172032550) (lf 17248821469) (lf 17248821469)) (lf 8658067577)) (node (node (lf 8117414157133615939724) (lf 9150593946049359642640) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564847) (lf 945860936517435434) (lf 1564847) (lf 1564847)) (lf 13282196222757368004648) (lf 3326257))) (node (node (node (lf 4764803079) (lf 3449251) (lf 4764803079) (lf 4764803079)) (node (lf 11342766245) (lf 783718699239850024) (lf 11342766245) (lf 11342766245)) (node (lf 102158438002440724053245970) (lf 7453223273088327909388) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 7986896947)) (node (node (lf 1187857) (lf 819747494782369827) (lf 1187857) (lf 1187857)) (node (lf 925761) (lf 123157516910646) (lf 925761) (lf 925761)) (node (lf 990912328639266970) (lf 9003001981259928535060) (lf 990912328639266970) (lf 990912328639266970)) (lf 8255266907)) (node (node (lf 10268893321) (lf 1008923977362178134) (lf 10268893321) (lf 10268893321)) (node (lf 12953395353) (lf 990896930509520904) (lf 12953395353) (lf 12953395353)) (node (lf 1892547) (lf 7305793462074738245692) (lf 1892547) (lf 1892547)) (lf 17248952513)) (node (node (lf 855771900466610318) (lf 9150341748868272947224) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 55531042086981) (lf 891817742196850748) (lf 55531042086981) (lf 55531042086981)) (lf 8255266859) (lf 3473729))) (node (node (node (lf 9740061028098951421956) (lf 107212852977692) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 837765199679471754) (lf 9150422822457658785832) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 64327672045637) (lf 8707664920497642422284) (lf 64327672045637) (lf 64327672045637)) (lf 68727597867109)) (node (node (lf 936836693155233928) (lf 13087653934) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 102816619585683) (lf 9150666026733141884986) (lf 102816619585683) (lf 102816619585683)) (node (lf 53332555767837) (lf 8707664933691781955620) (lf 53332555767837) (lf 53332555767837)) (lf 114852675792889672658419804)) (node (node (lf 10537361547) (lf 8264825971336519286800) (lf 10537361547) (lf 10537361547)) (node (lf 9224227824150619963546) (lf 860285395295158292) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852564517) (lf 8707809062073997606972) (lf 7852564517) (lf 7852564517)) (lf 3277077)) (node (node (lf 12953329817) (lf 123155503644696) (lf 12953329817) (lf 12953329817)) (node (lf 58829040082955) (lf 990900782491205702) (lf 58829040082955) (lf 58829040082955)) (lf 7584194637) (lf 3195211))))) (node (node (node (node (node (lf 286725) (lf 3244369) (lf 286725) (lf 286725)) (node (lf 303139) (lf 8855419023669752184856) (lf 303139) (lf 303139)) (node (lf 44535388921925) (lf 1044950575089516626) (lf 44535388921925) (lf 44535388921925)) (lf 1135039063399416036)) (node (node (lf 92919001391241) (lf 878287698908119056) (lf 92919001391241) (lf 92919001391241)) (node (lf 352293) (lf 8855301938875533361192) (lf 352293) (lf 352293)) (node (lf 14295916741) (lf 8117414146134136815628) (lf 14295916741) (lf 14295916741)) (lf 16980549875)) (node (node (lf 3422724115) (lf 981891932828155950) (lf 3422724115) (lf 3422724115)) (node (lf 1466517) (lf 136352327729216) (lf 1466517) (lf 1466517)) (node (lf 51132995575837) (lf 7748479277853414228004) (lf 51132995575837) (lf 51132995575837)) (lf 139105067180253)) (node (node (lf 12550627467) (lf 7084306408210998558736) (lf 12550627467) (lf 12550627467)) (node (lf 68723839311931) (lf 945860935041040404) (lf 68723839311931) (lf 68723839311931)) (node (lf 15638241445) (lf 9003056046445689634876) (lf 15638241445) (lf 15638241445)) (lf 3490073))) (node (node (node (lf 1597587) (lf 3375457) (lf 1597587) (lf 1597587)) (node (lf 56628540153895) (lf 6715398554930970476572) (lf 56628540153895) (lf 56628540153895)) (node (lf 59929625468941) (lf 6272631650169745866760) (lf 59929625468941) (lf 59929625468941)) (lf 16040911023)) (node (node (lf 11476885643) (lf 756688304778575896) (lf 11476885643) (lf 11476885643)) (node (lf 7315365925) (lf 9298167911833444024360) (lf 7315365925) (lf 7315365925)) (node (lf 16577650899) (lf 8707854071681992327180) (lf 16577650899) (lf 16577650899)) (lf 16577880247)) (node (node (lf 46731190542357) (lf 1008913531397734458) (lf 46731190542357) (lf 46731190542357)) (node (lf 1098981675118133396) (lf 1008926169741606988) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1135030266232471708) (lf 8707854084876131860516) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 2105591)) (node (node (lf 121506572230797) (lf 105562780467216) (lf 121506572230797) (lf 121506572230797)) (node (lf 139101174472861) (lf 990896932388569124) (lf 139101174472861) (lf 139101174472861)) (node (lf 15638257831) (lf 8707854110164899299410) (lf 15638257831) (lf 15638257831)) (lf 3162407))) (node (node (node (lf 13221568645) (lf 3285391) (lf 13221568645) (lf 13221568645)) (node (lf 2751782949) (lf 119857237147676) (lf 2751782949) (lf 2751782949)) (node (lf 1513271053890756624) (lf 6051198665889813790732) (lf 1513271053890756624) (lf 1513271053890756624)) (lf 9445818464107210014928)) (node (node (lf 1171471) (lf 864780749122306076) (lf 1171471) (lf 1171471)) (node (lf 532527) (lf 131953073193006) (lf 532527) (lf 532527)) (node (lf 136353804877976) (lf 8707709960891962720276) (lf 136353804877976) (lf 136353804877976)) (lf 16712114409)) (node (node (lf 12282159251) (lf 116561319460940) (lf 12282159251) (lf 12282159251)) (node (lf 2039991) (lf 120959097626716) (lf 2039991) (lf 2039991)) (node (lf 827459) (lf 8707709972986590625834) (lf 827459) (lf 827459)) (lf 8658034785)) (node (node (lf 86441664369572614215221262) (lf 702645109854011416) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1153027620231151776) (lf 860290894866645042) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 132506789388457) (lf 3424567))) (node (node (node (lf 13355786375) (lf 3391869) (lf 13355786375) (lf 13355786375)) (node (lf 128104447402121) (lf 9150368779262130241576) (lf 128104447402121) (lf 128104447402121)) (node (lf 133604958691475) (lf 8707601870102859120652) (lf 133604958691475) (lf 133604958691475)) (lf 16443662547)) (node (node (lf 82209907356971112272592904) (lf 13087604776) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 11216124835161132302352) (lf 9298167919530025418806) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 53332555817045) (lf 6936741473815424745508) (lf 53332555817045) (lf 53332555817045)) (lf 16980598971)) (node (node (lf 1253525) (lf 1117012567442522202) (lf 1253525) (lf 1253525)) (node (lf 33539064487979) (lf 860278797688422412) (lf 33539064487979) (lf 33539064487979)) (node (lf 1597603) (lf 8560172059089269456956) (lf 1597603) (lf 1597603)) (lf 3219847)) (node (node (lf 6509830173) (lf 95667712540696) (lf 6509830173) (lf 6509830173)) (node (lf 125908377182341) (lf 1062954528037240892) (lf 125908377182341) (lf 125908377182341)) (lf 15906726059) (lf 3195205)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277139) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351843) (lf 6420223628153316507676) (lf 1351843) (lf 1351843)) (node (lf 59928551710789) (lf 1062970471157170268) (lf 59928551710789) (lf 59928551710789)) (lf 138554573168868)) (node (node (lf 756688309476966532) (lf 878301992559493136) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 4093992997) (lf 123156577386536) (lf 4093992997) (lf 4093992997)) (node (lf 14832804037) (lf 7453367388276404027404) (lf 14832804037) (lf 14832804037)) (lf 16980549845)) (node (node (lf 10134659219) (lf 13087719478) (lf 10134659219) (lf 10134659219)) (node (lf 16443220147) (lf 8855446067257749012544) (lf 16443220147) (lf 16443220147)) (node (lf 123709890977949) (lf 9002857874867945439268) (lf 123709890977949) (lf 123709890977949)) (lf 139104664527069)) (node (node (lf 1286173) (lf 9297915697060171284496) (lf 1286173) (lf 1286173)) (node (lf 4362575901) (lf 1098983322371915796) (lf 4362575901) (lf 4362575901)) (node (lf 16443547845) (lf 8707773037675025088580) (lf 16443547845) (lf 16443547845)) (lf 3359007))) (node (node (node (lf 1409359877) (lf 3490145) (lf 1409359877) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 9297942725255005323292) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16040730827) (lf 6936723444023752441864) (lf 16040730827) (lf 16040730827)) (lf 7584211049)) (node (node (lf 42333143965709) (lf 13087473688) (lf 42333143965709) (lf 42333143965709)) (node (lf 1433647) (lf 8855256906177794457646) (lf 1433647) (lf 1433647)) (node (lf 16577650839) (lf 9003074034455920082956) (lf 16577650839) (lf 16577650839)) (lf 2039929)) (node (node (lf 14295441557) (lf 12886237248) (lf 14295441557) (lf 14295441557)) (node (lf 11437260579116744491030) (lf 1135030259721961548) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1843297) (lf 6936741474914936373286) (lf 1843297) (lf 1843297)) (lf 2056431)) (node (node (lf 121508719763613) (lf 9664299024) (lf 121508719763613) (lf 121508719763613)) (node (lf 532543) (lf 860280998456541222) (lf 532543) (lf 532543)) (lf 15503777959) (lf 3391789))) (node (node (node (lf 13221666949) (lf 3195253) (lf 13221666949) (lf 13221666949)) (node (lf 7046766631) (lf 1116978477548535836) (lf 7046766631) (lf 7046766631)) (node (lf 16174948497) (lf 8707529812508821061644) (lf 16174948497) (lf 16174948497)) (lf 1153054011731804368)) (node (node (lf 9731956871) (lf 963877533110681628) (lf 9731956871) (lf 9731956871)) (node (lf 7583686697) (lf 8855446057362144362542) (lf 7583686697) (lf 7583686697)) (node (lf 51133398278219) (lf 8707745989688981749780) (lf 51133398278219) (lf 51133398278219)) (lf 2105593)) (node (node (lf 14429905047) (lf 131954482479180) (lf 14429905047) (lf 14429905047)) (node (lf 16711606425) (lf 860277697908342792) (lf 16711606425) (lf 16711606425)) (node (lf 1892581) (lf 9003001993354556440618) (lf 1892581) (lf 1892581)) (lf 17249050873)) (node (node (lf 1564833) (lf 6420223625954293252120) (lf 1564833) (lf 1564833)) (node (lf 614467) (lf 936853737799548978) (lf 614467) (lf 614467)) (lf 1080992019110461608) (lf 3391803))) (node (node (node (lf 13356032135) (lf 3539325) (lf 13356032135) (lf 13356032135)) (node (lf 1044928033423917192) (lf 8264961092519480180776) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8929206032956583854226) (lf 8560036924712169029644) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 16846315731)) (node (node (lf 88520417976457) (lf 1008913530189774888) (lf 88520417976457) (lf 88520417976457)) (node (lf 63225878437907) (lf 1116994970222952506) (lf 63225878437907) (lf 63225878437907)) (node (lf 51133398294605) (lf 8117333094534983532580) (lf 51133398294605) (lf 51133398294605)) (lf 16846250171)) (node (node (lf 1269787) (lf 1135030264486920288) (lf 1269787) (lf 1269787)) (node (lf 138001394393259) (lf 882810539720867852) (lf 138001394393259) (lf 138001394393259)) (node (lf 7852597349) (lf 8117477222917199183932) (lf 7852597349) (lf 7852597349)) (lf 3211529)) (node (node (lf 6509830161) (lf 8855220865286147522584) (lf 6509830161) (lf 6509830161)) (node (lf 1026937276495052932) (lf 945863686705791044) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 15772246187) (lf 3342661)))) (node (node (node (node (lf 1335429) (lf 3408215) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 92369446043676) (lf 1351717) (lf 1351717)) (node (lf 59928551710733) (lf 1099008064269221996) (lf 59928551710733) (lf 59928551710733)) (lf 7449960495)) (node (node (lf 5033287691) (lf 107212048007184) (lf 5033287691) (lf 5033287691)) (node (lf 7315365931) (lf 1008898681950797864) (lf 7315365931) (lf 7315365931)) (node (lf 16443416725) (lf 8707745985290935238668) (lf 16443416725) (lf 16443416725)) (lf 8121147495)) (node (node (lf 12013723795) (lf 981891933365026870) (lf 12013723795) (lf 12013723795)) (node (lf 1548437) (lf 131955623329876) (lf 1548437) (lf 1548437)) (node (lf 139103322218709) (lf 8707745998485074772004) (lf 139103322218709) (lf 139103322218709)) (lf 9445872513900345131228)) (node (node (lf 51131384569877) (lf 783705505100316688) (lf 51131384569877) (lf 51131384569877)) (node (lf 12953559227) (lf 846766894127480868) (lf 12953559227) (lf 12953559227)) (node (lf 1892455) (lf 8707908145663846449220) (lf 1892455) (lf 1892455)) (lf 3490079))) (node (node (node (lf 2483134469) (lf 3195235) (lf 2483134469) (lf 2483134469)) (node (lf 127005338443943) (lf 7084387479601361141788) (lf 127005338443943) (lf 127005338443943)) (node (lf 130855844003982) (lf 8707628889501600137224) (lf 130855844003982) (lf 130855844003982)) (lf 111225898279995991999184976)) (node (node (lf 86321394720907) (lf 981891931351760920) (lf 86321394720907) (lf 86321394720907)) (node (lf 96218744414351) (lf 7896071250339426730030) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430150809) (lf 8117306064141126238228) (lf 14430150809) (lf 14430150809)) (lf 1693423836756623476)) (node (node (lf 1677910035) (lf 1597516) (lf 1677910035) (lf 1677910035)) (node (lf 12282290327) (lf 9298240000213807661152) (lf 12282290327) (lf 12282290327)) (node (lf 106390194929471084095471648) (lf 8707709970787567370278) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 1958079)) (node (node (lf 6936696433977169445004) (lf 136349106503696) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1581247) (lf 860290894329774122) (lf 1581247) (lf 1581247)) (lf 66528037642341) (lf 3211569))) (node (node (node (lf 1006706695) (lf 3375481) (lf 1006706695) (lf 1006706695)) (node (lf 57727112224777) (lf 6862972514117985091624) (lf 57727112224777) (lf 57727112224777)) (node (lf 50033618231379) (lf 6936714439023520940044) (lf 50033618231379) (lf 50033618231379)) (lf 7852679251)) (node (node (lf 11745222791) (lf 1116999920441557020) (lf 11745222791) (lf 11745222791)) (node (lf 335889) (lf 8855274924974350483510) (lf 335889) (lf 335889)) (node (lf 138003542139083) (lf 8707809040083765051412) (lf 138003542139083) (lf 138003542139083)) (lf 8389615723)) (node (node (lf 1261025489527685140) (lf 1080980471888609364) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1384601) (lf 882810539452432392) (lf 1384601) (lf 1384601)) (node (lf 1876131) (lf 8707746006181656166450) (lf 1876131) (lf 1876131)) (lf 17249018097)) (node (node (lf 1237135) (lf 756688305382555672) (lf 1237135) (lf 1237135)) (node (lf 1663171) (lf 1062954527366152242) (lf 1663171) (lf 1663171)) (lf 1925227) (lf 3375425))) (node (node (node (lf 9740061023700435124228) (lf 3441023) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7181131819) (lf 7822257249148155150376) (lf 7181131819) (lf 7181131819)) (node (lf 64327135158341) (lf 8560054939110678544396) (lf 64327135158341) (lf 64327135158341)) (lf 2007157)) (node (node (lf 720655664502898824) (lf 878304193596047406) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12550856883) (lf 9298113878533520130106) (lf 12550856883) (lf 12550856883)) (node (lf 51133398229021) (lf 7231925407792333471780) (lf 51133398229021) (lf 51133398229021)) (lf 68727329366109)) (node (node (lf 3959644171) (lf 6420151563962208682000) (lf 3959644171) (lf 3959644171)) (node (lf 7010609527555859234970) (lf 1098983321835044876) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7315693637) (lf 8707800054874742849596) (lf 7315693637) (lf 7315693637)) (lf 3326221)) (node (node (lf 12953329821) (lf 8855274908481676066840) (lf 12953329821) (lf 12953329821)) (node (lf 12027736550504384708614) (lf 1098986074036666436) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 68726792478797) (lf 3293511)))) (node (node (node (node (lf 1597575) (lf 3391835) (lf 1597575) (lf 1597575)) (node (lf 1026913085091496068) (lf 8264898035527627112476) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 59928820162573) (lf 6936606350433440595976) (lf 59928820162573) (lf 59928820162573)) (lf 16175194287)) (node (node (lf 10403029131) (lf 1008913528579162128) (lf 10403029131) (lf 10403029131)) (node (lf 499725) (lf 8265123222106065813544) (lf 499725) (lf 499725)) (node (lf 1761367) (lf 8707773006888699510796) (lf 1761367) (lf 1761367)) (lf 16712130803)) (node (node (lf 14161436819) (lf 13087752250) (lf 14161436819) (lf 14161436819)) (node (lf 2007189) (lf 138553498501216) (lf 2007189) (lf 2007189)) (node (lf 1135030266232520916) (lf 8560226089090658467876) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 1007735)) (node (node (lf 85837127663780156267462668) (lf 9150368766067990708240) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 16980091067) (lf 891817740586237988) (lf 16980091067) (lf 16980091067)) (node (lf 6912794663) (lf 8707854105766852788298) (lf 6912794663) (lf 6912794663)) (lf 3227941))) (node (node (node (lf 4630814725) (lf 3178857) (lf 4630814725) (lf 4630814725)) (node (lf 8486285992611741450374) (lf 105563585773596) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 62128917192781) (lf 8707709954294892953608) (lf 62128917192781) (lf 62128917192781)) (lf 141303419347177)) (node (node (lf 79174300680324) (lf 878294296783290396) (lf 79174300680324) (lf 79174300680324)) (node (lf 1071961176664260750) (lf 9298023799943902789678) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15101239449) (lf 8707664924895688933396) (lf 15101239449) (lf 15101239449)) (lf 16712130793)) (node (node (lf 10268893331) (lf 15033983072) (lf 10268893331) (lf 10268893331)) (node (lf 9076653868811560468630) (lf 105014367084580) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101206689) (lf 7231970447087142141994) (lf 15101206689) (lf 15101206689)) (lf 8658067569)) (node (node (lf 270363) (lf 6198808653873847435288) (lf 270363) (lf 270363)) (node (lf 1581121) (lf 990896932791222314) (lf 1581121) (lf 1581121)) (lf 13282196226605860044840) (lf 3162419))) (node (node (node (lf 4765048839) (lf 3506553) (lf 4765048839) (lf 4765048839)) (node (lf 92919941079177) (lf 7822203205952626606120) (lf 92919941079177) (lf 92919941079177)) (node (lf 102158438020455122562727954) (lf 7674584201973245181964) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 8255332403)) (node (node (lf 1140957193) (lf 819747495654899752) (lf 1140957193) (lf 1140957193)) (node (lf 925713) (lf 131953610063926) (lf 925713) (lf 925713)) (node (lf 1126020867820241050) (lf 6272640672762163413028) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 8255135803)) (node (node (lf 10268893321) (lf 1080981571400237142) (lf 10268893321) (lf 10268893321)) (node (lf 16711688361) (lf 1062954524547579912) (lf 16711688361) (lf 16711688361)) (node (lf 1990891) (lf 7453367414664683094076) (lf 1990891) (lf 1990891)) (lf 17248821441)) (node (node (lf 1318945) (lf 9297915701458217795608) (lf 1318945) (lf 1318945)) (node (lf 46734412128261) (lf 945860937725395004) (lf 46734412128261) (lf 46734412128261)) (lf 7181262891) (lf 3506497))) (node (node (node (lf 84122371432583) (lf 107214597963811) (lf 84122371432583) (lf 84122371432583)) (node (lf 1053944579064422562) (lf 105564391079976) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 51132995510293) (lf 7231970430594467725324) (lf 51132995510293) (lf 51132995510293)) (lf 68727597867093)) (node (node (lf 936836693155217544) (lf 107214061273134) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 133603213631667) (lf 12885524544) (lf 133603213631667) (lf 133603213631667)) (node (lf 68725987057741) (lf 7231970443788607258660) (lf 68725987057741) (lf 68725987057741)) (lf 114852675792889672658288700)) (node (node (lf 12550643867) (lf 6198808649475800924176) (lf 12550643867) (lf 12550643867)) (node (lf 9224227823600260169882) (lf 860290892853379092) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6778560549) (lf 9002956967253887303740) (lf 6778560549) (lf 6778560549)) (lf 3293461)) (node (node (lf 12953329809) (lf 131951596797976) (lf 12953329809) (lf 12953329809)) (node (lf 12175328511995280900106) (lf 1062958376529264710) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 8389501005) (lf 3244363))))) (node (node (node (node (node (lf 548869) (lf 3293521) (lf 548869) (lf 548869)) (node (lf 319523) (lf 8855446045267516456984) (lf 319523) (lf 319523)) (node (lf 59928820162635) (lf 1062964973599031378) (lf 59928820162635) (lf 59928820162635)) (lf 131957302051044)) (node (node (lf 6198790635083801870468) (lf 756694357259911184) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 499755) (lf 9150449844055423057960) (lf 499755) (lf 499755)) (node (lf 16443416787) (lf 8560136003903971360780) (lf 16443416787) (lf 16443416787)) (lf 16443662549)) (node (node (lf 5570207763) (lf 1008913530592428078) (lf 5570207763) (lf 5570207763)) (node (lf 2007219) (lf 138551351017536) (lf 2007219) (lf 2007219)) (node (lf 68725718556701) (lf 8117414159328276348964) (lf 68725718556701) (lf 68725718556701)) (lf 139105067180221)) (node (node (lf 14698111115) (lf 92368640737296) (lf 14698111115) (lf 14698111115)) (node (lf 4094124061) (lf 990896931314827284) (lf 4094124061) (lf 4094124061)) (node (lf 16443613413) (lf 9003074060844199149628) (lf 16443613413) (lf 16443613413)) (lf 3391773))) (node (node (node (lf 7158066364012550996100) (lf 3408225) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 30239724199943) (lf 6862972507520915324956) (lf 30239724199943) (lf 30239724199943)) (node (lf 100344827939109294114947084) (lf 6936714436824497684488) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1958063)) (node (node (lf 13624369291) (lf 783715955561054232) (lf 13624369291) (lf 13624369291)) (node (lf 7315169293) (lf 9150666016837537234984) (lf 7315169293) (lf 7315169293)) (node (lf 14430134423) (lf 9003001976861882023948) (lf 14430134423) (lf 14430134423)) (lf 16577781943)) (node (node (lf 10182981044251920580612) (lf 1080971125435793466) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1499191) (lf 1117012562409111628) (lf 1499191) (lf 1499191)) (node (lf 794719) (lf 8707908128071660404772) (lf 794719) (lf 794719)) (lf 2105583)) (node (node (lf 88521223348365) (lf 8265006115321614434320) (lf 88521223348365) (lf 88521223348365)) (node (lf 16980091037) (lf 1044940127917113380) (lf 16980091037) (lf 16980091037)) (node (lf 16040911015) (lf 9003002015344788996178) (lf 16040911015) (lf 16040911015)) (lf 3227943))) (node (node (node (lf 10000375941) (lf 3457393) (lf 10000375941) (lf 10000375941)) (node (lf 22542605918217) (lf 123155772080156) (lf 22542605918217) (lf 22542605918217)) (node (lf 12396716473473078755344) (lf 6936642381429482881036) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 1153054011731837160)) (node (node (lf 3154255887) (lf 13087506460) (lf 3154255887) (lf 3154255887)) (node (lf 385041) (lf 136351119769646) (lf 385041) (lf 385041)) (node (lf 136354475983000) (lf 9002857866071852417044) (lf 136354475983000) (lf 136354475983000)) (lf 2040053)) (node (node (lf 14429642899) (lf 117660831105100) (lf 14429642899) (lf 14429642899)) (node (lf 12953510057) (lf 127556167467103) (lf 12953510057) (lf 12953510057)) (node (lf 876647) (lf 8707746001783609655338) (lf 876647) (lf 876647)) (lf 8658034753)) (node (node (lf 1319067) (lf 8264843990133075312664) (lf 1319067) (lf 1319067)) (node (lf 1597507) (lf 882810542271004722) (lf 1597507) (lf 1597507)) (lf 136905372803241) (lf 3506487))) (node (node (node (lf 11208351879) (lf 3416479) (lf 11208351879) (lf 11208351879)) (node (lf 11342749833) (lf 6863008542915004121128) (lf 11342749833) (lf 11342749833)) (node (lf 8929206034056162730178) (lf 9002749775282748817420) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 16443662515)) (node (node (lf 79724190736521) (lf 954870334661230632) (lf 79724190736521) (lf 79724190736521)) (node (lf 1466419) (lf 105565599039546) (lf 1466419) (lf 1466419)) (node (lf 53332555817037) (lf 7231889378995314442276) (lf 53332555817037) (lf 53332555817037)) (lf 16846315739)) (node (node (lf 10805780617) (lf 1135026965952036954) (lf 10805780617) (lf 10805780617)) (node (lf 94905178124558541550600218) (lf 860280996711710732) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8929278100447367282850) (lf 8707746011679214305340) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3285391)) (node (node (lf 2214797329) (lf 7822203197156533583896) (lf 2214797329) (lf 2214797329)) (node (lf 125358554259650) (lf 1062952873400983612) (lf 125358554259650) (lf 125358554259650)) (lf 16040943787) (lf 3227973)))) (node (node (node (node (lf 1106053) (lf 3293523) (lf 1106053) (lf 1106053)) (node (lf 1368227) (lf 6715371533333206204444) (lf 1368227) (lf 1368227)) (node (lf 42336231399437) (lf 1098999268176199772) (lf 42336231399437) (lf 42336231399437)) (lf 1957999)) (node (node (lf 756688309946753158) (lf 878304191582781456) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 2885984269) (lf 131952670539816) (lf 2885984269) (lf 2885984269)) (node (lf 16443482325) (lf 7674728317161321299980) (lf 16443482325) (lf 16443482325)) (lf 9298276040563618513108)) (node (node (lf 10403094675) (lf 107214598144054) (lf 10403094675) (lf 10403094675)) (node (lf 16443138213) (lf 9298239982621621616704) (lf 16443138213) (lf 16443138213)) (node (lf 139103053766869) (lf 7453367401470543560740) (lf 139103053766869) (lf 139103053766869)) (lf 139104664527037)) (node (node (lf 33537051025429) (lf 6862972500923845558288) (lf 33537051025429) (lf 33537051025429)) (node (lf 8389140541) (lf 860278799299035172) (lf 8389140541) (lf 8389140541)) (node (lf 16443547813) (lf 8707800059272789360708) (lf 16443547813) (lf 16443547813)) (lf 3408159))) (node (node (node (lf 2483101701) (lf 3514795) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120682653817520134) (lf 6863008536317934354460) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16040730823) (lf 8560036922513145774088) (lf 16040730823) (lf 16040730823)) (lf 7584194665)) (node (node (lf 5167521805) (lf 89620398833688) (lf 5167521805) (lf 5167521805)) (node (lf 3154468903) (lf 7822257252446690033710) (lf 3154468903) (lf 3154468903)) (node (lf 1108003719927611542) (lf 6936714443421567451156) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 66528440393833)) (node (node (lf 14295474325) (lf 13087801408) (lf 14295474325) (lf 14295474325)) (node (lf 11437512784544503578646) (lf 1117024657037197388) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12987084341976450695248) (lf 8707628905994274553894) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 2056383)) (node (node (lf 103914386137229) (lf 116557896908816) (lf 103914386137229) (lf 103914386137229)) (node (lf 516155) (lf 860290894061338662) (lf 516155) (lf 516155)) (lf 9076870068535266164902) (lf 3457325))) (node (node (node (lf 13221798021) (lf 3277173) (lf 13221798021) (lf 13221798021)) (node (lf 57727112241161) (lf 8855446047466539712540) (lf 57727112241161) (lf 57727112241161)) (node (lf 132506252353681) (lf 6125057699778824273932) (lf 132506252353681) (lf 132506252353681)) (lf 1153054011597586640)) (node (node (lf 11745239183) (lf 981891931620196380) (lf 11745239183) (lf 11745239183)) (node (lf 7583834159) (lf 9298239972726016966702) (lf 7583834159) (lf 7583834159)) (node (lf 104576584825608357357961242) (lf 9002893894868871446548) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2040041)) (node (node (lf 7896026202252887867526) (lf 138551552344140) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1581225) (lf 860280996443275272) (lf 1581225) (lf 1581225)) (node (lf 1925349) (lf 8707908131370195288106) (lf 1925349) (lf 1925349)) (lf 17249050865)) (node (node (lf 1269911) (lf 6862945483724127797272) (lf 1269911) (lf 1269911)) (node (lf 680003) (lf 945860937054306354) (lf 680003) (lf 680003)) (lf 1117020816129425576) (lf 3506491))) (node (node (node (lf 7305658333200028598407) (lf 3359103) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1400875) (lf 8855256902879259574312) (lf 1400875) (lf 1400875)) (node (lf 1744981) (lf 8707610877302113878028) (lf 1744981) (lf 1744981)) (lf 16846315699)) (node (node (lf 114908697043081) (lf 1080956280485314600) (lf 114908697043081) (lf 114908697043081)) (node (lf 11289920815357227327522) (lf 8043735281518988918842) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 68725718605909) (lf 8560054952304818077732) (lf 68725718605909) (lf 68725718605909)) (lf 16846119099)) (node (node (lf 1946378251) (lf 1117024662070427760) (lf 1946378251) (lf 1946378251)) (node (lf 102816351084699) (lf 891817738975625228) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047258181) (lf 8560199080687033729084) (lf 7047258181) (lf 7047258181)) (lf 3293449)) (node (node (lf 6510092321) (lf 9150368770466037219352) (lf 6510092321) (lf 6510092321)) (node (lf 1026937276495052932) (lf 990899682979577924) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 9224444023324234301610) (lf 3162439)))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 1597573) (lf 1597573)) (node (lf 10773348921001831055364) (lf 756690504405811228) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 51132727140421) (lf 5460866824533992112136) (lf 51132727140421) (lf 51132727140421)) (lf 16175194347)) (node (node (lf 5033517067) (lf 954870333050617872) (lf 5033517067) (lf 5033517067)) (node (lf 499749) (lf 1080956277062467624) (lf 499749) (lf 499749)) (node (lf 134705007206597) (lf 8707754992490189996044) (lf 134705007206597) (lf 134705007206597)) (lf 8121147479)) (node (node (lf 14161207443) (lf 1008913531129298998) (lf 14161207443) (lf 14161207443)) (node (lf 2007229) (lf 131955757547606) (lf 2007229) (lf 2007229)) (node (lf 123709890928797) (lf 9002893903664964468772) (lf 123709890928797) (lf 123709890928797)) (lf 9445872513900345131196)) (node (node (lf 85837127537679366701088780) (lf 7822203192758487072784) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 106115557187741) (lf 860290893927120932) (lf 106115557187741) (lf 106115557187741)) (node (lf 7449944167) (lf 9003074065242245660740) (lf 7449944167) (lf 7449944167)) (lf 3522847))) (node (node (node (lf 4630618117) (lf 3260771) (lf 4630618117) (lf 4630618117)) (node (lf 100617059360903) (lf 102265050841116) (lf 100617059360903) (lf 100617059360903)) (node (lf 130855843971214) (lf 8560090965708674318344) (lf 130855843971214) (lf 130855843971214)) (lf 132507192107241)) (node (node (lf 86321394720901) (lf 1008913529116033048) (lf 86321394720901) (lf 86321394720901)) (node (lf 131403384971431) (lf 8265006131814288850990) (lf 131403384971431) (lf 131403384971431)) (node (lf 16711950551) (lf 8560027921910960783380) (lf 16711950551) (lf 16711950551)) (lf 1693423836756623464)) (node (node (lf 3691192343) (lf 14228676692) (lf 3691192343) (lf 3691192343)) (node (lf 16577388711) (lf 9298276029010826690656) (lf 16577388711) (lf 16577388711)) (node (lf 12987084341976450596896) (lf 8707773021182350671910) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 1153058960071049406)) (node (node (lf 8117288054694580748428) (lf 138548129792016) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1564859) (lf 882810541734133802) (lf 1564859) (lf 1564859)) (lf 66528037642281) (lf 3244337))) (node (node (node (lf 1543577607) (lf 3408249) (lf 1543577607) (lf 1543577607)) (node (lf 7046766601) (lf 7084333443002902364200) (lf 7046766601) (lf 7046766601)) (node (lf 63228026216531) (lf 7231862344203410636812) (lf 63228026216531) (lf 63228026216531)) (lf 7852679219)) (node (node (lf 1171591) (lf 1135014318951071772) (lf 1171591) (lf 1171591)) (node (lf 925737) (lf 105565330604086) (lf 925737) (lf 925737)) (node (lf 138003542139035) (lf 9002956945263654748180) (lf 138003542139035) (lf 138003542139035)) (lf 8389615707)) (node (node (lf 1261025489527685128) (lf 1135023667417153620) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 2039977) (lf 891817738707189768) (lf 2039977) (lf 2039977)) (node (lf 1925351) (lf 8707809056576439468082) (lf 1925351) (lf 1925351)) (lf 17249018049)) (node (node (lf 1564823) (lf 8264898033328603856920) (lf 1564823) (lf 1564823)) (node (lf 1728707) (lf 1098983324385181746) (lf 1728707) (lf 1728707)) (lf 7315742795) (lf 3408193))) (node (node (node (lf 9740061028098481635332) (lf 3506559) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 102816082649227) (lf 8264979106917989695528) (lf 102816082649227) (lf 102816082649227)) (node (lf 46734814781461) (lf 8707628891700623392780) (lf 46734814781461) (lf 46734814781461)) (lf 68727597867123)) (node (node (lf 936828446616682632) (lf 878307492130979886) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12550824083) (lf 9150566947541339553850) (lf 12550824083) (lf 12550824083)) (node (lf 68725718605853) (lf 7674647265562168016932) (lf 68725718605853) (lf 68725718605853)) (lf 68727329366077)) (node (node (lf 6107389979) (lf 7084234350616960499728) (lf 6107389979) (lf 6107389979)) (node (lf 9224227824150620029098) (lf 860277698713649172) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7315693605) (lf 8117513251714218213436) (lf 7315693605) (lf 7315693605)) (lf 3457297)) (node (node (lf 15100813469) (lf 105563317338136) (lf 15100813469) (lf 15100813469)) (node (lf 1035945575395639430) (lf 909835989198389318) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 68727060930637) (lf 3342663)))) (node (node (node (node (lf 1204363) (lf 3440987) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 8855193845887406506012) (lf 1368103) (lf 1368103)) (node (lf 59929625468997) (lf 8707493781512778776584) (lf 59929625468997) (lf 59929625468997)) (lf 1958123)) (node (node (lf 11476770955) (lf 1134996725959720976) (lf 11476770955) (lf 11476770955)) (node (lf 892989) (lf 8855419032465845207080) (lf 892989) (lf 892989)) (node (lf 12618104422856248672278) (lf 8707800028486463782924) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16712130791)) (node (node (lf 7748434236364146507923) (lf 107214866579514) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12684927125) (lf 136355548954736) (lf 12684927125) (lf 12684927125)) (node (lf 1008927827197329564) (lf 8707800041680603316260) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 974959)) (node (node (lf 85837127663781805736230924) (lf 7084369458605781860368) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 139100906021021) (lf 909832139095752740) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040927463) (lf 9003002010946742485066) (lf 16040927463) (lf 16040927463)) (lf 3260709))) (node (node (node (lf 9463472261) (lf 3211625) (lf 9463472261) (lf 9463472261)) (node (lf 8486322021408760414342) (lf 8265006121918684200988) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 53331750395921) (lf 8560172030501967134728) (lf 53331750395921) (lf 53331750395921)) (lf 132507057856721)) (node (node (lf 85771571798154) (lf 878297595318222876) (lf 85771571798154) (lf 85771571798154)) (node (lf 1071961176664227982) (lf 11677564974) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 136354475983060) (lf 7231970434992514236436) (lf 136354475983060) (lf 136354475983060)) (lf 16712130793)) (node (node (lf 10268893319) (lf 16107724912) (lf 10268893319) (lf 10268893319)) (node (lf 1581239) (lf 105014769737770) (lf 1581239) (lf 1581239)) (node (lf 1153045214430625952) (lf 7305757423382114566186) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 8658067553)) (node (node (lf 270359) (lf 6420169582758764707864) (lf 270359) (lf 270359)) (node (lf 11806492703664705601568) (lf 1044940128319766570) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 13282196226605860028456) (lf 3309875))) (node (node (node (lf 9597689991) (lf 3187075) (lf 9597689991) (lf 9597689991)) (node (lf 128104447402149) (lf 7895990182247599030312) (lf 128104447402149) (lf 128104447402149)) (node (lf 120410953392339) (lf 7748371178268217606156) (lf 120410953392339) (lf 120410953392339)) (lf 7718199347)) (node (node (lf 5435957261) (lf 878304193193394216) (lf 5435957261) (lf 5435957261)) (node (lf 4362412049) (lf 138550679928886) (lf 4362412049) (lf 4362412049)) (node (lf 1126020867820175514) (lf 6936723459416915230756) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 16980599027)) (node (node (lf 88520954912905) (lf 1135024766928781398) (lf 88520954912905) (lf 88520954912905)) (node (lf 16711688345) (lf 1098983321566609416) (lf 16711688345) (lf 16711688345)) (node (lf 1925315) (lf 7674728343549600366652) (lf 1925315) (lf 1925315)) (lf 9482761497348356702400)) (node (node (lf 2214830105) (lf 6715398552731947221016) (lf 2214830105) (lf 2214830105)) (node (lf 11953940561512599404548) (lf 990896933999181884) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 16040960235) (lf 3522881))) (node (node (node (lf 92918464454791) (lf 1597475) (lf 92918464454791) (lf 92918464454791)) (node (lf 1053937981793255562) (lf 864783492532666408) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 64327672045589) (lf 7305757406889440149516) (lf 64327672045589) (lf 64327672045589)) (lf 112434676557187077582389332)) (node (node (lf 1204243) (lf 954858784151855150) (lf 1204243) (lf 1204243)) (node (lf 8929061901273685835922) (lf 116561118134336) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332555702301) (lf 7305757420083579682852) (lf 53332555702301) (lf 53332555702301)) (lf 114852675792889672121417788)) (node (node (lf 14698127515) (lf 6420169578360718196752) (lf 14698127515) (lf 14698127515)) (node (lf 1548349) (lf 882810540257738772) (lf 1548349) (lf 1548349)) (node (lf 15906709733) (lf 8560280145480326545468) (lf 15906709733) (lf 15906709733)) (lf 3326229)) (node (node (lf 15100813457) (lf 1080947480969445400) (lf 15100813457) (lf 15100813457)) (node (lf 99740291233316286277107722) (lf 1098987173548294214) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 139104396091627) (lf 3391821))))))
set_option maxRecDepth 524288 in
private def p22859 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20d42a547959066152a3c9c83b0a951e4641c854a838b1e540e2478d8f2607123b9c79703891da63c881c48ec31e340e240998ee60262006c769001912663b0800c87db013424c83ec86cf0ebc1b344cf8a52133a24fc52b093d128629584a087ff0f341ff445d879e117273dc5270a6514be293852e8a63149c2984e5783de395a728c25d1ca1393612f8e4c9c8b0edc7224e3184ba38c2715c20f1c5500d61e880349c6b084471a4e27876e389a700c5ad1c0111060f684409c1707f47054dfd87aa37f26edc3c91bb537261dd8dc89cf3012c0a5460d8b0618326e1c5131b850aee1dd82ba85830eec160427b842209ea13fc21104fd09f6108827c87d30f441f443e787a20f9a19ec3b90679119e1eb846686fb0edc1be4377876e0dda1bac3b706e908fe107823e8477083c11d4241841e0902140c211050111a61eb84688473083c11c43f787a60fda1cbc3b7072d0bfe10982fe85070844141440387aa100a236c3d708d936c61ea8db09c67162c6de4e1d842238722b2c5651c6538260fa8e0887d7012c1f54649841e192273bc0fb1ceb019c11e4e7382aa1e0e41485a790b61e0a15ec239047e169c15e478f8f1e0712738c03b07c139be0948e1507c1206641788188f8b216c3e24e6d8c3a191a735c1f901f539a63408e6787c21fac4284e65820a35f2731c1f5078939860fd83c49cbf17fc30085669cbb0354069802687c30f241f04e5b802e154c0614e598ab6007411e4e578a4e1d2c2994e5585aa0b5c4d44e538776033c6e44e51841a010c7158e4f8a9a030a726c20d0b4a3814007823e903b078c1c1881582e206620c3c1870196076a0dfc7450a56391c22a881b103a21c44338825102a14cc0df849e9c9715fc2e74e498e8a13ec71e81e5106206643c5c7e10f15391e0bb86dd08aa133a722c6e506ed14de29385369c8716942e74e418c32185c2b34e3f9052216642d88589c7b149c0f284fb0a6538ee2d285ca809f16440274e3999b6364c23b8da69c6f1c9439587149afb0f2401d81271c2a0f82663ccc71afa11dc6b44e3587aa17b42b34e338ab6007411f4379876e0de2718c04300c6021a717ce291c5538b617f802704ee06141bd4e2b80c608fa714c5ab0b4e1cda178c20b05e111ae1eb811308d5389e37283789c4b0f5c2354e2390821dbe411876e9c43083c2d2823a86f70edc1bd4e1f82fa06ea70ec5ed01520a0215fc3bb057d386e63b8c710516322263bc29f050e31da6d9c29d1b65326e2b785ba9923189431085668823326c2088c91081a3292208cc9b0822102c64a4e198ade0f82208c4111937327464d841f1919104e209840f1b21385e2ba83e28fd7208c3f5477d90461df270ac7ed0eff1f4c3bf404f809e030a64cc5ad1931384e2bf85a50dc138462258e0f81a210d2706c75d04020f12705c0cf01f138261d28e078ea60f123a0c741077d11062938749088214d2596c1fd07891d36370874d0e6d08760ff821c8f7b217c3de40fd8bf217ec59640f781fa072c07b432f87620cba3b6c76d0fc938162c280c29c0700c41ef4e01866632626ffc5851b7b01240614d9b828e363e013817903b53626413878790ce1e1a370c6e10dbe159a64fc1fd043b033c07d40c3841a087205fc0bf0022030a11ec20f047932661078dbc991f32646c78c8f1b11326664c840f081a327a64ccd9b08463262647c415081a323a6e5c0d91b9537f605084029bf71f74416c82f105937e6023810d004d37de06781fd01e937d62408105025137ce2b882169be301d43cd876d90c21db26f7c61d0c9537b61028799042d37ae37287369bd31d3c38a4de7902621c43c04de58e260ea26f1c6f508fe1a0a6f0c0b90342069c0ed4ddf81de02f26eec1a901da02e23b3c6f70d05057e3b3884f0d0505660af815903b5376e2bc803b09020f8a6ecc63d0c6e1cda6ebc479020e04a26eac1e5038a14cc3c688711049374e094879f0ef721143bd46bb8d761b0c39b4dd182721a5c0ab86b71b9f1e14417885c9b9b186c3254dc98c3a0afa60fc3b1026e1a6419886b70f8221c442a46c98dc61372048c09105360a6460f409198320a84615408f8122003c0474007880e001a35ec5c90c9f1af436487368c931694131833500d208fa087c6490e4e193a086c10f021a076a3d2cdc90f49372e313843499db0eec15e47f98c4e10e21fec29519d9001e003800307f91fd641187f48fdf217c3fc47638ec61fba002c0050002166c1164dc990be20f23fdc7f10ff5371e0a181da901b1d9c4064dc5800e000441fc59907e51d963b2883e8cff16ec2a4867e8fe31d943f843fd8bae0ff21f5c3d10b060faa15cc3bb05711dde658831519f9183624983ed87a20fb2304c85f0f49052e1e883ea829320ac4248776828f051c0a58026828b18342a78608827f05240a28026827b04fc09e8026878b0ed41e24dc38dc637060bf84dc9b7f192c2bf864c9b7b01b411f4397872e07d41e24dbb8f9621c44314db980fe020c0134db785360a641428c769b6b34ac1508c669b670a841448d449b6305ec0bf84029abb0f541e88db11ae2108c6ae4db1882a103c6b34daf841e156417e824098431ca4391817d06f1305e39483ef80ce01a40ed403580960fba019c033006a00ac0178c44806b00cc6108035182d00ce0168033007230626d6c1ef077d) (ReplayFast.packedGroup 6 0x3f459a85fd16512cc659482d7152905ee0bd8f010eae1d6c0678727057e1d7439c8b309b17084413b8ecb06f12cc619f8351043e27ec58d8a8d1632280e56d85b7183d272e0a684ae938b1b5c71649c183d6055a3c1c6970d69189609b8782865b155c140411b8822104c6c584231b39045e08d811703b505ee78083c302f50aa622f84c68377011404641b5854234920bdcf051bee033c7808727057e018c3ae875b0e461ce40fe862500e2382c21d8efd076a0d4419f8e2b0aae06ec0f5832d0a6a20a42d38879055206d44e0817a85531484154487990f206240ed813302ad21e670e8281003e02940c38ee309c10aa606782bf1c5615642ab8c990aca018c154432d819e0afc71585590aae32642b2806309c60aa61968c488377033c15f8e2b0aae0aa427181bb10f213f428089c490f3280c27f89ca865b033c13b8b3103b60de408a8305060e21e40a780451e0d0aa606782bf1c5615642ab8c990aca39440a28063043e10ec624827713822cc40ed8379022a0c1c43c814f008a0aa4099832c85530aa40908f07894e126a598c18913e7100c21c49c182fa06d2196c1450a4206241bc82e70a5e20a43e2832d138227cc1c98b308553023402082a89893387421c42a9998231241548cd8836b04bc0da4b31966227fc5058e1f8bf6280a4ffc5fd0bf227fa598cc890532342a576ca0905ae276a500cb2f15da280459885f90db20e240f58e2c837706ec70f817b82f60a02782cf010eba1d5c1a884c89e0307f40678df70c4a0f141ca8351067e3c0415f80631c56155c140801101193c0e16b8a209e03033c15b86211dff004400c808c8f071d140f587828c4b33b415c8625069e0cfc7154ef7819e1d6c7638dc9072a0a042ab854f0bca3bda77ec3a31c0d3bee19f82bd1df3003c00c80c09def39b413185ce9deb0edc0be81da9de705f41bd4ecf8e461ba43768dbf0acd187e13f861f1d9d3bc631380d9086d3b7e09d8ede9ddf027c76dc5e504fd174e76d819a8ba317442a685d29ddb00fc05c4df58a4e04e46fa85369dc3189c7704eeb8bd60a02774c6d70dfd2cae0ab87850f8d29462fb8426949b293452885091655293628084fd14993b9e73d8e190df93b963e487209c5b1cfc71644db87ae0f5426d4ee388be053a770c0d9057d3b7e34d832e9dbb372c70e8e688307060c0ed4af78db21b5c57b4edb8f121f3a213c1710db2109c0cd4ed982e6133a26fc1d109bd39a606c8e689daf1d943f24ebb876e3aea76ace191cf53b4e0e880fa9da301141f44ecf8bda10d2766c1c103353b2e08a80269d9303143b04e979d4a0f8217dc7511d2d08de11b82fb004d3b1e3ad8b2c9d8b02dc6cd4ec382420552760c17902f6009a75fc18103b5381e0fe8e069d7b1a8c39b4ebb8dd20de4335c66b0e6d3ae60fa8eb78eb60f1275ac5bb1d671d943cd4eb18ea63982757c72d06f53ab60b886d906cd3aae2f2827c9d531d6c32647838a6e1e0c0ab4ea780960fa2310c2b9057e18841404ea58f461fb2740c3bf1d02055a751c6ef09c13a86092815490db07e407a478b808e02ea213c6ff0f1621b20b7c73f03ca140429a8827108a1ffc3c380b10bfa3a74214819b033e109c38086d50dae1b4c0b784810d02212c3f783cc9d3f018c11e4e9d8e7e13f42fe8e2d9c5a14d274dc5a504793a660b5808e9d2f07dc28c853e9d2b16b41fb4e938dae1342748c7dd105a14da747c0cf19d93a366c4819a9d17033c73e4e8982e2066a743c0a101813a160cd8d890a693a0e3c4819a9d031e143ee4e7f82e61b5c22a84ce9cfb18746764e698c4e33b272ac5a30b9d391e40687e89c5f1b5c2674e2d8dfe386642288269c2f10ec29a4e13908a1bfa701c7eb0f2137d63b0882480bf017c03081da801b00343c84df38afe172a6f6c61b086d378e05c8019010d37862bc8e689bbb1cfc6eac5011cf536b630e82ba8fa31f444184c778b4e055a43cc2131c5921de2bc8dec90eb011c6f048738a4e375233fc56d0cfd0af610782bc837f1a5c0df4871841e38ba437c29d18ed14ce3a2853290cf15cc6f148658af61d9a430c2d31ca9217e2948e4688271054209485b80623862429c20f1c251d061d68740909f0f2470b48498792380a41fc75b0c9520be1e5883e904708146f94821807e3772200c03b1be90f361e684008a6b149c29a43f187960fc2198c3b1066108be103822e845b081c116422b840e08aa196c3b10659085e102821685e7082c17942ef84160bba3f0c3ad1b590efe1d683be87bf0f241ef43e387920f8a22dc3cf08b50fce1e583f287eb0f2c1fa4459879e1162268c52909a11dce3f087728fbf1f843ef47d18fc21f423e4c7e10f91071641781c48f1320bc3c44801905e20023e9c82f10411e1641787848f771f4c3dd47a38fa61e8a3bac7d30ee91dc63e98770801b208c00648079046201a407c823101d02664248098908f212442347af90921eba40bc85b102d211643388648fff219c3ff47cd90ce1f323d6c8670f5920ce43888328ec321c43b0481b90e2206a409c87110251f2e43887ca8f8321c43e0483b908a213a402c85310091ff642987fc8f6f214c3db480390c2200a3dac8610f691e5642f87948933217c24c480990be2022390c8790e4120e64398720906f21dc390483590ea1c82419c86f0e41152e41b854a8f2f)) (q (ReplayFast.packedGroup 6 0xd3c21481a5154110a60fe80cf02f6027c782834f0ffd069677e817b03fa0d4c3e8816f02f2033c04f8f05043e0d3c13780ab076a2ccc59a8a07067e2b8c72887c30f5a06941ca83c50ba6051421483930c6a293a214c2ab04a6360a0d2c09f04de02ac1408af9034a0e2412982aa865b342c1288c3c82f30d440fe80cf02f6027c782834f067e05e44158e0c82f305bc1a7835302f20b5c551417983fa033c0bd809f1e0a0d3c0bc85b70e7a0cfc0b783530fa2087c0558efd076a1c7c1e2883911d223ac5368e510f8e1f0c3c488010f9a21142b28c9f0876051442385d310f208fc2a685951b7a228c1968029016e2cc450e850907261bfc21487011a16360c36986d50ade1e5443b48a382da05f40c48a1d153a077c1c984f7033521e600780691dea0302423c26f050229dc2ab86d9071208fc1b3816d182d15962b2809f042200fc0318e2b065a009c2ab8181050120e60bd81fd013e033c78281790b6e1cf419f816f043e280a2e9c0cf03fa192477a85d2834b155c2a785e503491c7e0fe80cf02f6027c782834f0e3d20ae1d083951dc51ae63e688388b6f05e40b781fd06a6033c0bd809f1e0a087c1a78efd067e1ae414083951c1a0f1459b8aa50e7216dc57246b982de07f41a987d1019e05ec04f8f05069e3bf42ab854f0bca08fc7158dbd1c76003c06083a11c1a2cdc55285b70d711ffe706871f87420e5419f8ee28c6b02dc0be832c82f30b5c0b781fd019e05ec04f8f05056e0d3c4eb8e0d072a0cfc70e8c99087105be0fe83530fa2033c0bd809f1e0a0d3c0558efd02de0d4419f8179031a079431a89dd13b22294451873f0a021c7c21389cf072a174c1c9882b001e00a4024804b047e27540a28d670b2a10f474e8d831a1615bc36986d510461e8c3c9471f8bee275231ac35106a605bc77e86350e3e17e470f471f86a20d4c3e8816f1dfa27fc505463582f207940c6833f06a207f41a9816f0fa2033c0bd809f1e0a0d3c0558efd05ae282450587450a02109c4fa83950ba60e4c415803f0092051435c82531a15174e2d28eca834b38ac6de8e3b0d7105e619f835103fa0d4c0b787d1019e05ec04f8f05069e3bf431a8179078a0e840d241798786174c0fe83b502f2069616b89c882f31c8c04f80cf016e0514196817902fe05f40d2828115da153c6de8e3b13fe1ae42db89f5140a0e242748d808d73310c1288d268c6b0cfc1a881fd06a605bc3e880cf02f6027c782834f1dfa0ed44ee89d9137a02dc1d089d5028a0f1427e85f7065a05f40d289cf071236022e9c2d71415109e1c5842682df1f4431a8adf03d605ec1a7826f01561ffc0b7884707261ae416b85d282df1ffc38f87d10c6a2b7c0f5852d03fa033c0bd809f1e0a0d3c77e8395067e29340b788479e06294a0b7c73f013e02ac1c9882b001e00fc024804b047e051464f8d0b1ace16946c18c3d087615f412a816f153120ae2b281fd078a084406783b5065a05b40c0819b004e1e1c03188271c2e327a3ffc71f0fa218d456f81eb02a207f4067817b013e3c141a78efd076a02dc1d08145078a0cfc391832d02f205fc0be81a5193e2bdc140843b0a9e36f43ff8a0109d22c9a3ffc4fd1d3a0a5c692471f8fa218d456f85f90bfa2cba2e9ca5315f6140475681710ba51ae639f8a7b14422a9c28085f9084d18d635687d116722b7c39f81eb03fa033c0bd809f1e0a087c1a7826f01560cfc38f86b9072a18d23e8c17b013e3bda38fc1eb026e39443e3882d0f0a14dc0ab843b00e2327a35cc73f0d72299c5358a0f14de13f41c58a508d731ae43e8871f14660e2c56a471f8b6e1c7a3e8cad1071628c238fc73f09fa10f42fb8e7b105220ac42c88471b161ada35cc6b90b6e1c7c5188a2f09fa10f42fb86d91c591c7e39f85011cf620a4412882710b21f2c42286b71d5a1c7456885f70dfd1ae639f8a3315aa140475687d11cf518d60fe83c50e463adc067817b013e3c141a7833f16722b7c39f81eb043e02ac77e83b51e02003c01f8049047e051464f85570b2a169421d853710521f147288635146629bc57083930bfa360c12b8c3c8c6b07ac39f85371056211c41387ff0f0e20a442c85a70a5a18d446e8a6b141e236c2fd84fd0726067c2148d0b1b0630f474e812510b615f436986d51c0518d60a885b70d721adc624871f0a4a148431a88790dee09446844f0182f6027c59c80c098931ae435b8c491b171c7c31a4c498dee1bd46bf4b3983fa033c0bd809f1e0a0adc1a783b5016e0e841e2833f19320cb40be8c48865b15943918c1703b608fc6c5832c95bf07f4067817b013e3c1410f834f1dfa0ed459c8f01016e0e841e2833f06a61c8c0bc8ade9e0f14dc72887c9106105e62b2821100c638ac013855702f20a046c581da95bf2b7c64f4b3982f6027c77e87490e8a0d4c77b8b389e0307f4067817b013e3c1410f833f1e013c1615f8727078a0e543104f01869e05ec04f8211019e07f478083c50e461c9c15f85651e0a327c01f80631c56009c2ab828103020bdc1bc4f0583fa3c041e287571dfa2b7e21d8ade9e030d3c0bd809f019e0e543108ee38502155c765c23f1647003c0604adf964607ac29b88290f8a394456f4df9813e08446fc4ae5983e2b92746ce8d1cf505ee1a7817a9ca304dc34c83309c170a8414d8c629653349c14c8ca881fb) (q (ReplayFast.packedGroup 6 0xf24503885b13e9281e3b18475140e2e8a505c1b10261281e4ea8b9d07720eec50382410ab211ac504c49d07e1281e02983f2940b00ec1f08477090211f45d18bab174a1994500c58713ff1c3434745f593aa2e742fa89f58be62d3243bc3b7077235f407f810505fe2e4a2fac59900b611bc1e485f510b51ffe1dc83b506c11a264ea8b9d174e0ee41dd86ad06b217cc1ab8b4d047208ec41c8031001e006c2ac8b930ffe11bc34483e117561fa432b883b0d011ffe02d85990ffe17d62fa87e28fff0f2442d88490ffe1b1c5d547ff88f611d42408ba517462ddc236813109a606c45cf840f16c51fc603182410c57155c30545d989023992176c03d0ffe085a175c05b00ed082610487f11735082617589d504120bb45ce89d505362ff2176c2ed0bb22ea431585f316b91ffe3cd87650ffd18ae2cc805b04aa28bc2fac76307e517661768657053617cc5a6859904160f243158b9f14162e442ec8a4d0f2117ce130871e84130bac1048ba717a600f408e8839180a090c2f94209879227541048b9d17922ff4102803d023a20e45fc82430caa11d410b87990f421e7c3f5883b10b6213c341848b0bea1e52104c9ff023a20e412182091752301c01e85f388ea16ee74b8216841320e4121811d0b320f241db83b9077617cc5d1865508ea16ec12085570ab20bfc00f811105062ddc5c8803b0412176470183e08b770f240298063169a16ec42d4839876e0ee41dd82390476006c50245f3807a08142cc83c9042e21dc3d0879b0fd61d941f083df0ffe16e433c85f30f290bae4ea83b707720eec175883913fe27d400d806305fe1564333823b17ea2ffc5af8bab182a090c0188a3093eb27fc4fa83b707720eec120855905fe044411c8243023a27545048a01173a2fe45038b8094132ea46038b8b140f00f44118a0388ee3a5a500c3b707720eec120855905fe04442ca8239048604745018ba316ee11dc01d83e114021f92501c03d146127fe4ea83b907762f1c5e48b9317aa00f44ff82390486208c1218a0693ff27fc2ab83b7077600641418291176527fe1db83b90776090400c8291140527d65fa8b9b17e62f1c152830d17b120e65d38c1318222f4c18682a517c120663f583e085d70bac176465b813e0a0a176cba705363042175c2eb0cb60bb23f8c29b17e5196e1dc83bb05362d7403182410aae196c3cbc2851781196e1db83bb04f913763b285b8891727541dc83bb0b2a1664120806316ad0f2e3d087eb07bd0bb639a872907760ed45cd8ba90c8e18bc1768b9f081a2c241628aca85db282c1458b9085d7082c4ea83b707720eec1e5824304aa08e411d8b9b173a2eac5d480530032155c2ac8595079200c41418b910bb20bac5cf882f0ec61fc43f187971092197c2458ba285d717641e4820b076e0ee4206809707be1f8c3ca849905da0bac56843cb93aa20e41e58beb173a2ff401e865b17ee103426e83de8cb727545058a08879727fc5cd8ba90c560f2c5cf462b8062016c20683df0b7727d43f143cb80622cf42cc805b0796082c1d58a0b1722176452688410f2216e42dd86510cbe197432d87430c562e8c41b881909160f7c3f187ed0ec61dc41fa816f00ed122e1dc83bb083e108c5d28b630916134c050846d0806006c2ab8240949b016c3fa882e946701d416e85b89463208c503c599140d27fe02d89fe945f00bc3cc882294170edc1dd85ed01520a0a503c79b14031d9431785b890730edc1dd8bf51756305401e8291178613744248423081a2dd460080a1107113763f687a31045124e017882287d30a9c4ea84dd0ad216442c1858d0b120eec1dc854d0476090c1208063076e153c00c82830aa2006c17f8a0700a6003c1f48a0109262e745fe8a0985222ee2500cba718220a445df4493876e0eec1418a0117222f0c5e08493091a00bc5048b79177a208c3e18866940316641e5820913fe2eac5d48a09092617643ca8b77141628024ffc02f13fd28861488c149417212c4334a098cae19542428bce940f2d745a68291169d27ce3be812889bb0a9c4ea873503b20ee41dd814b07ce003c00884dd0482155c4f94a058ab20bfa501c27b176528062468ba493ff208c3cc89f58ec620ba26ec72f03a6121424684dc93ab0ee41dd89c98b5a01b412048eb8bc637f2474c58307d923762698dfc91b701941fb48a58e26211e0d983a88ce306cc1db83b50c1b1c441d44497831a229201ac58d00690a9e4238b8f0c1a211c5c7882b10f20a9a01ac497006904761db83b9023a19c417f48a58de60ea2306c28517590136026860c9147113407d482b876e0eec415484786262ebc4238879050e2eb243cc3b707763aaa423cbaf053e2ec241cc5ed050520ae04f827a9003166402d83f48fff166464d47d5894611aa3e8c5a307ed1f3632f810b08b51f0e41d879e854f2ec41538b648e7b01140a5471f87720eec03182388dff11346f646d5875e1b64419466f8f821f52335c211041e0aea31ac66f0cd5174e36c86fe83c302b40f0819a8b6f1d640ff844f0a7d1596406854a89431a5c09c84a088531cfc773407d810201f401341a58d3604ec198417b872609c475640fd83fa0ed4067817b01fa33b415c8727078a0e841a78efa82f314040cd416f82721a5c24f40fd82f205bc1a987d11dfa10a407e417986a205e40b783530fa2) (ReplayFast.packedGroup 6 0x2db45fa8bf3061a1e443ff40958ede0c1419184d1024e1fc419183050ede13440938b61023a2dc459d803d079e0252093c11d00a627540938c05051e09145a3803d01290a3e1838c12824f1b3c093422f879e085a093c12708ee12042f1812b803e004c05e4127860e049c18082ea824f00f408e82e700a60edc1d583b90256152432886550ca60bfc5a1801301fe006c1808bdd0b76090c135821716b21e643d080590c121df4117822d024e04a409b832f0562054c0c7828e8b7700f402983b9076a0d840a881270ef6022c3cf8b59048e085a095c03d023a014c1dc83b50b760d840a88301048a0edc1da821710ee1e843cf8bdd0efa20ec095868307160e4453845bb807a090c2dd49d590560a145bc48438e26182a3fdc29716d5134619183050ede0f3c01e87fb1086134424085ba90ef085c3cc8809020e025432a852b08b5134618380db023a014c6048b5f08ee1342421c8430ff5219638686c5091e1a3a421c03d023a0c1c41c8b47180a304c04ac095042d1fee5c487fb169620e613583b9076a05ac36783608ff704745c28307171a11d406d805309a301641f441098afe04221e7c24500a50c8e1918b6c812b195423c8107079e014c10383ab0f321e843cf88090efa20ec22d845d1bae049c34086830d2e04e436b84f702e6077c39d86b71ba2217402c87d3038a126404a84d08ecf11e432a8766864720ac19147c9848a085a32dc3b70776196a3b7c3050edd1c8603a872104591dbe3b7811d0f922e143fa8475060e2e323fac03d00a6092474b88228f931dbc01e80530492208c3d087eb0f921fce24083e08fe30c1c5ba47c9807a014c1248823023a280c1838c088edf2db402982490ede208c01c8b7f10560c2c3ff476f96da1e7c41d87c917e61dbc1838bf48f930c8c3c8c3b70776179432d476f823a2fb432a8301060a2f645bf847910c91c8616885b88d5f166433cc6330b71001e00387fb1b89184616382d9157117d62cc85b88797018c0b142eb852e2fa2153c3cb042d014e15382eb00a517ce29c81b88bc70edc1dc811d05fe199c60445db820a041c5c9811d1745122e2f1857f07e718fc30343e980620f843b6807485db00f42dd42eb87720eec1318e20821318fc2e44053854e0424029423b890e3892104c7f50f21057e0af87f28213096c1dc83bb0472003c1dc83bb1c9e08ea029c3e900a604242b8856f173504265f8857d174d014e1f482a7041217d40298108851f1f143b4410990f20a145df4053854e0fa42fa82090212014a102c5570c05042615383e90d5a0ee41dd85f306ae08ec2ca810916aa095475a8492821300f414782170f361d9464d4053854e0fa42fa820504120bac3f883c9007a0a3c10b87990f421e6c3b187bd0ede1fac3b282ed10b611bc240847b00a6326c2dc86af0d6219e43ca861102120bbe02d83f282130a9c4ea83ab168221e45c08bb9060a0c542ed8bc917b61c841b287c905e60bbc084833080a727541dc83bb0b2a166411d824117022fec1aa800f00a6006c098807501ba06c45b742ed841217d401e828f042e1e6c3b283b90776122c41c8063048215342ab82ed0b7120e6245803d042e1e843f587990ec627545ab83e108de12045a58a09140d0a3e1dc83bb0486095411c823b0e3e003c00c854d0aae0edc1dd8283169e0a345a9828f0c162d241d380c08fe30fa443c8323850a2eda176c6290c0d0bae15383e90bea08241dc83bb05d611bc176803d07c21fb43d182170486095411d871f0a9a155c5af868d0c150bb61f482a717ea161c34682ed0486095438f8b5485db0a9c4ea83e917d61664176879b0eca16e4314814485db0ee41dd8217005e1fc45aa42eb854e0fa42fa820905da0bac42187a3042e00f401c8bf516fe21e419187ff976e0a345ec42ed87720eec1da824304aa08ec38f883916be15342ac8b5516a20c741b0868f16960544386810516b611f46be42eb854e0fa44ea82eb17d616642dc82a707d217d41048bf50b0e18a4176870f17b2181c2f283f5851a2eda176c5870d1e157430142eb854e0fa42fa820913aa00f410b87a10fd60f841758bff10f22ee41768b8106460a345ed42ed8b0e11dc23e8bf917f619944ff42eb854e0fa42fa803d0412085c3d087eb07c21e643b183b9077616642dc862905d611f42f983f300a6016c1208b5f16b615342ab870d0c050bae15383e90bea0bb42cc803d042e1e843b787990ec60bac1fa85f316950fd62f9831d16bd04461db83b902220bfa0b1c04102c60222175c74300b60bac03a83f503ce1fde09c87830d13373c0aa45f584122e6c5d386890bea27d443b87f70ec61dc43f18a0516ee28bc0b287fe945f27545ce8599048616e42f98b4d0062016c16e807490ef08245cd8689174e17d44fa89d5173a16641dd83b5145e2ddc01d8a050fda1dc45188ba508fa21dc12185b90be62d3402d807505c60b445594a3184122e6c3448ba70bea27d44ea8b9d0b320ee41dd8a311756161c386868f0ab2157411d8603048618a42dc4a31945e2ddc5cd8689174e17d44ea8b9d0b3212042f98b4d00b60fd424e887706aa131243bc3b9077608ec3ff855902a221da517cb9b0d122e9c2fa89d5173a2e9c2cc85f3169a016c1fa849d140f059426249f5974e21043f58a0516ee20f44fa831d175527d64ea8b9d0b32)))) (q (q (ReplayFast.packedGroup 6 0x122c5e54223862e20ac088828517850446082811100a5064e1db83b51149063e14d882b0f2d032604c846f012a004c5e38b6d16fe03240828053062e2fd4088c657048a063a064cb7f00722f64088822f0aee03245f9411197b22f1c5bf8105007211bc3d0877d025206545f7848f0649026604c819302222dfa093c57b0cae085c17887bd0f31044604a811116da049c18b8bf4824f20ac5db847f17de06cc23f8bef076e0ed41d4871305222fca088cb6d0222004c5e38b6d024e20ac5db8105076e0eec557831705d22fd42bd83bb11fe0edc557803900a6063c13a8273044504464158111176d063e01c857b031e085a093c82b024e2eda0c9c099012a004c1138b61049208a40098b69020a15f401e819300a5088e1038223044a0032124c48104530c5c5ba4227876e0ed4113824916f611f42408bd104522f5a124c227051e0924158847d08f611c45c48b8d170a160433286c50d1e1c3c1488b8a8563089c1478249056211dc240830b181e302c60185810cca1b14175868e8617120423b8105051e15f401e83c900a6081c39a81d903660f3c10b8799062e304c604883916be016424c80971802134c46e851f0aba14e423384a3086d0ac60298b870ce22e341228475170a15f401e8053042e0c3c3cc85470b2a16743f78b8109460fdc00d84690996134c5c180970799092602982490b360ac41868b8706160c3e2be803d0792014c103865708ea085c5c287990f2a17542ee88dd17050c3623d830b862e2e32158c47d09020ac40d98317181d0ac61db83b507520ac438882eb8e1e0a4460642b1876a0edc1d48c0f0e262882147c82b076e0ed45bc847d09022ef45e1822983661832113c82b050a2de44158bb3020a15f401e8053062e2f0c0c9c6570f92063e1db83b50f421e7c3be883b0252125c34141658afa1fd2093c3b707720eec569827115550476085865f08b9026604a809916d604744158bb4823b04741488be4823b1e441428bb48133025404c811c8127014c10383b7077608a41138793093217540498282823b0a341528b6710f22dca04cc0950026026406482a517e503263c883f481330c9404c828d10562eca04cc67501320324089c28d10562de2088c2af00a50326146847d08ee0a944158bc117762ef42c386650e1a1b1c34740998afa00f4029811302221f2408283c900a6081c1d583b907760ed43cc87a10efa1fac09483e30326063c0ca811d07062b64559832905d208a41138795093217541fd80c90cb6026459f878c823b1ef40298207076e0eac1dc83bb076a2b4c5578ae905e60ca4195822704420e4432f865d093229d457a80c906ae2bcc3a386b510e6217457887d3038a133c5a2850b15dd044602983b707760442089c053076e0eec4158b7902230d940b2409580262e6c5b180951726049c5bb8111063a2eac0898579172e04740858ba3172e0d942448053076e0eec0b2c2af155d04761b2865705e61ef4425811c8227011c237847508f62e8c5d2811302ca282a08ec6830de61be45d281b10239049e5cb8b93039a074c0908325024e06340dc86c7091e20ac5c8829517521c3401d81050f22161c5c8868f06ca194433282f317461efc23b89f2824f2e5c093847d174a20ac5c88365052a04743868ba8824f2e5c1db83b510562e441b2811d0d1a28e41c68ae8823b0edc1da811d14760e3c51a411d876e0ed41c6839315d502560098b9b172602541db83b5062a0c5c5bb8bab020a00ec32b812710a21df4094818d023a0ea2093c57900760edc1da86830de60ea40c68e6e823b2eac32b857900761bcc7338682812b0c5418b8b7709022eaa009c0950606004c1838baa802702541818b63002604464158b9082131fac6ed4013812a04741818ba30caa049c5b18b9b08ea0a3c0888b77076e0ee417f801301fe007c01d8025042604241588ba911d6132c22e88110efe0baa158c095023a0c0c5d18655024e2d8c5cd8475051e04445bb83b707720bfc00980ff003e0c2c34186f3076a1d9c43382b082132e8c23a865506161a04356868304de0f2402982070e5e1cd40e98b9f09c2177418787e90a960c346ed85950b3617bc2028ba702122e82187cb9f0de600ec02983bb0ef62034094845d031a13dc5d285210a722e841578405157d0c361e48053040e1fa42a58ddb0b2a166c2068567174e15fc5d4430b807611d4428877d05d704a40c680c0851f04745d184750caa15742a8865b17220a3c5d482eb06161a0c425880908ba132c6fe8b9f099a2e943058713050e2e5a185c55d0aa21bcc30542eb8bb62ddc1858b970aba196c1438b90851f157432d8b91051e176c175428f8aba196c5c8828f05d72ddc1858295172d0a3e2ae811d174611d432a828f10a21a0c37982ea851f195414742eb876e0ed437b86f505632e5c4238ba4851f11dc40787eb08ba376c265840d1bfa2e7a093c095024e15e42b98b9b17e60c2443c8bd9050e2eda093c095023a0edc1dc81270aea0ac433382ff061e0c4407f8ba3051e2dda158cbab182a0c2443c8be9050e2f0a147c477007615bc2ba85690a8615140298207076e0ee433382ff00360c341878b97174e2d8c5d4879117220a3c3bc880908b6117424e84cb11d62e7c04b849900ba1f445ce428f825206544328ba4824f2e6c1878bf4812b02542be857b0aee) (q (ReplayFast.packedGroup 6 0x1f2606782b88d631cb4393871700361c842a782870d621f243ff46b1850e0a742a785850d6232a46a782d70fde061a3eac6cf0ba1042608487be8e43360c2c28d0a8037153c390829f0516006c3ff87c319c9006e10d801a8847033c0f980fa882b108c687841518ad108e211840d18b51c862a787210b1e1f52390c01b0b62154c2a7872d0436342c3ff8593050e012c6788187013e1c8405e80c104da039c6dc80ed02fa3bd408a83788ffb027c05e47f580320222390c72d00961c842c647e1838e074407a458d86f63bcc0c280c08037006c3f0862f0b1a093414f828b19be1f44672458d8e5a1c9c3fd8a970e2e0a7c2c68cfd081a1064680842d1a051f8600d854f0fab342c3ff82870f9333c43e1c09f0fa9121e018805907fe121c03a44dd81de125e01f80bc80371cb439385910b1e1c5c24b863300361fec12682570f860a7c26e47c385a60b545848b2d137113762a6841918721f24698401b892e18cc39687270b1e1c5c2a7801b0d62093412b829d050e0c0c40687f5050e15343e887c91869006e31983190b1e16442b48d671b0e331401d848100360f8469a87e50b36093426e4497892e0a7c24b862f0e5a1c9c2c7871705420a2c3fd824d04ae1f0c6998c2d18d634b4021809f1bbd1f0e3e887c31c361f8461947fb952e17f455447e18e5a1c9c3f047c98c4e3a7a24bc72d0e4e163c38b854f092e0a7414386b105ae093412b8303101a1f243facc6f030e34ba3e4c2870e5a1c9c3e887c310de1f8461a46b18e4e1ac43e487ef860620323e4c72d0e4e1fec0be87f48d631ac4554838914f11ac616d87fb1cc62a241c48a70892f0c642c785910ad215346ba8d671b0e331401d848107c21f8c3f286090f7a1d943f7801b1a6a166c3fe82c90b71006e2c88d670632331401d85690b1e361c24083e10fd220ec3f187bd17ce2f8c307821f0f92006c6a98657020a125a002c59b0b7220f442086090fd600141ef44979bc20bcc17886830d621a6424b86d91dc92036396872706f2071c0be83c5101a0b4c587839314812036554838f1509202e32b810505e51f262a783030f911fbe18c8cc50e5a1c9c12682570fde34d2158c2b107bd1ffe3ff829f053a31923ffcc550542342a3fec62b00ba10bc6b547d18a9e15343e847fb85b60b743fd83c503fa26341c9897c8ff72a241c98a128feb0c0c1bc47f183e603d23f7cc3d00c61c7c06483271aa604142a147e18e3e03bc1a18e308e430adc23f437780b21f8c3f687e50c121dc43b28720814f1cb405383770fab189c13f47d1856e08f400c827e8f931cb41bb8379056e029413f401b8aa2153419980c900360bfa3e1c7c3053e0a1c6a447c39aea0a2c6a047a78e5a3b3a3d1c1eb1be908de109823685df1cec177479789d227123c9ce0b165105e60f281788e3f1c7c43846f7858e1bda2ebc1e50bad15ce2758572807300e410b47918ade39c2174c3b705d11e362788e7e8a67149c299477b8e8a307a244c4890fa90f261e4885a8edf1d2c3f0460d8086183237fc0d10dfd1d9e1a783a88e2b071c0e880f88e230a5c1428d408df30b1416188e08def0b0c44346f58ade2122362c04b1d0d134e26984028d03167c2d087368ce31444338432f8d320cba33cc09f013633b2338c45f1b8119762ad85530b91196e135808e8ca707cc06681da8c57166c116460d84d238122f7c0d103b5178e0f481548bb7083c1e985ad0dc1175e2758e7a8bab17b40548513080516ee333868e830f027c14041838e4e1cb438a407d83f2061c0c1807c8b2b07fc22780f88ae705cc2a3419983ca06622a3c1e5033515163a287828a87195c17844f58072374c10b44d184ba022a267c26100c613060b5808c88d315c412984691d66085a1f1c16b008a0f8a24bc03b07c21f8c3de810505e239446be44938f86085a245c2611c55121e304876a88ff027c13f44698ae2094c33c446782160bca1ffc59b00b2093c11643fb8d3220ca1fac5e505010586020816107c709841e7c06301190f3609c81eb0e7e39cc73d4003881a175c405880d0ffa1fa41ff8003109d0eae02c84988657153431543298b1239e2191c589091a0f9a18ec8590d6d0c463f287650fda1dc42cc805b14650c3e39f8700861b13f435a8e3f1cf50c2e0368e9485df149c27c867d0a6638fc35a42eb873a389a174c74f1bd50ac676b85b88477045c11d42918b4a0322147c80f0f7d09d6389824884e71b8c26c42498bca182a117c39d050108a62f28606844f17b4201422586ae1322111c4c902ca1d5439b41958a3a05fc292418f82fe13820b2c4c90d42130208ec2550925044e12a88228223166417740c9866608fa053c0a701520dea04cc6a91395024e3db87a68027025400980990192044419287fb02ca15f401e846f01262df411781050f321e84404877d0fd604a41f1846f090e123c5ee811d17bd024e01e857d045e1e843be87990f460594089868d0f7a0f2423783bb076a04140948195091e121c601865f05e60bc41b2838b07062ef40498abc82cb15f401e8b7b178a08bc3d0877d02ca06542478bd082cb11bc0948107090e2f3a08ec4f50239044604a809908de004c0b28b6916c204441144165812a03242be803d013211bc0098053031e27540c9822317a205945e9883916a2091c10b87a10fd60f8c20b840b179a) (ReplayFast.packedGroup 6 0x2c43c3857294db028c13f4a6b95920b145834a67904e02c43c3898c93d7275c16189ea94af07cc0604a3b94ae0b0c51d4a57956e0b4c5304a538c3a28ca3a0c38f0e81294676a85d2949f0b144fb4a4d957e0b1457e4a4194820b4c16189e29483273416289d094770b145414a398906138251aca3505a60b0c55d4a3594ca0b145434a3394660b4c1618ab0946729641628a7c9463094c1228c2e861b1cec27e81eb08521c741864a2f9d3e39da510c6d913ea20d24c8c2570496094467044858e7619f424240a79b6e029a4c2c975058a25da344c6890d69260e510898305a60b0c4c849839442260c162898494430b5416c82c714ad282e4c982c3130d282616a8a58940f053419e4a0587423ae24f6c1df0e761404187ced5061d27664f682c313b1280e16b82c9139927fe3d2862093eb04dc2d3885902ae095c18c49f380e209b2430cd891cf5006e0dd834f10c2006c0dd8efd0289272e7048144938b379c0ab43918a020e4439049b98a2a2bfa4cdc2f505d50cbe09b832e931b07941c38e8891ff1d14470c1eb1e0d21be4fe82db13ed006e313801a909f016c40cc58f0be9006e2aa886f00350436086814e8fa30dbc0ed47018c4e213a242c5030e01046608c81da85530aa4264442f83120604236419f82ae373c35a414981c626ca072c871017d024e0f685370292039200dc01b10c2067c362881905320a6c6db87d118de09140fe8485085e325c02e859d0e4e0f141de80db0a9e024c156839504f9024e049822c903303f438b419f90c2006c14d82850d8a238412282511032067c2a7854d08fe3a7c69748e1951e0b243138a58903330d43e88c30833f1c9c0fe8819078906760ce81bd033d21c61d08e6290c3189c25546b98db21ae242dc2991911211e3e2832e90232c1416d8b1e8ff7127426347d58992131c24184ae8f2f06046dc42b9807e1f5401f87fd05711c7e3a3842c8c23184416d82dd05922642363c069047d029e47f898c8037029c42389a90035024e04982e4890b034407c442d83d23a020ddc62710cd060e470887080c3060c68a401b8036029c4e289b900c2216a075cd1518ca103c68d406181d610bc189873102d6112c26484c7062e164c0dd848500c212ba0c1c2a118ad03ae396872706961c7c1af831301de1e4c07580f308760dfc2a7872d0d8e164c40881bb0032112c216827f1da2266c2468485030613643cb82c3049a2b2c56785fd19c51e5e4ec8aa90ff62a8454f81eb0f2d216e00d80a706261cc4430816b10b521864e280a7137203ac079801b101a1b1c408c3130b2601141f18810895712ac16e82c905ae260a3b6c76d10c20b6c16e8984938b006c05389b90d8a0f0406880f9007e0f0439a816b011a20e402f4819807e033c1e08819102126e674c80a68fab034c05e40a7814e1f544d4c62710df0d3c433c9b9109f0b6c1648ab0901b219c16d82c905ae295a3b7c717151e0b0c562471785920b5c52c46c5938a272a053c9a9014e006c40686c5109e09b41bf854d0e6a189c3b78717087621bc3588b0293732b141628b028d8b09b42a6862701a20c5c2c986c500da25f61a08240909f0b2416d826d0a9a1cd43138ab10e2f0f041a3884f0e2d20364dc89a9014e006c2a789cb07821c5c4be847f101a2a3a4bec9a9137203f44e5480d92fa095c4068d2690cf219c54282c514c508f6036823c93ab308c1268c2893972a3c1698b02937326e44d449c585ae0b6c53e49b985ae0b2416d8a7d01fa29624d4c9a90c4e221a4d4c2c905ba189c4c9499b8f2618bc4c6ccf1051231924c4c2d705ba261a406c28b19dd1e96069880c87ff166c1ff87a50b7125f6615828b184923fe150828b18a119be3a381e90cdd238616e82db1349229634c82ee895712ac4c482c3133512ae16382d514c501ae03584ab07ed221e4d982c7158921de54782d5136521c64d982d9160521be58682c51599184630889a9058a266a433c2d305862ae23b6c76d10c226223b7c44b0edd219632481da90b70d8418b83010b260114046806300c20cf2428c74503d614da427c241001e01a441c85ee8d8b03dc07d843303e61b12423c26b0fa9204639a87c9108e02340ad81db014a2042423c7350032204402f48198e5a1c9c38f806306920232408c8190f9118c642386311021211e69386331a3d20e604e81a3018120661b58620902318bc68e47f580221fd2337ce510cde0efa3b7c1ff0edd0fa607183e8863b0efc18e87d8901f150c40c87be901b027c15c47ef9ce614da358c1ef0d611c5e38b87c383aa03d23b7c0d101f51c8672b8dfb0edd1ac63a58e910edd163e7118074814f0c4c00dc01b0d62029c2c0858f053e342238bc7350fc217ba053c29f014d0c6634c86b6814f029c39687270e2e153c2b48d090b0633f414587ff19ca027c13f82b719be1c84121826b069e309c02c8319164217f458482d90b2300c42c847218e4e1c841e28e6303fa02fa390c7270e421f0c55482d3161d1f0e39387210bfa2c2416987fa8edb0b6416a8a848e430b6c16e85f905ae26345968a888b2301d43b6884886330b6c2fc85fb1615029e2c285910a9e0c64150829f0516321c6c28d651986350c0c3830306c635440538657020a35bc179840d02111ac600d86b10b02163c69346b180361ac410d8721050e33c42a787c30ffd))) (q (ReplayFast.packedGroup 6 0x160c2e644099406102420d8d8c940732542028c9c93f3010c4ea49f58b121cf24f4cd0508ea3432153c57d007a0a9a149cc4f052633724eac58b018526461d18ec68037167c00d498f8ae224c602d89e685470a8c1468c68921333f42078d0091ef162454e48f1855e0172471c9911462275246cc48d0e3115de1998324890f15d42b78d2685c315c42bb857d1b290b3e2028d36812f00c46f0405d849e121a006c05d040e025c0064247848e27a2166c6550d05006e00d85cc83773bf44c78a531dfa06ea165c2cf059624c416688f685970b841658908859f23c446c82cf11c527c6454898d0bdd27be26484bf028612ba4f5c3610602281a4f4c05913cf00bc6f882168233084c08c468b807612046f04113987a360c6858d6700621bd475281128437086c3458592938f279c51e838715cd229e4e388a693cf0e341c08a3693cb083410c802692e70e741bd48a792e6229a4f1c015004203024f0ccd308ea332a0ccc17309d606624efc57f0c0d271e4b981e903c6271a212c4c908c6131a056c1ed0159104e33e84f908511046208811b082610942108d8c815b02b44fa4491892213224eec0e316551a16342832493b7270c13649d99b4614e46d549958e5a1c9c28a8994939f211437d41198232009a4e6c6990639270e01f8088937f1e240ce477b8c661dea233c65708cd26f62808a509353161c30141198e6a045408c4797830a1e5a4ccc1ff01a2112c07c49978e8e0efa4cac68d0e31264e2fb8daa93130344219431d8e8e0c72037c0cd00dd25ce0f781e503d6270a3e1c1c90f8522a60e48abe914f27e40ef8a3e90ef142427b8b24906b10342ba859089f71cd4396872709f51c06290849a8d73027404d81da8d0f262443b45e78d720b1c50541978bce09fa092c1970d0e04941a886c48d0f065c092835114a5186605281da8c2f0b0c55a44fb9c5209020d0c697155d065e1aa81248277068406041258c4e065c09284fb14062762092c1250276065c31384fb1482185c30c85731dfa2b4209dc627032e13ec41a812513d604ec3a28a411d8e28141ca8efd067e1c044f889bf13ce277c0f288a48277290476383951dfa0cfc1808a41140a15cc3a28701114e22a47208687027520d64f782c313b504ee29385730c1e1d1438088a7115227c44f489e113be390434b83af0db204ec41a4701858626f44e788bd13b913ee1a781970c4e293c4f24197824a189c39384fb12e60b0c30d898f101a2a9c0fe83c50e020e5477e837f03be29e4554873b032e142454b498f8c3626a24c6c1c71da5262e162892c8e231c44681828719d5261618980a68f9f39e424d419782f605c40cb87cf05423a0a4bfc73b09fa39ea4bac4ff0e4125ce27d86270c362b1245dc34f0b9d218628a85b6824b22ec09282c7058625cc313834f10c122f6280817b032e1f3c1508789131922ee313812512ea218416a834f139921864c282c705b2278a0cbc39302f636ec2e941258c4e0494532819710c1049631381250c361842092c627024a21861a7898a824b04941d18e0c832f189c0928ae10c2e38342b9872710e22af418981970c1602fc05346b99412264a092c61b024a189c77e8ae0824b186c35c8125058613ec1a78aa08d73049416382c3076613ec31385730e4e183c29381eb0e8a1ae44388701157a2184763833f069e0c045078a23117622f45088699114a390436c883514321a1c09d8a1a90c31c9c43889808e0321c41a78a1e8d73049416184fb0c4e1c9c307886103fa0f1419f834f072a186c3a2852707662aa45378a790d321ae40bd41258c4e15cc39389991c123bf41d183c5069e07740e384ab0e022aec4c7897f0e5a1c9c3a28125132e1a3438c84e3132a299c73d498f94aa0b544c74997932e0b5452e49f589fe3a124cac99505aa296a4ccc4fb0c4e15cc307899913ea28ac5028abd067e0d3c5128a2d1452283451383b10d321cec29381eb144128ae39381fd078a0e8451549f589f6189c30d81df159a2b3c3a285011cf60cfc1a78829155a27d453149998c4e218630d8ae082f31404430817892ff266416a8a608e0325fc16a8a0c824b1d1409244fb8e02189c1a78716832f179c13e412583d613ec56a81251c7a1f2414e882703821e1c0cb4ae1869e12aa56fc57315392b6614d82991899151e1458ce48a6b36cc70d433183ca14d441488270f8a1e1c19881c10a8d2b563e481c1024a3922569c4e309351c36386860a95a3113c30585cf021d2b2e09b86990d11211e6de80c3008603da3b4c8470ed12afe0ea80fa957b1c9c1ca8abb038e0f1255dc6170e5a0de41bd821305f209fc0118e4085df07ac1774ab98bbe181255bc17d07360bd41bc4ab38bce11fa557c6d50db20e2c555c8630df92a7e0b684e0953b177c3034a9989560d3c3084a8585f20de253dc73b0cfa1ad253bc0170046030240bc13d1b1d1e0e0be82ea8277216409d86750f051a6e0388dd08d0f1cb439884610d0e19ca229c03f011904ee34d813b0e5a1cc440b87c508a50bf617e83788f9307ac0928e731c79127e108820f0f91114e24f8edf08a60b9c3394a758ae6181a532ca75058a299253acab1058e26924cec73f133929c61c286d90cfa1bf2532cab105b2264a4cec4fd0a5d262e4c582d5058626724c5ca65058e262a2b9c61b003514c60f28531104e) (q (ReplayFast.packedGroup 6 0x1c2414087a706e60f3a084c07d159a186c08485570b5216b451282e9065504264fc807d15e22b3430d83bb00ca392c77080d91cd232642f2832711b60534384828115ea287c1b4836b06da076c02083cf14c2059c047808d01b600a402283170f7e1f9c4108c6319f234746898d29020a106c0848542904301f41dd8acd0c362bc44fc8ee119320c9c57a8e690bca236c06c87090502287c1b4836d06d601040a683cf14c2076c0b3808f01b601940468029008a0c5c3df829910411f9e03e83bb159a186c57889f91dc232641938af51cd2179446d80d90e120a0450f836906da0dac020814d079e29840ed8167011e036c032808d0052011418b87bf1c9632dc14c8c4a8f7f18a4129880f15ee15b43df8cb31962106c3f34af79a42345c568c41b15a11efe31487bf19ee33d420d84431bb51efe24e81050a861efc3f587f30946088c688846f0d391fce2b687f2901f314c6228c5718ce04142b78481101d2bd6032816b08a520862f282811932053419380d91c9612741dd806506d20dac0ed804102ce2084625808d18f2011418b8c931956120434e84a31941287e03e8e690bca2b3438482811dc2380430d866b00ca0f4c0b58a1f08a6113438a87a706f10b7e16f8afc95e70e142094af186163b82384c16b1dfd12ee25d808e8e0b1c24382873695db161c5714acd82d6023c03e8ac581fa1b123f3c3df08871f9c2214a6f9c1a114203ec07d1d3111b6334846c8b47192c32685a31c9528de23784c8849b285c1c88a9a847b1134087407d94662bb4092806502d6114c1da8a3715da08f4092807d14aa1c5a11ec06502d602340218eff08a601f411e824d1589236e2d486a911b528de51b85a90952236a51bc1fd146e034407c844d028928de3a98a6f1c0d093614c82890542093456647178e2e2a3a4ccc17109fe0e1c0588a36896f266422587510a7e12dc28588ea8aab0e142e9426981a2113407c407d95da01941e985d10b462014725861b11b6173c0688aa9089a09a42aa8dbf0e522bc4229807d1bf92bc606880f903f23bfc30f80a695df14040f28e2c8d4316a435088da849b3b6c66e824d19dd2bb61a98a32958b2bb41228ac495db31b41298c4e8bbf177c2f0873695cf2b9c4064aeb826e2702574ce071d8e051255fcabf07892b9e3b6812515592aee30e8aba95cb0ad475f83f495c732442b385e519d91f4619c87d095ab3b040f981db01f202d409f44878bbe179474743c3944e0f0c39b42e185c2121c68a856b1a252b46221856f0fce0f7a567c15906f10f7e20d803707bd2b36566824d04a6338a566cd27048a34ea51fc755147d2ae62b98ab8955f17945574ac5849a318a55fc1cb057d0bce32b82f2800b15bc0024abd821e04943058abb8e9e193255ac67901812abe1fa827d01460afa176c57d05d9271609c89c509412ab606782be9553034430d844d08692a9e2f281868bd3050436344d586fe0a5c3ff440381e605a43fa43cf83b603cc0b3808e82b317a426a84028083018c0208e9f079e022c06781589543202422e462384620afa0cdc1710716066a25bc1ff01a238444c480fb0c46236c25b8124952f14e40db4773876204dc3b94a858dd22a12056c43f015929e61028df294df1c1c39b43998ea607f41cc83c4916309ec0518618915f22c4457802694cf0f4453185cc85e3042c178410d821a076a2b0c5610aaa182a2e5c5570a9e172a531c55f0aa6180a160c211058129861dd87590c3a1cda2c1c5831ca917362048539082109a62d182690b0a17342e787550c95297604f84dc892715ec24982cc861f1cfc1874a5b8caa117252ac75b0c8d294e06c823c94a314040f28428949f13bc42f44f189e23b62213c5090bfa109a51fce410c9928de0f28e8c946316042e4486990d2216453d4a2d87460f12515c43108661cc43b4c1d5095d1b8e37184e089bf10c4219872d09bd1bae0c48ea28dcf1b9c37585668d47168435185668b2b026c050843485e3197c178410182060404082876889a3010c03184d0883b1d64745844f0b2a37bc6df821d0cf2107412442278152089a03ec14300fa39aa514c3ef048119b63ad861d0cda39b4706833f069e0e8c1ca832b01a60fd406a4a258c3a372451282ba900b155c2a785ce8cdb20142a6854f0b8a19b2432c8651b91102e66c8ccd08163342336ce0d0c3a0cfc1ca80d30502035615d8ced01aa08fa069c01901a608fc6e446698cda19a439b48bb8d461cdc33684ae900b1b3c3ad83b5100a1a0445d48059c1a187440286cf0d3e37240698a2786da3baa0a5c5890295289606982808cb705ac32d40e58eb60392402c2bb19da019c13185a50d3e0d2c11f43679b760d9a3f3c8050fcd288633186610e6d287e0b58261011d1a7e1318e4284eb06cc05f82751d151a7632b810b0a860a3c22d43a58d3e1a742b3407b874a3b1a03cc1b70156004a000c07b000201e22cac0cf0b29286e1858627057d286633580271cba018c15f42c1841e0b0222ac4ef08aa369a508c5590b9108162a68204941f13bc33e8e38941b01940454a0b8bc21812504c72d0e46192a503c5c30b8a1b8240cc05b0c5e15ac12b8818837f13940df48f78c7223da243c57d090d25ce3728972847b16b411e441d807e03bc17d80c08813323c203c409083210742038c8c940703bc087459f8b3e) (ReplayFast.packedGroup 6 0xf5c3e28103045a243409b8699065e0c6472881550d6a082c082856d049e166c02c8121005a375c24d877909c618243de87951cf618ac17988250c2a1b52116c6590cee1ad2081c7c503d6040c0aa81371219040e0f5873f0a4e11bc1e883d7024200b424d84e31cf62094418822d020604a43bc87bd056624ec0bb890d05e71a6419782f30d690ace1e383d507ae1bac28888c310f623040ba83ab1ca108b640d84e3005a11bc1ea83d71c5e24ec37585111186048c46086d50d6e0cbc3b98e510566165c0828055049e08b4094877d0f510a5629684c6800719d400188b912e207ac3a2845d091e05fc4b382951cf6139c4a742959052216414a445d800625c445c867511ae123c22e885d052911763a283d307aa20b42eb885112ce10ec26f42958e8a0f4c1eb86b50a8a011634c866a800711bc14a8045091e000a126c3d307ae23cc04c890282470f4c1eb86970d321352001c67502460c6c00141238a5a0f4c1ea83d709b5000e39f80230abe0f541eb849505be24bc13f8003072609343df88a10be21bac0f588cf1cf61b5c3f3400387a20f541eb86890da21b6436b86d309b2248c4b288cf116a0e544f681231ac635b46bb800308b912560f78e5710621f7c3a04045852a19d4247817f09a2048439f83d307aa01142978e7b087607b40f58989110101160bf873f104e20c442287df092a07ac3a0892f074201140be878d0bf21da437e83891d72249a24ac17f116a1b5c37e8389071e22ac497817d00890a562478495025e0a540bf873f0cea203c2748965116a07ac1e983d70fee2b2c410c95901322452407c0230abe33041cd8321050232d41428cba852b05fc39f86750046157c1c4838f05be24bc13f804502fa248c45586d709d207ac65d8e7b052a1f9e4e7882689a313a427e8948892b125418b84d08d13294421481eb1141134629683d307aa0f5c2688cc109b712ec26d84d903a21cb421c44d18e7e19d4296868909a20e4c45088cf03d61b5c73d8827108a0a7c37d46898e7e0f4c1ea83d70dd6136c26c81cf0e5612bc3f3838b1142235434488cc8fcf1cfc49488ab12421a2634b813903d61a223dfc3930712230a3d5c3d307aa11443c9c0d108711e3637d87698db21b5c49143b387661d2616f89068d3b031c34e46038b52180a384c17d06e91b8e01e847509251a8639f81788c27184c34ec2df11f919ae48c809912bd0ec61d883b311e5196e3b484388ba70f541eb86e28b530f4c1ea861b089210c220ec61d0839134625d84d111ad142e28582728b4702e40534583867e24ba2a1c337047d14ce1ea83d7123a1bac49d450d922e02644ad44f9928e1dcc27bc099121d13b64468099113113ae275896b0e9225ba275c7430e8a25a2268c4d112d91356460809911991346275896684e70f541eb82728983154c2af860a897712ec27b850112c112ee46884e9119d10b621685070a02254a216c8cb09f2234220acca701ba31021fec12f09350dce286817e86870e2c2e942df8c4e0f4c1ea80d908710a960e781c903710a361e983d50c3610e2126c24d07fa3492126c28d054a352a08dc3d107aa046c4a542158e5627ba0bfc17f09b5059e28184ed12cd05361e883d508222512038c3d307aa031c038412789ce251203ec3d307ae04dc09c807c8213031421c407d922202644a840718ff22402032c6d70f1a1cec33e881b155501160fa83a10371010603e83bb159a186c578816700821d5439b814d1ca612ea020c06500fa2b3430d812715e2394c64c816b011a010c0228029077616b42268af50e2a0104084841d064e3b740a68071093a38041bc831706fe08546da84a3044611bc12682a118be1a74629424d99f61a74691421584d207cc2d1874f0eb6392c10a824d142602c453f424d849a02c450e8a2304b313f4390424d849a2a5210ac80f18c5049e03e8167011e05a4093416791b632647704127821201f41dd8acd0c36059c032808b0022049a038c07d00e23b82093c12702c3261c16c8a7c824f0f0c75b407180ca049c03880290981049e57a85ad0ad215c42be85cf05320f8c6494071959a186c03e83bb1932236c0a687370eb61ce45308af102ce1c241938af5021218a4156806500e205847008299024e0a5c1fa864106862adc10b808f011a229c3ce80db0e2a01143db82e506f20efc18b87dd105a1e2425182230936138c73d89d7143a3b34216412785360a6410a84d515b2322463d8105024e0c5c656410980fa2bc40848373159a186c57a82590776326446d814d0e6e1d5416f821504a61e4c3218e430b0216b420a871500823264193849d05320a6c56c8c95195a12047008c7b0d3a128c65144158686023a1e7c1f11de90b7e0228583047a283212ccacd0c3601f41dd83731932236c0a687370eaa0b7c2c18acd0c360dcc16f807d0776326446d814d0e6e190c3aa8e430b0216c43ad874f0e7229845788af50b5a087c038865b02d609a438a81f303ba010416982590f5620b458083cf1622375452143cf8a66128c5698222829b186c0b385eb02990b7e566861b06e62bd40848065047a043c52a808b09a210ac02280eb05be26b2075c41501d50dce770807c821301f4566861b02ce0eec08485e50d421d5439b8ee1029b186c0b38af10cd60eec1e9814c82cf36b45298cec829b294c2d68c99029a))))) (q (q (q (ReplayFast.packedGroup 6 0x2664467807b11360b1c16f890480f70d8c011855f050201ec745892f058a2412096c101127a04b44978991127a25040018745025a0b7c4978157037e008c00b80bd07460d3c72d8e5900460d8c2af828311f609c41638889026a088469682a30525055e4a289991c12232a096c003025a049e2728126825b0e04390410189d60ebc4a0800307a60f5c0808157128a252c4a68613129222540df852709ca1b74220812d128d057e34c890e82af250400183d307aa0f5c0ab895512d2258c0df895d08a228aa0abc2df02ae24f436e852905be13ac1d7894107a60f54273843d0a5e20b40af88370c1e1144218415f8d2e1a6412682d10269055e48282d1113504e61e983d70d2e1a64410412d813220941fd890e8203000c1e983d7020a1cc44f740c5842a024e1ea83d709c2065426c40739b4a364423a8daa8007250400184b500e624e2001c12d127a000c09c815702e622b4049843b10a220a442c87c5106207ac3a783d307ae02643a285270de611bc486813711c2057c1038059005a0cbc18c83d307ae02641e382df051a186c0b783b1018a076439b86910ee61ad408086570ada1a0c42587bd093205d41794093825a24f41e983d7027202640ab8173115a10ec3a2862502ee2234146890f018a02bc049417787aa2aa20b9c3d302720f541eb8a2a82af0f4c1eb813907aa055c515416f87a60f541eb872b0e5a196a0afc1eb0fdd055e096800308a206ec3d54139898e04b603984b1127104261e883d50822252a039c07311260b1c16f88fa80e70f4c1ea807308762622039c073097a24f4039800305660f441eb868d049e0d44096892f0936138c49a893b118e0e34298410587a60f543c94073915a000c03982b3127501ce0018139052a14ac1e983d5020a01cc0af81e702ee0eb438f815706fe1e043e0816f132a05cc084876082e705cc165417783ce04e40bb878102ad05de49783a30ea60ed416f81e70d1a04e4295849d0566009400e802307a20f5c3e0817702df23441d9889d02e605ec3b0415f80e6000c17581390d2e1bcc237874703d2055c0cf89c51ba21e043c2856d0b32204c0b78457059a213441d876502be0ef42fa82430459057e3a383ad0d2e14ac1e3862d106e1b6c43f854a80e7041414a869700061bcc23781e10f021e14409885d02de128422b805b00e60bac3a386b502be1ada039c81302de115c25086970de611bc03987470d6a1adc12b856d0d0621343b285f505c6224a039c1e70f821a3409c852b093a0acc012801d00460f441eb82df125e0ed43a983a300e605de28a820109361c6419f86e50762062c0cd810d02ee3b220f0c10500061a3409c82950a560f441eb820b03ce078449780730a2a3b0c24d4073913a01cc1a788ec83c3079c34683d107ae0eb42f181210936138c28a88d1113a252c0b9817b0f1e1e1c1c681e08417000c3468139093a0f441eb82eb0bc60484105849a85d7000c77e892e818f031c16f88be859705b40bb88c305d6266c173832f1181057e2b6815f105d0ace2878272852b000c127c51b07a20f5c34683fc8417145426341e783be079c442404587a60f5c34b8044838707ac4bf4003800612f40018355128624f41058003038607bc12741c38386000c39f893b09d239ec4138845126a17f4774838f049f0d44497420b918e0e4c105422d87a60b7c37f82ca84170f44001812d07ae24f4105849b1cb614841eb85530046157c1ea86eb0502182c53b80a6841714040f2867508521b6436b8532838714440bf411b940a24ba001c003023624f2097c3d307ae1a5c34c850c8237046c4a185a90962231c32e846f0abe0f1c1e883d507ae0dcc0978517093626a449f894110fe24e449d893509e617dc2058da91b2236946ce85b30b6a1e4422b83f91c05046e001818d023625b4099894e83330f54533417b818e1d2208dc9350006046a0aac759089e192a08dc18d026625ac39d88b703be063409983d707aa142408d85210dd624940588426823704cc2a9855f0c1629dc08d41338aa6157c1e883d50c16040e53b85cc80070f441ea83d70a5a000c4a18103031a22b40bd86eb0a42126c090813302a905ee0bd88ad1286040c0018199072224ba0ccc5010e7e079473d88270f0e20a43e281990242070c1054199831a14b42a9855f07a20f541eb849b0a4206641bf860b14ee101c0f2873f07aa0f5c74e80b10da22a7c0bc41998a021cfc0f28e7b104e21143c388290f8a0664105c92903370b7c47a833f069e242c46f82211ca106661c5819b068617c46ae417b9286040c280873f03ca39ec41287cb00060f541eb819905be23f44a486eb02f6247a0aac5010e7e079473d88290b4e0f4c1eb8155079a04dc41041c3871620520ccc18d0a5a0f441eb84cb02660484380413587a60f5c27641338e7e14040f28e7b104e1e1c1c98198820722b40818940820b14b43fd410383d6250c39f80030a5a0f441e983d507ae040c2d3882910a239ec21d84e3093604bc26f84ba8207250c00183d307ae040c04c8294820707ac39f852708de0f1c1e883d307ae041424d84e31cf620a441288590206206c5758157118221f409981c1038604e409a85111226243c48a84af0dae3a4c717869110660fe411686b50d6e165c22d867b0ac90416090812f02aa04dc460410383d61cfc29383c707a2) (q (ReplayFast.packedGroup 6 0xdfc032892b072e0302032c5f710d21212012c025001a2472012c6e5004a1d442a980230abe0f4400b83d50c0e1c6c2e68519018100962a9855f07a20f541cf8607020500760018936801b0034001801d05be16a448082c912a90076006800300fa2504062873b00e200742ad83d512a613f401285fd015a0b7c497890109820d4419f834f1166244412088e704420b3c470402580e2000c03280c512821cec03e800d12a613f42fe895311960d8c2b180250046157c1e880ad05be24bc14183a10982359c6a3833f06ca0bfc6aa40ad8aaa386472b407b89fa101420687e71339003603e80c50ac6154c00180710d1e0d8c4a08025003a008c2af83c707a2156c1e983d507ae19f428180ad05fe0b7c1418241001a2504062807d0a0602ec03d892f000601c428e852501261c8c438407b80f604bc08040bb928201c4062807d015a04cc1b98363004a158c17f85030cfa154c001868f003a008c2af83c707a2156c1e983d507ae02ec08282df125e0a0c1208109001b367c6d38d931b3235646a68d390cbe042c1ed83dd0b3a177400641098eba154c2af83d107aa14e4084860b081104260d98e628177140c33e83d307aa0f5c34b86930d2a1a6409c891310fa02ec29c8a2a820b140c080c73b10d229c2056c0ad00ca04041b988c682030f4c1eb8099000612fa063c5530abe1034202860313b102ee1e383d107a60f546cf8d931b320fe41ed820907e102b603e80c50a06250433e85630aa6000c038868f0abe0f441ea80ad1b3e364c206860b1b5502b61eb80c5128219f403e85630aa6000c038868f07a2148c28e85a9033206cc0d88cc7070a160a03ec941018a1cec36c85630aa6000c038868f075e0f4c1eb807d015a0dcc4a289490cfa14a427780bb0132251c34b8455149e207c40d87d30a7214ec42c8863024220dc35986fb129a183c2d885f10c8902ee0018945018a01f4056894106e62524487869909de14a439d86d9075e29ec42a8857106621143098a7102362532056c065119101f603e8065128203144688003119619f4216873b0db202b41c484130dfa06f41b340ad80ca0b7c13888be80fb252c03e817f018a158c2a9800300e21a3c1b189410046157c4a28949024e19f416f828311fa09c46a6407d818a01c44a0800307a60f541eb8945129614740c7872b015a02640af807c815b000c4a080c5128a252c03d892f06a2130a03ec025003a008c00b83d307ae12bc0a182ef115d01ee36c81ef15e501960c685630aa6000c038868f128200941e8801707ae02ec0568523018a1b641c5807b1292251403e8a0f00ca04c425c894680f703141c586d900e2063400180ad0a4602ec2b185530d1e250408080c7018a0e2c4a0873b0db205c4001895303ca26f40bc85f1015601ea080c73b07a20f541eb867d1b3e369c6c986fd081e11dc4df886a818b01c44a140bb8176142428289568177253c2838944815b02b40c68023002e0f541eb8101018a1cac27084d9017614e4060871482030f541eb87230a761362062c0ad07aa0f5c06284e10e5a041405d40c7831a01c409940bb831a01c40118017017624d42d48198818b06342b18553000601c43478941003a008c1e8801707ae031405d80c70202253c4a288950a0e19f420a81631c7104060118017031a02ec2a9855f07a20f543058410818f06341e983d7039e12bc0e980ad00e2138c26b87370c1e04cc08040c580e2154c2af860b07a60f5c0e784af03a602b406384e309ae1cdc30780c5020301c44a08003129e25144a3873b0cfa14ac0d040c5800613142a980710ab60314227898d021e02142e740c5831a0312063c0ad031a24d42db8071018b008c00b80c1033102b6038800307a60f5c062407d9282000c4a5894f128a0794209407b800601c40c6852512820f441ea8109029a10440f2894f0716104a038c07b07ae370c0118017018201c403d85d303a2071c285800301ea05ac264407180f609cc27185d302da0f5c6e1850b075e250403888d1119222143a281ed1cf610fc41880c700fa048c450407d8a4e0f4c1eb87a30ee61352038c02300f6005c2e981d102da142c1d78941004a0074038807d129622543a281e51c7a1a7441880ad020222bc091c35105b224ba080c52707a60f5c3d184f8815b0f4c1ea843b086501f603d85d303a2142c03e828d09d501f603d85d3038e01f44978753145901f603d850b05b2266444e407180f609cc27185d303a205b428583af1282000c4a98945112e01c43a280ad10e60e0c03e892f06a222ca03dc10100f6048c22582df127e23ec1688892824716a403d410180f61d441e983d5020214fc0e584328203040403d85a9127d0406001810107a60f5416f898912020b4444b410192821d0c271807b05f624ec36e8529075e0f4c1ea83d70202048c09688370fa6217c51588cc825b0f4c1ea860f0861040603d82fb127625041e883d5020224bc53b812d08121c4c706412d89c61b7429483af07a60f541eb81210fa6217c515894682431d0c1e983d70c2620dc34b869909ee251a080c94109c601ec17d893b0006158c01183d1002e0f540f18383020202ec09684090e26280409087dd132d04861c186dd07a20f5c090412d85c62252090c7890fa62074278812108f2331a080c3d507a6262203dc941020204b44b089490e8a) (ReplayFast.packedGroup 6 0x23401e829b050a0a5c0d08d45156629947068a5508a1068617f8a64811b0a6414d829716d601ec6448edb0022006405180a503420bc40fe80f503b6056c1a7808c85e3068401e82c7889a219a0d0c2970532321c1298a6501af0d3c045c987058e296201ec03d076a035c0fe89f1011600f41a782f081af00f404582fb06ba0d1c1ad8125034206fc04f861f0862035c4e489da834300f404582fb06ba04947548285052e1c446a18633110d00f6045803d1dde043c433403d81160a6c14282971a8a1c446a183291a7a28cc01e826d03420c6e1a089c8807b00f41308d2d0b3611a2045c29905360a5c03d8c89190e06fc76d825300220064051808b06360d74092843486370a5c03d81bf14ca2aa44334291852229aa0b5c16b0fe9022e6408a3305de022c18ccc1d01c6261a17fc0bf1d72272a17ec3ff0b720b1c2c741a1850a0a5c3888d431866068469f42fb89560bce75c80be85e3010417880ed01ce0f14393843685e300fc2558eb71d7207ec6f142ef83fa03e2175c9311ad50b8e31b82b285bf15fc11442d1901a023431f81f901f10b3e67f84a906150b362d280151db617942bf8019014a09f40938daf0dd20de20b4c03f0ff905763fa815d02d2076a165c2070991055e0ab837a858738a40934143802a1cb42b9814305fa13ea160c15d03b50ace00a85c30afe18f475d8126836b06d463042a38e0e1a0214ac115029d00e62bd8038852737242cf82be8507173c4028681076e0a0a148c50109d22912146c44d1b9908260f980cf041203d2139c1f9019e076a0c2c277030a3abc67642718b12066212ac49d094620046b5424f84aa0bb2123c03b07c21f8c3de8247064e0ccc1788d52849b361c24082ec848f0984031816b048e342c229885a848f09841f18d6702d6018c11c831b1c62361c18180fd1aa60d8432b86ad0d1508ee12b859b06ed08de24084011c2a0032116c22d046e335c23d8cc8846f11c42398cce845b278466d42218b4a019431e8157024e1a9439b4215876a0cdc19a86190785084e0788162842315fc09f8a0a84171a3c10586610cc618ec3218736841728443474209816e02d409881f10776033c0ed83cf02ea08cc4ff420788de0bb2100c5790bb107a6131829083cf15742a8860683cb162430341e1958613f456441d383d219bc4e68137043e16c44f9871e806b11dc23c8d67006a361a081c10708ee116a062c015018a074c44f83a30205074e16380ac818b005406283a1020503163798561018901e60e981cd00f106fe05485ed04fd06f61be81db056a39d20d8c3bd14660b6406789868343094c2b8802f0283016c071858f0d5d04ee393821f00a6076c60b8141026219e4120409d813a04ea0cfc5a5041e160436186bb144217ac093419b8b7e15042de4003800628fa0ccc00315c5063e0018ad48317000c576417f80061b9a0bdc0030d4505e60018a1882ef000c762417580063b020b9c003140d05be00183a48233000c08c416d800627920b3c0030f2d058e0018df882bf000c648415780061e9a0a6c003046d051e0018e5e8287000c720413f8006214a09ec0030e9904e60018d9a826b000c3704133800604fa098c003027904be0018146825b000c6dc40278006009a093c0030acd046e08d8db48247000c1dd8679102e3bb2090c2990536325208dc299053632b2085c72d0c9904260f286a0820b187431141018eb637ba063c09f144d02ee39f88bc8173199411d409384aa263a00ac0ad002a02ec1628e091259005600a8287050a0402010c6f9015900561098211017639140638211041a00541c38ce513c601ea00ac015015a008416488d2804302b476382c5118900560568021002a02e404982c71105024e1c38092820702b416282c7112102ee056810304e202ec1088561020a3512081c103018f031c05682c512350416108820d017602b4138829b19c9040e081821304220dd40be89e28207024c05dc103018e084c108838f072602ec38488c4820702b406382c512650406056820d041e084467282af19bd031e080834f018e3b1c05682c311dd040616480ac818f0d3c37b80ac818b08340108211002a168a056c0ad11f102ee4998389123502b606c8627058102662a38d0a81270834108807b00fb31541448ce480f70a1414c8c7080e707dc28b81b680e315f412340658b4a0994715404589460c2a012c37906ea17ac23f402381a2228a00ec6390c82288200bcb1d10ee291a006c57907c1000e001835711ca0b4c0018353125d000e49a80030b520072001c00d0006132c2994003803a0f4c37f8003004a14742a980230abe0f4400b83d50c1602f42084025803a0a340e882df0046157c012827f12e5009600e83d30dfe0b7c006888f058e23d200ec93f003a00344a080030ac6154c1e883d507ae019434b869900e21bac01281670d1e298c022867d0bee01ec6d08d97018e1472012c06507ae1a4400183d3004a27ba038c3d307ae248404c890a80cb003403282db05920b7416f892f11160e6447a406580ca007400185630aa60f541eb868f14c601c437581670a3a17ec1e883d700e501ee33e899280e3158c2a980030d1e25043a1801d001a0f441ea8925125613f433e85f71b42365c6d5807b0a3a1b440494065804a066403282db125d019600e800d1282008c00b875d1c1a))) (q (ReplayFast.packedGroup 6 0x28dc1768d5f1aca35a423485490d05079604f8aa7077600540768167025a2b9408a8e2683c30adc04f83bb002a078401f80ed00c6114c0bc813115c9078664f86c4838f00f42f289df038d055e1dd82b70b4a055a0e3c00500b2033c01e85e501120a5c14c8c87000a016406780db002a071c11a81e1183a079c138818b18fa322c049824f18fe11d418584a31905078613081c780b2051470386c4811329d415f405f8486017c1b781db06aa0bb414a84ad094e022202fce270f060624176846f085e147c02f8cc682d3027c00283bb1dea076c060836f02bb011c192415b84a6094461d41578b92035e0b7813c80b3016417f818280b30014770803d05320a5c00283bb056e0164643857f0422169435e4059807a179414c829700b20a6414b81831c1a035c2288c8081bf18142ed81270ea63af206bc2530c6626cc58c843f054d0226663870500bf1204116405983ca31f201ece69000b00f4002805f00b20ed43ad80d70ffe0224559847f013e153c2f5864f069e0a0a06bc05f00b23adc0e3875b000a00542bf86370112179413e80a39d76049c2d082e90c15022602f80591d8e3ae401e80bf00f9016602f803d01120164143829f19e206fc5548a6480b300f404487ff000a2e5c685828b19ca06fc559847f1a02155c2a785eb0c9e173c34f824304d6337c613805914ca036c41a808d87d633f2044c05f000a18fc0448eef01462994046898d1466170c06b89c7004707cc01140d7802a055a051c03d011202ac19480951dde0bc4002805f0c7e16c46728a6501b6028c61380311466090c13185c719be0164157807515622b1c3b58609045627c40ee89cc81470014046c26b1465022602f8005007a01f476d85e5059a29b4046801100320acc4c1405f800a017c03dc867153215fc0fe807a80bf001401e87ff01120a1c14f8cf11752017a044c03d0ffe00145cb8d0b0516339402fcab308fe155c2a785eb0d7900962bf822900f9001e02587fc800b00f400287ff00be0224143829f19e22ea46158d27156611fc04f827b04ae155c003802501e2028c52a815b0e2d028e0788a3304da0d0406f40259566299452a8ae0800f00f400287ff01120a1c14f8cf108fe155c693805f1856095c04f827b021e18c4003898d004a2a3c051826c8113017c01e80050ffe34246138d0b0ad618bc12b828b19ca06fc559847f1a02153c0448a5515c2036c73c8cfd081a00c437a881904762a3c67f80d719bd02260028a65047a219a02fc03d000a1ffc0448287053e33c45d481bf1566027c13d805f03c205a2044c03d000a1ffc5cb8d0b051633940df8ab3013e09ec0ae805f94aa017c0778e0e80bf00fc2558eed06b607d40be805f0111057601e80050ffe05740f0ca0310cd057601e80050ffe342c145816919c9056e136834701bf0904514817d1df1028e5d48333145209040f98b22800f00f4002810f0c2212ac136835d068e04944e48007050e0a7c67881bf0861001e002803d1a12309c6858d0319fe038c145881919ca001c06f4071850e0a7c678400580e22ba4002803d01463bbc19482f101560254038815b050e33bc612856f0062219c519826d089a00f41438c2504ae1c444c6814119d227244f8833303e600944e3415b90ce28cc01e8005184e028c777832905e2342403880db19ca23c466f831b0dfd00160388ae9014601c401e83290156025400288670dfe28cc03f8867007e039c07680ef1dde005430d864d0e46000c2c683f7138e16540bb400581463bbc03880ef0e2200f419482f11a12339431988671466090c1308cdf0c360abc3268ab1000a1d3c3ac81e10e422b0a001c54d0aae15640018abc814701c401e807d1db6028c0ad80f701ea07f4163415b807a01f476d80a5014621e40ae80f303b6056c77f834f058e057601e807d037e2aa40ae429187262c1a0b5c56f0561005e148801682bb00f403e8edb01460bbc433407d80fa0a1c14e8c5081bf06fc68040d7868e2722038ca6505fe299401e81a102ba01c421d80df053a306412b80d681bf00f40d08a651c1a3154613825701ba022c4d8835d068e0d6c13689b5134225e410f88fe80e3057401e81a101be0a1c14e8c5d183218cc12b80e31366022c038826c81bf00f40d08a651a06315461380df0c66095c4d9808b1d520d74092415d807a05ac01e8b9718aa0a246728edb014602940ae42f199fa0a1c67341a19a120a74631416b850e0a74628816b1db5050e02c859b04ae00c42b782fc80e3318c6288c5d18323b6c2f28019014a09f40a1864d0e460de41998305060e27240198c6718b215b40a0403d852e0a1414d8299007a068406d80711a8a2f946448ab308fe155c2a785eb0c9e1a7c2e78d35048609ac61e805907d6359c2be89e685a30fac6b34071834200f42bf807103fa3b1c03dce07078a081436585c880e3068406d803d050a0a5c03d8eef065234f4519826b04c630cc0388d2c80f715fc14b807b1db6179416680110032028c159808d0c0d0ace168880d0c7e03da0d0c03d05320a6c1428297034235145f28c89156611fc2ab854f0bd6193c2e78245869e29920d0c03d14ca0bfc14c829700f60b34635824515c2022c046c6371db6179455780a5056500f614d8297007a02340d080ef05f60cb41788ec7069e1c5a17dc1a115d20bc601e82c70343) (q (ReplayFast.packedGroup 6 0x33c04f898d01f607cc76e843504f203046fe80470dde04141bc85810cce38d202ec57d056e033c04f83bb007e018c076817902c6045c6628d7b08ee091a01ec02f05360a5c14280391a8a0a6464480051dc2027c1dd8015056a0adc2d2803d065a01741f58d6705da11bc05f812b00d23314082847d08ee067c2c0820b1b0235ec2e4874f0a2611b202ec015013e0ad415b803d065a0eec6ba805d000e359a02ec2a7013e101420b80bf1ae2360403485ed1bfa38746d881590baa04142888379033e16042dd403d807e09940318eed0172021a017c005005e3b8201ac14305ba0172017c02f05360a5c14280391a8a001415a8d830ae2094c14c8c89013e0eec00a8035007a359c025809301e203040c68e791d4e153c237818702fa0fbc1098027198a03fc27a40938096295c07d403d806a30f406d82b51b06094c1dd803d01e2024c02cc04700b1024e66282ed012611dc6b580451af50166109809d07dd00f601a82b51b06094c04f8d7501f607cc02c8405082e03046b88d81008e17b446e8cc5007a35ea02cc3d9022500d615b82b51b0615c4129809f0776005401f806302f203b407f8163022e33146bd80c1031a05d40dc803509e900f623b82ec805f0a6c14b8039053232241428d45007a043c0038d67000a0ad46c18253077601640174123938602e60f88122807b0a6c14b8039053232241428d45000e359c00282b51b06094c1dd803d005f30f46c180bf00d23314082802f10460bb43cc847d08ee1d8c6c08d7b0356095405c4105849a3312034c09f10ea069c0348162807b00f402cc29b052e0a1401c8d4505322974644403d852e00e414d8d831aea18cc1428d45053232243fe803f029230f201cc005002a00f42f280590c3a041455380390afe18f409d8dc901470744051415d82b606c453e415b85a60b544d2413b8c7e18f42bf8aa70c3a17941dd80150b4a08840938ebb131a05f405f4039820a001419480391dc103262c3870c8073005400283bb007a179402c80c9020a050414b809f09ba056c09d8d651ad218a4226809f09ba30e401780bf0ffa06340238039197d05062c3801d0c1500e62b880390f421e6c3be87651bae17d46b080451ab504ee14b803d020a027c06484dd02b601643208aa7000a18742f283bb002a04ec305801d05d21b9438c85ab024e18d475d8783031202fc20e82070a3d04ee09d8587007a041404f8aa702820dbc0be815d0181050608280c901e20164002841d0b0e153401e82b5052e027c26e815b154e0eec1f78213064a1f440e7823e82770164300803d000a087c14b8105013e032426e815b08762a9c05f87fd02fa011c09d8141039f0d5c1768355146d04ee0fb85f2819300147708059000a18743268abb007a041404f8aa70bca0a5c1dd8015056a000c30585690b0e1624064813b039e30ec6b28d731b0a00bc6e588eb09960a9c20b8d7f11ba35e423a865507c20fa43f1800b1541073e55d85e50c1616241dd8aa70c3a193415a8015000604ec04f80c90b0e15a43ac87551d5218a415681cf1abe30e46b4802f01c6079407d8e6b03e603040238cbf146e07820f2c9a5136226dc12c89ac83c300e44f384690f421e7c3ce800b0a92201c41d87b709ea1114341839105c9073e77883bb154e187432682b5002a000c09d809f01921d643aa8dcb11d6062450d81cf1cd60b2a0e7c7590e4602fc0e3c6710446063e0f88dc68277027c00a803f00c61ff401380c101da06040bb818f18423bd409d82948193090c0ad803f00c6032461080c0820b0014770800500b2187401e85e505320a5c1dd8015020a15fc31e85a5024e28843348c8b1906182c379813f1bb21c643528065183a00bc128849308ea11e463e88e9188d04762bf85e50b4a18fc03282650442173c140834d1dfd041602c8105089a041407b8261020a017e07b805f0009041614b8299190e094c00280590c3a00f42f283bb002a0414379874f0c022aec00e8c8b023a08d40a381350cd21c6464181c70dc631f20e3c73d07da00cc0e78c4683173af40a3411d852e0a6400a8005077600f42f2805908761804129821f0c3a261c54582d914fa19b475c8eb1151a28544e984ff190a1c140b78337152223fc534401d8c021d3c00e87030585041614b8299190e15c4129803d00b218a42f2810502d231f40c58c1d0c1615442c38c8b023a0bb43cd848108ea1d946238c830bea122463f418b800a016421d826104a6087c0a041698b12182a0a0c29905360a5c4c38a9305b229f43368eb9151a285439f8aef0a021c74198833f14d1041614b8299190e15c4129803d000a0ad410f80590c3a19346408ea90eaa1d640b481050316307401780e3028226c44d289b5134226dc63f81ef114a19bc18589af096a25e20c5c005052e0a64129826102d3320418c805f80823bc202cc03d0bca001400a8059019e022402f857f02af055c302405f838e0ca401e8aa7000a016406780db0bca0a5c1dd82b7031603bc0a280f10c0e056c379854d0b0e05a411882330426017c6b28c391ad232fc01780931ab60c2c2518d61039f11e4249405f83ce0a5c25b805e82d305a40e786c70672389a0c5c1c7065200f404f800500b2033c2f28297002a07841218235028a1bcc0f2821d01f639ac0f981e70c0e03040c5856900520d5c10b879f1076) (ReplayFast.packedGroup 6 0x24001843b065217c4055802f000a0eec56f81450cf21bcc01c80db019e121c74780571c0e002c303826f195e309c67e8d090b0e0aac01d82571a1a1ec43d78481001a20b43ed87ed0fd21f943b8883b0eca000433f885102a6265c2258b008073051422880bd017e07dc28c8e6901b2011c1528ef5154d002e004800515be19e4001814508760eec00a80cf090e3a3c07880571c0e181c55385870dca015410f80050d8a00f411882db15ae28f41ab8355064a2c144fb82e7065e23fc09b81df0f8e2c043c287511d4226e438c40038012001400180390c3a19e424b8e8b01da002a01cc0030012001456f8679092e19e401f8179077603b47478aa715ca060408a8e270289000e0028009000615fc2d2804d0c7a016c05f80d900c9000e0048329005e001402686290c3a19e40018c2719fa340c684803101c63b746e58e6900ea09e447584170072017c2658d070b0e011c46e8d0d195e3414240800d020e391c52d400380120134002861d0c9a1d64391867915763aa400a806d00be000c0078ef10c3a0eec1fb8edd1b9603640be81c711d501b60368291147901b61c7838d149501360048145009a02fc7048182809b0014778898d028a002456f80051d1e121c0c38e270c0e15340f383bb1b9623ac022804d0d9101a601780710131019630e80151cfa0664553817d1d75016e00a80cf00b6066202fc0bd0846030202dc61d1d16263475d8aa680b3033c243808880af03c402c4055819e0eec05b817d0f063bd40a683ef025e04c414a404d80da1c14254833b047e0d5c3554025805e32e414f8cae803b027c034878a8017187433c803f02f20eec00a8aa715ca0604099811500ca0de4391864c8013002c00e844d00110076005843b000a0024067802f0ffe0eec012821f003a31540268df70f861f8407a827303e607fc362803d04620b6c4fb8ad7160223fc1ab8b04809b001401787ff0012033c01281451c0e0984362401d805e1ffc03e8015000a002406780250056068406d829d003a309c12b805519fe0024002802f0ffe01f42f280cf0016009400e8df7053a10ac303858912122c4c16d8afc804b2b7c15f401d805e01f400282b70016002407980cf0ffe0eec00a8093087205140548e1d044e381c0c486c50bde389c08a812c80170024017807d0ffe00141dd801501ee002c00e861d023a394a00ec02f0ffe0094005c009000a033c07c81f30e2a03dc177802f002a068400e8c5518ba18cc4e3803d030a1874326872306f20bdc096800a807b29241c68b02803b00bc0d0829d1a06002407b80db0ffe02743198ad08017017c004c00b005e1ffc00e863d000a1874004829d007a315c2bf807d0bca0eec00a804d00ae049c2e185a500ee0a4a02bca210c6a0c9201ec02f00120a743ff800b0afe01f42f28005077600f460c801d0c3a18f402d80571b91016e00a85a5024e1944510866918ce317c23a80970d5a1a7a01ec02f00161ffc03e85e5000a0eec00a805b0c3a18f408e82bf007a2aba02dc01500563b8200ec02f0ffe0094005c005005e1ffc03e8009053a016c05985e50016315c2c488f7029605a430380110c820fd400e826d057e01de55f815c803b17942c480150dca19041f383bb003a2362005c0051dc200bc004829d18c615bc00a80050ffe01f402d80b31832095c2f283bb056e02c431486410282319c0058c59017217d2005c629006210ac1858c5b093a11240228c5f0caa11d41e487e30fda1f9440487710eca040c22d84590336311400584cd0d5a01dc6308151092102e642080b90fd619a41e4847518bd02e6018883d10821d8c3f5880107921fcc24e846f08ea31142358c5e81670014770802f00120a7463187ff00b627d462b856f00fa179400283bb002a024c62c80b10c52190405985f5107a21043b187eb0282319c6e287f307963112059c24302b6398404740b194de060a02dc02f00120a746318c5d0c66001402d8c1901c626cc30e8abb1d5202be4db838f134901d622186f480b70014778800501263b8202bca25007b074455f82e302b900260048ee1000900de136815c805715fc2f28156801300bc03e87ff0bca00242bf83f3005e1ffc03e85e5001215fc00a85a5024e001415b83bb00560c2c76e817b0dd2376406f818280573bc40024009805e01f400282b7056a31543ff85e5077600546848037184e095c06e802b001233f42c4803d02d2181c3148641028234342b6884f19fe16b42ed830b1d7a09c2004cc2701ba342412b8b9517320ab41ec80091a06015467f842b121226b202ac02b00b601d43b58763022100262b7802b01ba095c319841b07be16443f687e50012015c02a87750f761d9440180b305ca066c22381e3132e1c843ee8191038900de01787ff006e02764fa8cfc807b162401cc6071576182a01bc02f1a1201f400282b7056a31543ff85e5006e00e40498cff0b3210e40548227007a26b405884211302341c28880c909a627a44d7409384c2010201ec2dd015e05aa01cc24305a60b5416b89a51366023c3ad8e60805f0014017803d019e00e415f80878d9e049202ec72d002a00fc076807f02ce04641bc4039800a00f4017829b052e0a1401c8d450532322416880db0afa017461e832d010e0bac2d282b7019e0eec226806d042604140cf8a30810f017419685a5056e)))) (q (q (ReplayFast.packedGroup 6 0x3f4006405595b231141508cb8801b0d54000835704da08c410f837f102221bc02d800d00b2015202dcadd0cde2c0a006c2db001a2b5a02cc44b0439015e55782ba80ab2c0416d8b18809f3af4263401f87760ad400a83f503b6007c0a7404d83b61314086814f022e126a018c4ad098d00be39b837d0c6a1aaa008c2ad015a0eec140812f002100561b580a507e900461b581da801b1dec47f40098d821b3439b4001800200bc004800d002a16147028dbd002214d40cb827f04f617ac40283b70c9d00960528030802b00340178009002a00765198a5506a6049200ac04d001b0004017800d0b0a36f402a861d003a005415f81cb1d6e00ea00ec58500490036004802f00aa39b43ad823d0075002e54582d315f90026000802f0b1638cc4ea89f9001e0044004800b1db63a6c027863f108e016400680570039016601780010b160024027863f108e2754007800b1d36004476d89f91c660a1c14e8c1b18d2015e125808a809f002c03d8008804b390c1a28e4c8013000401789d5002227e4719804f00163b6c519804d1d8e00240458025003a092c006404d805e1dba005c001005e162c02a861d07762754008800f0606013401d800b0eb63adc00281cb0bbe1cdc73e82810dca182a026c61d13aa00444fc8e330b16121c026860a80ab00bc5628686809b3a3c3f08e2707e9010e0e681d901f500be0008267005d00e62ef860a8063100c160402f806200e407b834f005e0b1a01fc7290e6a191a01cc02f0072091201ecaff058a2b0201cc03904ce000201cc02f069e219c00082190046219c01ace87155100c6122802f9dc2096c000400b86060d4c09282bf05762afc0e8800b155d005600a80cf057e15cc0af80c30022010c31087e1150900b60b88108804b0a1c14e8c6918ea306c63980350592050a00ecd2d051231aa006cc3305123072005c72306f100264ea800f067e08e2002c5ab0a85000e290852502fe28e2000c0051dc20024005800d05e600bc00e800500120004034800b056e00b400680030c861694685800719fa00ec2e280bf004a103468085ed1c3a36c475d8e34805b003400080050012002c034802f000e007467e8d0b056e39b452a874f0eb200942fe841f163a1c845834025935a0b6457e400d805e000400e8d0b001600c4684862f00190076004800b005a0bcc000802f002a00140048069056a002c15b800707760074012802d0072098c01dc15b02c100e614f83bb1cda29543aa874f0eb2056c0368039007e018c0914039831a0b846938d15185600e4237847d099212fc6928195031d00e601d83c90fda0c443bf8d19025201140838d22805b002c0588002801700240018005019e002c15f80f10e4e0f140928e5306ae1b12005c003089a002a015c23f02ea04cc0ed400b8012000c078802b00160f1413187570ba100ae004800301e203bc00280cf01b60004034809f005e0eec00a802b184e342c68482570c5e2a3c1198163004a00b440c8cff08560c2c680817701822c4c025840d19f900ae00280fd0012000c07880ef000a033c00080690776005436282350466058c015804b016e01b44e382790436049c17c868480570eec067823302c608c415b809f002a0304104817502ee076c0dc830b052a10e45678e1c800700240008069013e000c01f80bd000a00ac0018009000201a404f80cf01da394c4ff82bf0e4e01741e286c4806f2014140402b8006002401f84ce80070014770800100d200bc00282b70006043c32581010e9e00ac0ad8037184e340c0718263130d00de14f8c2b1a3e038c057402b800a108c000806901b6000c15b864b0e9e04040878629001200bc0368c271a16340c04685750832110c4244003800600ac018c2630d0d00ae0018001005e18c4006c21f000a1a1c0c189b3046238341ae835b15ba2c6458f89fd11fe04dc0f689dd1ca1000e0028c9f0006002e13186c4800700040348005056a03ec0ee84231cd6327c10e802f0c62087c3628b19007a2c0c4fe8a4904621d2c56e83bf0cde04dc3ec8b1f0f921f1458a81a509662c5a000c009000a00043d2800b0572000c17f80390c7e00dc6e4400b9ca60162001c0050002002400a80030afe002c30e863d1b5a37242f280a3154d002e001857f0002001416f8a9d0575000e000800504da000c30e8ea91ca605746e440038002001402c86868003002400280150006002c000803f01de13743fe809b0cf239f456f400b8c7e00ac7344001805e0014000800b184e3424734802f00120ca467e8003000a00c422680bf031a187433c80bd008e32bc32083bb002a179455381411a1a120400682370fc633cc3b1837102220b3c39b400b8012000c0028001001639a40048003017e1904002861d002a2a9c0be8ebb009a0ba42d58146809b002455380030c82001430e80bf02fa3aec00a83bb0bca050415a8679017a011c007832b064a15dc1b8823f06ae1cdc35580550356013202ac003001200141dd861d0c8202fc33c80bd008e0ad455380150bca050419283710e6e05f475d832b0aee003c11f83570d5601541aa84a9087223ac1548dc080ab07dc026c4ad1de9002e30e86790c820eec00a80cf1d163b1c24380f100ae2a9c0a0800b016e05f477a83ef025e04c409982950649002e30e83bb002a01b430082e90b56066431a86848003) (q (ReplayFast.packedGroup 6 0x340f9800700020e6c00e803f00aa00cc00e810f089e00fc0068001140a02d405b81a3004a001c0008a3300be083c1aa8357025e131a00ec00d00020e9c0198a0503e600b43f0832b000e0074000402d800200341d3832b034600cc50281f3000e0076519805f043e0d040298a28801b00340198007003a0004189800d000e000401683a3146500b60168065006603dc22787e1001a001c000832b007a07f41ca833f1452238c5398a93142a296405d8a8c80cb07340ec80f4805b0034019800700020dfc0558e331dde00f41da8991072a0cfc1a981251d52113c0748ef9057a238c5398a93142a00b4546403d801a001c519400f8ece0cac00f837c801b00040038033062a017c10f820f00ca014c3b383a30e9e06ec3268647089e1c4c38787070c0217fc7148737024e01843348241001e033477c814b10da126c006803c80cb00cc032806b889a03da033c2ed01d50196000800700663be411e839d00be0cac4be405f862609b202ec723021501563e188b1130900ce01380070edd009e1a78026805307cc0db4027800e219a012c0f101d2076a003c0071cd1002600080090ea61c1c1dd82bb19da019c0194009840a2ae406a4007804e01541a4802700aa0d7c092800914aa001c343802700aa0d7c09281fb0052001c1dd8001019e020402f82bf1c56155c0c38281004a03e202ac007004e00a407e808e8053009c0148df70012001c02a87571cda1a1a02ac12514aa1a1a028c3c1042900a60138029017e0e84000402981fa009e003803b004e002411e4027800e1b1200cc345066a1d7c0ff81da802b187415680ad07761d540b78736801300042f2800700120e74385870707460fd400c8027002a1db2013c2ad015a0eec30e8601004e289200ac001073a0fd400c87070e160eec0dd8aaf000a1cda004c007000205141958009072a0fd419f80d280130024003803a80130cac0a28001002a001c1dd8e53001217a41394009819e001c0008009073607cc1fa8aa71dfe03d2004c14500521904729861d0002001c1dd83a906da1cdc19b800906c100a60a280070052013e02086fe8053051430e864d0eaa107406785e50c16161c2c585690c52000402885f104de108c73580f70752229c055836900520b4c5838b0105a628f4000837f0a023774084830f1052209c0e085a70f0e1eb40ce82ab04a6094461f89c1040230da014c0f708462ad400083a906d200a41b180cf1cd6229c06d8007055a0dfc0268a8d009e285c12c8a12809f14041c8830f150e0b9433e8070809b288c5448aa512ea2a6a019ce29047d009e39b8e2900c208fa003c0071cd1007e2f086e9024d001e00383411dc208d4245401182ca126c25284c6801b11bc0b2400780d209b415a82330462087c006861d00020dfc18a834f06ae0d5418b80110736013c0878e6d08761ce43ac805d004e00cc0038091003e0b6458080e10a6e20a43e28ad7160a39444fb401f803e269c4cf89ab11fe25da019c001001a18741368233056a0c54180834f062e00441cd83a700ba009c0278e6d0eb20d541ab8231077611bc0c6824300020dfc263806500aa00cc048811b00b608dc176804d01ba314a032c1b300c606a424d84a703b5009e15680ad07761fc40f980b70cf206cc0c380270a9e019202ec00d009e39b43ac83550449013e0008011074e17940b4801100020e6c5538315002a09b415a835706aa0c5c1d38e1d0bca013c039826d046a003430e83bb0002131c76e864100ba126c22f8461094a1bc439b405d877606b40ed806b0ff101462c48248809f003430e84c90eb207dc54b864c809b25e44d289b503a6268200fc6b100f90046000831706aa0d5c1a7830104da0ad41198231046a003415680ad0776013c0088e6d0e4a1c8c3ac874f04061d9c13c827706d6076c00f804d024e164c1f2805c809b19cc08b8461029d007e7368759099100460278355069e09b4006861d0022007c10187590a7a193200fc235055a02b415a82710b12000403a85e506aa08cc118800d0c3a0eec00f8357157a003200fc64102d23af41ce801e802300040368015009e0c5c1aa8357062a09b415a82330462003430e83bb00a201ec00887590c9a14f429c84b10099004618b835506ae0d3c18a8203002a0eec0ed85e5098e129c008849b04ee379203ec97b1376074c4d1407b800201d400a835506ae09b415a800d0c3a0eec264875914c21934262853d095a076a03ac70706da1d9a036c0bf009f003411e800d083a000418b835506ae0d3c180831504da0ad41198231046a187415680ad0776179403687c301ee190403a827102d21b7c02740758002005430e82ad015a0eec02884c900ea0ea40a3871300ef19a424d4075855a02b41dd827706da009c39b811f08c61194355406d80020d5418b835706020c541368329154e0d8c036800d0dfe11bc20e80db046218a412182ad00020dfc0228aa909363a1c2718275005215a403882e50e4227ec58d81d315b501c63d987b90f6a1ef43f5879b07c2085c68b8cf510161dda036c00d06aa1074112406986260002006c00106260032031c36b00c5019608b87ce80c7068c1d440618d4e1a94093405f855a02b41dd827706d604c40ed400d869e00340c1405d8022131a02dc12100c100361ab800d024a2ab411a823109150166212811e801b) (ReplayFast.packedGroup 6 0x34c00f40218016001c2e8801700d2029c00980190016001c0008805072a0cfc00dc281144a169406940198016000c2f34017800e1b3c00b8e690002004c003800b100a0e540c340178006002c25580e50027000c005803a8023288403b400b800e002c1318ee08017000c122400594ca000e003800100060044002800f0026002c4064013876a1d5c35f8020801f15fc53c8e3b0e162b9c1da800e800b00640678007002e004c001801100360afc2d28e2b069a004c0018017000e0064008801b0776001430680a700023bfc00fca270c9d00660028007002e183405380130022000c000880d00660ed400d864e802f001400b8df70022000c3624017800a019400980110006001c000880d03fa03d418986bf0196029c0cb83c28027001c00880030ba10046001804f000a01aa007c01314f100160028351000a07e400380030002003c40686cf077604942e58ae71d1e061c2d28649018e0dac1b481bc801f00140fc8003000e000400f83bb019e3a2c30e8865013e005c1b580368017121c4ef40058002001c001800f001600143678010802f0eec74780c70c9d004609285cb1d1e19e4117400b801e03f4002800f000e000c00086cf019e0eec0928ae706c23a3c19b80c700c6006439b4005801e127c1dd8003000e00047458e530c3a031c04f864f000a15fc243863f1bb20fd41108061193e0d82002c0010006003c1dd80cf093e394c745809f000e16943248011018e187477c800b000a1d3c39b401183e6068c05b86530055002e000800f0776001c30e8e8b018e193c7298317013e03040258047083a1324005849b008a1bfa005c00f0776001c30e80011d16031c327841d098e1274264846f019e394c2d280031df208fc0288317000a1cdc39c809f0182011c0f48629055a37fc05584e30906005c169800107520d8c453837f160e002c4fb8a3d16022c142fe81c30212004441481c104a231da00bc00107520d8c453800301b60dfc02680230e422a1c53f89d105ca17f418680170f65008e00385b100020dfc5418aa3152a0efc18e85fd0fae1c7470940218bbe277a007c0070d9e000c00785d1000d004e1518df2801f001c00180010046003c19486bf0b8218dc31e857f1bfe02ac1a983150042004c09e8038801f000400780b5034602dc0f98003140a00841b08133077217ba007c00f076a001c011863d00060034000400f8046000418a800e804711340038023010e20fa011ca09004a000c0038001004e0494011864b0602169474f8a2f0e9e26340f9802c804f1b3c003402380062904000812502aa192c1808a3b0e721c940f58022804b000c0038001018e20ac23f8ab30c9e2012011c003148228d41b080070b6200044f5833d00461a6c454402380460b4c30b402394be0b14540401f800628ca007c0070afe000c40686370c7a00846ff80ab00020fac009800d0b82003c2ff80d6801f15fc31b83a90c161bb4327400d8afe20142e782a30c15000e1a78355000e1b3c0018125155a098c003400390ce001c2e38001001a003c0d985b7098e000c1f581af00f202d405b81f3003e01fc073803d0271007e011800f801a001c2e381250b8a170c00089e3004a18fc31e800f098e13142db886103261d9c00f81671319003e135863d0c7e3be44f185c50b86010c4c68027155a3bbc180802f001d0096003826b001a000401480070b8e04941318aad00020c04012402f82e6062a00fc01f073a092400782f5005d009e31e85c50b86009c3b3813f0315009e00f80271bb100a63b3874f0519009e0bd86a9048209e4745402581a211342ca8a09131a187c1be401d803e3af200bc7bd1012005c32a802508b6041c65e401799aa202c6ab401199f634ac0128d228007003400380010c1a0124001844f0b6e07fc02188a903660072001c001000e003418f80490642171c09280170c7e131c26480110005005e003800d0b8e049400b402588ce0a3c3e640178c1a010c02489f103e61654060401189460fac24d81b30069000e024883907d6171418f825f0c1a0c8410685c30b8e190c001802500de1ccc1db872f00221f5405a8de90ecd000e26484c703ae00c409784a70e6e028405a849b026a000a006c007001a098c729400d800e003407b863f089e171c03484c908de029c0df8a4d0486005c033805a802f001c00680f70c86171c0928065000218fc05380330e6e06fc22784c90fc2131c25284e1062e0c542468e370052005a008c309063e01640b6400d84d6001e00680111d320044003800d00821bfc3b74011800e09141ab8125001a020c03f8085004e001c0008011140603b407780e71dde017432687290eb21d3c263803f0ece20e402f403f816a15840bb401186ae04940068083010a009c00080530e9e191c326870f0e261c1c227814b098e01540088879007d0046042864d089e191c041814b0e6e0c54008405589921c4c387820d04ba0c7c24d8011094611842d78146802f005c0da829b05323292029c053047a009a029c027000e014c0df8aa880a70d5c09280270002014c3b380550e46190438a805f86020df202ac44d0c99014e01381f304d100fe01f82850512025201fcb9105322d9a01ec98b015900ce2f58032803b1ae4060400d800e00342f3834f003900ce1b6827c805b0df41d4401d801a001c532400d8066))) (q (ReplayFast.packedGroup 3 0x460028013000e15fc0008011002a36b43678e42802300140038019000e170c2e38011000a0eec00986370c7a18fc2bf8003018a1794093801d0646098c00b8dc91176072c00f40118006004401d40158c6e15fc2f2801506da015c00d83451c8500561dd863d0afe00543408e4a8023001400380110033098c6d64011800e170c2e380050776004c31b863d0c7e15fc00180c500021794093801d0032004426484c50a7e072445d401d877618dc31e863f0afe036476e801d1435007e29f84c6803315742bf8842802f075432482be8027002c00186870026008400c83bb002e002c00380010c3a170418980a70696) (q (ReplayFast.packedGroup 1 0x36009800705be00160088001000a001c1da80130c7a1b3c0064011869e001600083150022001400980070afe000400b80151b5a0d64721401786aa) (ReplayFast.packedGroup 0 0x1000e000c009857f000a002c255876d001e00341a58a9d0011))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22859 : (runProg 6 (evenMask 217) (s22859,get4 s22859 0) p22859).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h36 h86 h88 h90 h92 h100 h102 h103 h108
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u103 (R u79 Z2447 79) 103) 127)
  have good : Claims4 f s22859 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3677,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z794 79),(R Z5027 u102 102),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1897 u39 39),Z6626,(R Z1897 u39 39),(R Z1897 u39 39)⟩,Z2790⟩,⟨⟨Z178,Z3976,Z178,Z178⟩,⟨(R Z1074 u86 86),Z5262,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2156,Z6985,Z2156,Z2156⟩,(R Z2989 u26 26)⟩,⟨⟨(R u1 Z408 1),Z4344,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u92 (R u90 Z1315 90) 92),(R (R Z5713 u36 36) u100 100),(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨Z2364,Z7240,Z2364,Z2364⟩,Z3203⟩,⟨⟨(R u79 Z656 79),(R (R Z4758 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u22 Z1502 22),Z6134,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2569 113),Z7728,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3739,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z922,Z5071,Z922,Z922⟩,⟨Z1942,Z6731,Z1942,Z1942⟩,(R u127 Z2847 127)⟩,⟨⟨(R u65 Z227 65),Z4052,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 (R u22 Z1092 22) 24),Z5307,(R u24 (R u22 Z1092 22) 24),(R u24 (R u22 Z1092 22) 24)⟩,⟨(R Z2214 u44 44),Z7024,(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u127 Z3050 127)⟩,⟨⟨Z459,Z4492,Z459,Z459⟩,⟨(R u90 Z1332 90),(R (R Z5787 u36 36) u100 100),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R Z2398 u102 102),Z7277,(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u63 Z3247 63)⟩,⟨⟨Z702,(R (R Z4828 u36 36) u100 100),Z702,Z702⟩,⟨(R u90 Z1538 90),Z6206,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2622 113),Z7817,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3799,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z969,Z5145,Z969,Z969⟩,⟨Z2050,Z6880,Z2050,Z2050⟩,Z2899⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4140,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1181,(R (R Z5466 u36 36) u100 100),Z1181,Z1181⟩,⟨(R u108 (R Z2290 u100 100) 108),Z7124,(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,(R u108 (R u92 Z3107 92) 108)⟩,⟨⟨(R u79 Z544 79),(R (R Z4584 u36 36) u100 100),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u92 (R u90 Z1422 90) 92),Z5919,(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨(R u49 Z2509 49),Z7437,(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u15 Z731 15),Z4908,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u92 Z1644 92),Z6342,(R u92 Z1644 92),(R u92 Z1644 92)⟩,Z2678,Z3572⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3868,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u92 Z1004 92),Z5218,(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z2112,Z6913,Z2112,Z2112⟩,(R u113 Z2940 113)⟩,⟨⟨(R u24 Z370 24),Z4210,(R u24 Z370 24),(R u24 Z370 24)⟩,⟨(R u24 Z1200 24),(R Z5622 u102 102),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R Z2347 u111 111),Z7185,(R Z2347 u111 111),(R Z2347 u111 111)⟩,(R u127 Z3152 127)⟩,⟨⟨(R u92 Z605 92),Z4696,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u92 Z1445 92),Z6030,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u113 Z2536 113),Z7691,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3317⟩,⟨⟨(R u15 Z760 15),Z4954,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1736 u36 36),Z6522,(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u113 Z2731 113),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3697,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5054,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1928,Z6670,Z1928,Z1928⟩,(R (R Z2803 u86 86) u102 102)⟩,⟨⟨(R Z189 u100 100),Z3984,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u24 (R u22 Z1079 22) 24),Z5267,(R u24 (R u22 Z1079 22) 24),(R u24 (R u22 Z1079 22) 24)⟩,⟨(R u108 Z2166 108),Z6990,(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R u90 Z3007 90)⟩,⟨⟨(R u1 Z420 1),Z4360,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u90 Z1319 90),(R Z5722 u102 102),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2368,Z7245,Z2368,Z2368⟩,Z3217⟩,⟨⟨(R u79 Z660 79),Z4781,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u22 Z1509 22),Z6158,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2573 113),Z7741,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3456⟩⟩,⟨⟨⟨Z35,Z3760,Z35,Z35⟩,⟨Z935,Z5098,Z935,Z935⟩,⟨Z1950,Z6761,Z1950,Z1950⟩,Z2859⟩,⟨⟨(R u65 Z239 65),Z4064,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u22 Z1096 22),Z5311,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u108 Z2223 108),Z7034,(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u127 Z3063 127)⟩,⟨⟨(R Z484 u26 26),Z4508,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1355,(R Z5811 u102 102),Z1355,Z1355⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7291,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3252 127)⟩,⟨⟨Z711,Z4856,Z711,Z711⟩,⟨(R Z1550 u86 86),Z6226,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2634 113),Z7849,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3830,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z974,(R (R Z5154 u36 36) u100 100),Z974,Z974⟩,⟨(R u103 Z2064 103),Z6897,(R u103 Z2064 103),(R u103 Z2064 103)⟩,(R Z2908 u88 88)⟩,⟨⟨(R u15 Z314 15),(R Z4156 u102 102),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u24 (R u22 Z1186 22) 24),(R (R Z5472 u36 36) u100 100),(R u24 (R u22 Z1186 22) 24),(R u24 (R u22 Z1186 22) 24)⟩,⟨(R u108 (R Z2294 u100 100) 108),Z7131,(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,(R u108 Z3114 108)⟩,⟨⟨(R u79 Z555 79),(R Z4604 u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u92 Z1426 92),Z5954,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u49 Z2515 49),Z7472,(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u79 Z743 79),Z4918,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6414,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R Z2694 u100 100),Z3579⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3876,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1012,(R (R Z5237 u36 36) u100 100),Z1012,Z1012⟩,⟨Z2131,Z6917,Z2131,Z2131⟩,(R u113 Z2952 113)⟩,⟨⟨Z383,Z4237,Z383,Z383⟩,⟨Z1248,Z5656,Z1248,Z1248⟩,⟨Z2351,Z7193,Z2351,Z2351⟩,(R u127 Z3163 127)⟩,⟨⟨(R u108 Z609 108),Z4712,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1478,Z6050,Z1478,Z1478⟩,⟨Z2541,Z7696,Z2541,Z2541⟩,Z3325⟩,⟨⟨(R u15 Z764 15),Z4960,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z1760 u100 100) u102 102),Z6530,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,(R u113 Z2743 113),Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3706,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5061,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1932,Z6702,Z1932,Z1932⟩,(R u63 Z2808 63)⟩,⟨⟨(R Z193 u100 100),Z4006,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R u22 Z1083 22),(R (R Z5275 u36 36) u100 100),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u108 Z2175 108),Z6997,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3018⟩,⟨⟨(R u65 Z440 65),Z4444,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1324 90),Z5752,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2381,Z7251,Z2381,Z2381⟩,Z3222⟩,⟨⟨Z680,Z4802,Z680,Z680⟩,⟨Z1516,Z6174,Z1516,Z1516⟩,⟨(R u113 Z2577 113),Z7764,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3764,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z948,(R Z5118 u102 102),Z948,Z948⟩,⟨(R (R u103 Z2024 103) u111 111),Z6777,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,(R u24 Z2875 24)⟩,⟨⟨(R u22 Z267 22),(R Z4088 u102 102),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u24 Z1135 24),(R (R Z5454 u36 36) u100 100),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨(R u108 Z2269 108),Z7043,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3082⟩,⟨⟨Z507,Z4544,Z507,Z507⟩,⟨(R Z1366 u28 28),(R Z5816 u102 102),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2476 u44 44),Z7343,(R Z2476 u44 44),(R Z2476 u44 44)⟩,(R u127 Z3257 127)⟩,⟨⟨Z715,(R (R Z4864 u36 36) u100 100),Z715,Z715⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6286,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z2647,Z3533⟩⟩,⟨⟨⟨Z87,Z3848,Z87,Z87⟩,⟨(R u24 Z982 24),Z5188,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R (R Z2082 u100 100) u102 102),Z6902,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,Z2912⟩,⟨⟨(R u103 (R u79 Z335 79) 103),Z4176,(R u103 (R u79 Z335 79) 103),(R u103 (R u79 Z335 79) 103)⟩,⟨(R u24 Z1192 24),(R Z5589 u102 102),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2319,Z7150,Z2319,Z2319⟩,Z3124⟩,⟨⟨Z565,Z4652,Z565,Z565⟩,⟨(R u92 (R u90 Z1432 90) 92),Z5978,(R u92 (R u90 Z1432 90) 92),(R u92 (R u90 Z1432 90) 92)⟩,⟨(R u113 Z2527 113),Z7585,(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u79 Z748 79),Z4926,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6434,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z2698 u100 100),Z3596⟩⟩,⟨⟨⟨Z141,Z3881,Z141,Z141⟩,⟨(R u22 Z1025 22),Z5247,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2141,Z6935,Z2141,Z2141⟩,(R u113 Z2958 113)⟩,⟨⟨Z394,Z4244,Z394,Z394⟩,⟨(R Z1259 u26 26),Z5689,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2355,Z7200,Z2355,Z2355⟩,Z3175⟩,⟨⟨(R u15 Z621 15),Z4732,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1491,Z6078,Z1491,Z1491⟩,⟨(R u49 Z2545 49),Z7710,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3359⟩,⟨⟨(R u79 Z785 79),Z4965,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R Z1786 u36 36) u39 39),Z6558,(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,Z2753,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3722,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u90 Z904 90),Z5066,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z1936,Z6714,Z1936,Z1936⟩,(R u127 Z2837 127)⟩,⟨⟨Z218,Z4028,Z218,Z218⟩,⟨(R u24 (R u22 Z1088 22) 24),(R Z5283 u102 102),(R u24 (R u22 Z1088 22) 24),(R u24 (R u22 Z1088 22) 24)⟩,⟨Z2180,Z7009,Z2180,Z2180⟩,(R u63 Z3025 63)⟩,⟨⟨(R u65 Z449 65),Z4468,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u92 (R u90 Z1328 90) 92),(R (R Z5783 u36 36) u100 100),(R u92 (R u90 Z1328 90) 92),(R u92 (R u90 Z1328 90) 92)⟩,⟨Z2390,Z7263,Z2390,Z2390⟩,Z3226⟩,⟨⟨Z694,Z4809,Z694,Z694⟩,⟨Z1530,Z6191,Z1530,Z1530⟩,⟨(R u49 Z2597 49),Z7793,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3773,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z964,Z5131,Z964,Z964⟩,⟨(R (R u103 Z2029 103) u111 111),Z6829,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,Z2888⟩,⟨⟨(R Z294 u86 86),Z4120,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1176 u88 88),Z5461,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2275 108),Z7051,(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R (R Z3097 u28 28) u44 44)⟩,⟨⟨(R u15 Z519 15),(R (R Z4568 u36 36) u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1381,Z5872,Z1381,Z1381⟩,⟨(R u108 Z2491 108),Z7394,(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3264⟩,⟨⟨Z720,(R Z4873 u102 102),Z720,Z720⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6314,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R Z2670 u36 36),Z3550⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3860,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z994 u28 28),(R (R Z5212 u36 36) u100 100),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z2104,Z6908,Z2104,Z2104⟩,(R u49 Z2926 49)⟩,⟨⟨(R u103 (R u79 Z346 79) 103),Z4196,(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨(R u24 (R u22 Z1196 22) 24),Z5601,(R u24 (R u22 Z1196 22) 24),(R u24 (R u22 Z1196 22) 24)⟩,⟨(R Z2342 u111 111),Z7168,(R Z2342 u111 111),(R Z2342 u111 111)⟩,(R u63 Z3128 63)⟩,⟨⟨Z593,Z4676,Z593,Z593⟩,⟨(R u92 (R u90 Z1436 90) 92),Z6006,(R u92 (R u90 Z1436 90) 92),(R u92 (R u90 Z1436 90) 92)⟩,⟨(R u113 Z2531 113),Z7629,(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u79 Z754 79),Z4934,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1712,Z6494,Z1712,Z1712⟩,(R u49 Z2707 49),Z3616⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3886,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1064,Z5255,Z1064,Z1064⟩,⟨Z2146,Z6968,Z2146,Z2146⟩,Z2968⟩,⟨⟨(R Z403 u88 88),(R (R Z4330 u36 36) u100 100),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u90 Z1268 90),Z5702,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2360,Z7224,Z2360,Z2360⟩,Z3196⟩,⟨⟨(R u79 Z645 79),(R (R Z4741 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1496,Z6110,Z1496,Z1496⟩,⟨(R u49 Z2549 49),Z7720,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3412⟩,⟨⟨(R u79 Z789 79),Z5008,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1879,Z6578,Z1879,Z1879⟩,(R u22 Z2768 22),Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3690,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z810,(R Z5028 u102 102),Z810,Z810⟩,⟨(R Z1922 u102 102),Z6658,(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R Z2800 u102 102)⟩,⟨⟨Z179,Z3978,Z179,Z179⟩,⟨Z1075,Z5264,Z1075,Z1075⟩,⟨(R u108 Z2163 108),Z6986,(R u108 Z2163 108),(R u108 Z2163 108)⟩,(R Z2990 u26 26)⟩,⟨⟨(R u1 Z411 1),Z4348,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u92 (R u90 Z1316 90) 92),(R (R Z5714 u36 36) u100 100),(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,⟨Z2365,Z7241,Z2365,Z2365⟩,Z3208⟩,⟨⟨(R u79 Z657 79),Z4769,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1503,Z6138,Z1503,Z1503⟩,⟨(R u113 Z2570 113),Z7730,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z925,Z5072,Z925,Z925⟩,⟨Z1943,Z6748,Z1943,Z1943⟩,(R u127 (R u103 Z2849 103) 127)⟩,⟨⟨(R u65 Z232 65),Z4053,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u22 Z1093 22),Z5308,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R u108 Z2217 108),Z7025,(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u127 Z3056 127)⟩,⟨⟨Z460,Z4496,Z460,Z460⟩,⟨(R u90 Z1333 90),(R (R Z5788 u36 36) u100 100),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R Z2399 u102 102),Z7281,(R Z2399 u102 102),(R Z2399 u102 102)⟩,(R u127 Z3248 127)⟩,⟨⟨Z705,Z4834,Z705,Z705⟩,⟨(R u90 Z1539 90),Z6210,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2623 113),Z7832,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3800,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z970,Z5146,Z970,Z970⟩,⟨(R (R Z2053 u36 36) u39 39),Z6881,(R (R Z2053 u36 36) u39 39),(R (R Z2053 u36 36) u39 39)⟩,Z2902⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4144,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u24 (R u22 Z1183 22) 24),(R (R Z5469 u36 36) u100 100),(R u24 (R u22 Z1183 22) 24),(R u24 (R u22 Z1183 22) 24)⟩,⟨(R u108 Z2291 108),Z7125,(R u108 Z2291 108),(R u108 Z2291 108)⟩,Z3108⟩,⟨⟨(R u79 Z545 79),(R (R Z4588 u36 36) u100 100),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u92 (R u90 Z1423 90) 92),Z5931,(R u92 (R u90 Z1423 90) 92),(R u92 (R u90 Z1423 90) 92)⟩,⟨(R u49 Z2511 49),Z7441,(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u15 Z736 15),Z4910,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u92 Z1645 92),Z6346,(R u92 Z1645 92),(R u92 Z1645 92)⟩,Z2680,Z3574⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3873,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u92 Z1005 92),Z5219,(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨Z2113,Z6914,Z2113,Z2113⟩,(R u113 Z2943 113)⟩,⟨⟨(R u24 Z372 24),Z4212,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u24 Z1202 24),Z5647,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2348,Z7186,Z2348,Z2348⟩,(R u127 Z3153 127)⟩,⟨⟨(R u108 Z606 108),Z4700,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1447,Z6034,Z1447,Z1447⟩,⟨(R u113 Z2537 113),Z7693,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3318⟩,⟨⟨(R u15 Z761 15),Z4955,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1737,Z6525,Z1737,Z1737⟩,(R u113 Z2732 113),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3701,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5055,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1929,Z6690,Z1929,Z1929⟩,(R (R Z2804 u86 86) u102 102)⟩,⟨⟨(R Z190 u100 100),Z3992,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u24 (R u22 Z1080 22) 24),(R (R (R Z5268 u36 36) u100 100) u102 102),(R u24 (R u22 Z1080 22) 24),(R u24 (R u22 Z1080 22) 24)⟩,⟨Z2168,Z6991,Z2168,Z2168⟩,(R u90 Z3009 90)⟩,⟨⟨(R u1 Z426 1),Z4424,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1320 90),(R Z5724 u102 102),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2377,Z7246,Z2377,Z2377⟩,Z3218⟩,⟨⟨Z669,Z4782,Z669,Z669⟩,⟨Z1510,Z6162,Z1510,Z1510⟩,⟨(R u113 Z2574 113),Z7744,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3761,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z938,Z5099,Z938,Z938⟩,⟨(R u103 Z2004 103),Z6762,(R u103 Z2004 103),(R u103 Z2004 103)⟩,Z2860⟩,⟨⟨Z247,Z4076,Z247,Z247⟩,⟨(R u22 Z1101 22),Z5436,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u108 Z2224 108),Z7035,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3068⟩,⟨⟨(R Z485 u26 26),Z4512,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1356,(R Z5812 u102 102),Z1356,Z1356⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7292,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3253 127)⟩,⟨⟨Z712,Z4857,Z712,Z712⟩,⟨Z1553,Z6230,Z1553,Z1553⟩,⟨(R u113 Z2635 113),Z7851,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3514⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3842,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z976 24),(R (R Z5156 u36 36) u100 100),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u103 Z2065 103),Z6898,(R u103 Z2065 103),(R u103 Z2065 103)⟩,(R Z2909 u88 88)⟩,⟨⟨(R u79 Z328 79),Z4164,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u24 Z1187 24),(R Z5478 u102 102),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2295,Z7133,Z2295,Z2295⟩,(R u92 Z3115 92)⟩,⟨⟨(R u79 Z556 79),(R Z4608 u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u92 Z1427 92),Z5958,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u49 Z2524 49),Z7484,(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u79 Z744 79),Z4920,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6418,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2695,Z3589⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3878,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u92 Z1016 92),(R Z5238 u102 102),(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨Z2133,Z6921,Z2133,Z2133⟩,(R u113 Z2953 113)⟩,⟨⟨Z386,Z4239,Z386,Z386⟩,⟨Z1251,Z5662,Z1251,Z1251⟩,⟨Z2352,Z7195,Z2352,Z2352⟩,(R u127 Z3164 127)⟩,⟨⟨(R u108 (R u92 Z611 92) 108),Z4716,(R u108 (R u92 Z611 92) 108),(R u108 (R u92 Z611 92) 108)⟩,⟨Z1481,Z6058,Z1481,Z1481⟩,⟨(R u49 Z2542 49),Z7703,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3351⟩,⟨⟨(R u15 Z765 15),Z4962,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6534,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R u113 Z2744 113),Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3716,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5062,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1933,Z6706,Z1933,Z1933⟩,(R u63 Z2815 63)⟩,⟨⟨Z194,(R (R Z4012 u36 36) u100 100),Z194,Z194⟩,⟨(R u22 Z1084 22),(R (R Z5276 u36 36) u100 100),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R u108 Z2177 108),Z6998,(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R u63 Z3019 63)⟩,⟨⟨(R u65 Z441 65),Z4448,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u92 (R u90 Z1325 90) 92),(R (R (R Z5758 u36 36) u100 100) u102 102),(R u92 (R u90 Z1325 90) 92),(R u92 (R u90 Z1325 90) 92)⟩,⟨Z2384,Z7254,Z2384,Z2384⟩,Z3223⟩,⟨⟨Z683,(R (R Z4803 u36 36) u100 100),Z683,Z683⟩,⟨(R u22 Z1520 22),Z6182,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2593,Z7765,Z2593,Z2593⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3765,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z949,Z5124,Z949,Z949⟩,⟨(R (R u103 Z2025 103) u111 111),Z6782,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,(R u24 Z2878 24)⟩,⟨⟨Z269,Z4096,Z269,Z269⟩,⟨Z1148,Z5457,Z1148,Z1148⟩,⟨(R u108 Z2271 108),Z7046,(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R Z3092 u44 44)⟩,⟨⟨Z512,Z4550,Z512,Z512⟩,⟨(R u92 Z1369 92),Z5869,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R Z2477 u44 44),Z7346,(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R u127 Z3259 127)⟩,⟨⟨Z717,(R (R Z4865 u36 36) u100 100),Z717,Z717⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6298,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z2652,Z3545⟩⟩,⟨⟨⟨Z88,Z3854,Z88,Z88⟩,⟨(R u24 Z983 24),Z5190,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2083,Z6904,Z2083,Z2083⟩,(R u49 Z2914 49)⟩,⟨⟨(R u79 Z340 79),Z4178,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u24 (R u22 Z1193 22) 24),Z5591,(R u24 (R u22 Z1193 22) 24),(R u24 (R u22 Z1193 22) 24)⟩,⟨Z2326,Z7159,Z2326,Z2326⟩,(R u63 Z3125 63)⟩,⟨⟨Z576,Z4660,Z576,Z576⟩,⟨(R u92 (R u90 Z1433 90) 92),Z5986,(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨(R u113 Z2528 113),Z7586,(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u79 Z749 79),(R (R Z4927 u36 36) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6438,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z2699 u100 100),Z3613⟩⟩,⟨⟨⟨Z158,Z3882,Z158,Z158⟩,⟨(R u22 Z1031 22),(R (R Z5248 u36 36) u100 100),(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z2142,Z6936,Z2142,Z2142⟩,Z2961⟩,⟨⟨Z397,Z4320,Z397,Z397⟩,⟨(R Z1260 u26 26),Z5691,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2356,Z7216,Z2356,Z2356⟩,Z3177⟩,⟨⟨(R u15 Z622 15),Z4734,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1493,Z6094,Z1493,Z1493⟩,⟨(R u49 Z2546 49),Z7715,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3366⟩,⟨⟨(R u79 Z786 79),Z4990,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1788 u36 36) u39 39),Z6562,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,Z2756,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3733,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 Z905 90),Z5067,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1937,Z6716,Z1937,Z1937⟩,(R u127 (R u103 Z2840 103) 127)⟩,⟨⟨(R u65 Z221 65),Z4032,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 (R u22 Z1089 22) 24),(R Z5284 u102 102),(R u24 (R u22 Z1089 22) 24),(R u24 (R u22 Z1089 22) 24)⟩,⟨Z2187,Z7012,Z2187,Z2187⟩,(R u63 Z3037 63)⟩,⟨⟨(R u65 Z450 65),Z4470,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u92 (R u90 Z1329 90) 92),(R (R Z5784 u36 36) u100 100),(R u92 (R u90 Z1329 90) 92),(R u92 (R u90 Z1329 90) 92)⟩,⟨Z2393,Z7270,Z2393,Z2393⟩,Z3227⟩,⟨⟨Z695,Z4810,Z695,Z695⟩,⟨(R u90 Z1532 90),Z6194,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2598 49),Z7801,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3774,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z965,Z5137,Z965,Z965⟩,⟨Z2030,Z6836,Z2030,Z2030⟩,Z2891⟩,⟨⟨(R Z295 u102 102),Z4122,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1177 u88 88),Z5462,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2278 108),Z7078,(R u108 Z2278 108),(R u108 Z2278 108)⟩,Z3099⟩,⟨⟨(R u15 Z531 15),(R (R Z4572 u36 36) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1382,Z5879,Z1382,Z1382⟩,⟨(R u108 Z2492 108),Z7395,(R u108 Z2492 108),(R u108 Z2492 108)⟩,(R u63 Z3265 63)⟩,⟨⟨Z721,Z4899,Z721,Z721⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6326,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R Z2671 u36 36),Z3551⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3861,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u92 Z998 92),(R Z5213 u102 102),(R u92 Z998 92),(R u92 Z998 92)⟩,⟨Z2107,Z6909,Z2107,Z2107⟩,(R u49 Z2927 49)⟩,⟨⟨Z353,Z4201,Z353,Z353⟩,⟨(R u24 (R u22 Z1197 22) 24),(R (R Z5613 u36 36) u100 100),(R u24 (R u22 Z1197 22) 24),(R u24 (R u22 Z1197 22) 24)⟩,⟨(R Z2343 u111 111),Z7169,(R Z2343 u111 111),(R Z2343 u111 111)⟩,(R u63 Z3138 63)⟩,⟨⟨(R u92 Z599 92),Z4680,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u92 Z1437 92),Z6014,(R u92 Z1437 92),(R u92 Z1437 92)⟩,⟨(R u113 Z2532 113),Z7688,(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R u127 Z3299 127)⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z4935,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1729,Z6498,Z1729,Z1729⟩,(R u49 Z2718 49),Z3617⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3902,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R Z1070 u86 86),Z5256,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2153,Z6969,Z2153,Z2153⟩,Z2976⟩,⟨⟨(R Z404 u88 88),(R (R Z4332 u36 36) u100 100),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1273,Z5705,Z1273,Z1273⟩,⟨Z2361,Z7225,Z2361,Z2361⟩,Z3198⟩,⟨⟨(R u79 Z646 79),Z4747,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1497,Z6118,Z1497,Z1497⟩,⟨(R u49 Z2550 49),Z7721,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3417⟩,⟨⟨(R u79 Z790 79),(R (R Z5017 u36 36) u100 100),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1881,Z6586,Z1881,Z1881⟩,(R u22 Z2769 22),Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3691,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5048,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1925,Z6662,Z1925,Z1925⟩,(R Z2801 u86 86)⟩,⟨⟨Z184,Z3980,Z184,Z184⟩,⟨(R u24 (R u22 Z1077 22) 24),Z5265,(R u24 (R u22 Z1077 22) 24),(R u24 (R u22 Z1077 22) 24)⟩,⟨(R u108 Z2164 108),Z6988,(R u108 Z2164 108),(R u108 Z2164 108)⟩,(R u90 Z2998 90)⟩,⟨⟨(R u1 Z414 1),Z4352,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u92 (R u90 Z1317 90) 92),(R (R Z5715 u36 36) u100 100),(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨Z2366,Z7242,Z2366,Z2366⟩,Z3211⟩,⟨⟨(R u79 Z658 79),Z4773,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1504,Z6146,Z1504,Z1504⟩,⟨(R u113 Z2571 113),Z7731,(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3758,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z926,Z5089,Z926,Z926⟩,⟨Z1944,Z6749,Z1944,Z1944⟩,(R u127 Z2850 127)⟩,⟨⟨(R u65 Z237 65),Z4055,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u22 Z1094 22),Z5309,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R u108 Z2218 108),Z7032,(R u108 Z2218 108),(R u108 Z2218 108)⟩,(R u127 Z3057 127)⟩,⟨⟨Z472,Z4500,Z472,Z472⟩,⟨(R u90 Z1339 90),(R Z5807 u102 102),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R Z2400 u102 102),Z7288,(R Z2400 u102 102),(R Z2400 u102 102)⟩,(R u127 Z3249 127)⟩,⟨⟨Z706,(R (R Z4849 u36 36) u100 100),Z706,Z706⟩,⟨Z1542,Z6218,Z1542,Z1542⟩,⟨(R u113 Z2624 113),Z7838,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3823,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z971 24),(R (R Z5152 u36 36) u100 100),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R (R Z2055 u36 36) u39 39),Z6884,(R (R Z2055 u36 36) u39 39),(R (R Z2055 u36 36) u39 39)⟩,Z2906⟩,⟨⟨Z300,Z4146,Z300,Z300⟩,⟨(R u24 (R u22 Z1184 22) 24),(R (R Z5470 u36 36) u100 100),(R u24 (R u22 Z1184 22) 24),(R u24 (R u22 Z1184 22) 24)⟩,⟨(R u108 (R Z2292 u100 100) 108),Z7126,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,(R u108 Z3111 108)⟩,⟨⟨(R u79 Z550 79),(R Z4596 u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u92 (R u90 Z1424 90) 92),Z5939,(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R u49 Z2512 49),Z7442,(R u49 Z2512 49),(R u49 Z2512 49)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u15 Z741 15),(R Z4912 u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1656 u88 88),Z6406,(R Z1656 u88 88),(R Z1656 u88 88)⟩,Z2686,Z3575⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3874,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1006,Z5220,Z1006,Z1006⟩,⟨Z2119,Z6915,Z2119,Z2119⟩,(R u113 Z2946 113)⟩,⟨⟨Z375,(R (R Z4216 u36 36) u100 100),Z375,Z375⟩,⟨(R u24 Z1207 24),Z5649,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2349,Z7191,Z2349,Z2349⟩,(R u127 Z3154 127)⟩,⟨⟨(R u108 (R u92 Z607 92) 108),Z4704,(R u108 (R u92 Z607 92) 108),(R u108 (R u92 Z607 92) 108)⟩,⟨Z1452,Z6038,Z1452,Z1452⟩,⟨(R u113 Z2539 113),Z7694,(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3320⟩,⟨⟨(R u15 Z762 15),(R (R Z4956 u36 36) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1758,Z6526,Z1758,Z1758⟩,(R u113 Z2733 113),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3703,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z5058,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1930,Z6694,Z1930,Z1930⟩,(R (R Z2805 u86 86) u102 102)⟩,⟨⟨(R Z191 u100 100),Z4000,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u22 Z1081 22),(R (R Z5273 u36 36) u100 100),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R u108 Z2173 108),Z6993,(R u108 Z2173 108),(R u108 Z2173 108)⟩,(R u90 Z3010 90)⟩,⟨⟨(R u65 Z434 65),(R (R Z4432 u36 36) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1321 90),Z5747,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2378,Z7247,Z2378,Z2378⟩,Z3220⟩,⟨⟨Z671,Z4783,Z671,Z671⟩,⟨(R u22 Z1514 22),Z6166,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2575 113),Z7746,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3762,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z940,Z5101,Z940,Z940⟩,⟨(R u103 Z2006 103),Z6768,(R u103 Z2006 103),(R u103 Z2006 103)⟩,(R u24 Z2866 24)⟩,⟨⟨Z262,(R (R Z4084 u36 36) u100 100),Z262,Z262⟩,⟨Z1129,Z5440,Z1129,Z1129⟩,⟨(R u108 Z2225 108),Z7036,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3071⟩,⟨⟨(R u90 Z501 90),(R (R Z4514 u36 36) u100 100),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R Z1362 u28 28),(R Z5813 u102 102),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2454,Z7296,Z2454,Z2454⟩,(R u127 Z3254 127)⟩,⟨⟨Z713,(R (R (R Z4859 u36 36) u100 100) u102 102),Z713,Z713⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6234,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u113 Z2636 113),Z3528⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3843,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z977 24),(R Z5163 u102 102),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u103 Z2066 103),Z6899,(R u103 Z2066 103),(R u103 Z2066 103)⟩,(R Z2910 u88 88)⟩,⟨⟨(R u79 Z331 79),Z4168,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u24 Z1189 24),Z5503,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2300,Z7135,Z2300,Z2300⟩,(R u108 (R u92 Z3116 92) 108)⟩,⟨⟨(R u79 Z557 79),(R Z4612 u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u92 Z1430 92),Z5962,(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R u113 Z2525 113),Z7485,(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z745 79),Z4922,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6422,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R Z2696 u100 100),Z3591⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3879,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1019 u88 88),Z5243,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2134,Z6929,Z2134,Z2134⟩,(R u113 Z2955 113)⟩,⟨⟨Z390,Z4240,Z390,Z390⟩,⟨Z1254,(R Z5678 u102 102),Z1254,Z1254⟩,⟨Z2353,Z7198,Z2353,Z2353⟩,(R u127 Z3165 127)⟩,⟨⟨Z618,Z4720,Z618,Z618⟩,⟨Z1482,Z6062,Z1482,Z1482⟩,⟨(R u49 Z2543 49),Z7708,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3352⟩,⟨⟨(R u15 Z767 15),Z4963,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1762 u100 100),Z6546,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u113 Z2745 113),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3718,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z864,(R (R Z5063 u36 36) u100 100),Z864,Z864⟩,⟨Z1934,Z6710,Z1934,Z1934⟩,(R u63 Z2821 63)⟩,⟨⟨(R u1 Z207 1),(R Z4016 u102 102),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u22 Z1085 22),(R Z5281 u102 102),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R u108 Z2178 108),Z6999,(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R u63 Z3023 63)⟩,⟨⟨(R u65 Z446 65),Z4452,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u92 (R u90 Z1326 90) 92),(R (R Z5771 u36 36) u100 100),(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨Z2386,Z7255,Z2386,Z2386⟩,Z3224⟩,⟨⟨Z690,(R Z4804 u102 102),Z690,Z690⟩,⟨(R u90 Z1527 90),Z6189,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2594,Z7766,Z2594,Z2594⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3767,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z950,Z5127,Z950,Z950⟩,⟨(R (R u103 Z2027 103) u111 111),Z6791,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,Z2880⟩,⟨⟨Z275,Z4104,Z275,Z275⟩,⟨Z1167,Z5458,Z1167,Z1167⟩,⟨(R u108 Z2272 108),Z7049,(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R (R Z3094 u28 28) u44 44)⟩,⟨⟨(R u15 Z513 15),(R (R (R Z4556 u36 36) u100 100) u102 102),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u92 Z1375 92),Z5870,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2478,Z7351,Z2478,Z2478⟩,(R u127 Z3261 127)⟩,⟨⟨Z718,(R (R Z4866 u36 36) u100 100),Z718,Z718⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6306,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,Z2658,Z3546⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3858,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z986,Z5210,Z986,Z986⟩,⟨Z2084,Z6906,Z2084,Z2084⟩,(R u49 Z2920 49)⟩,⟨⟨(R u79 Z343 79),Z4184,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u24 (R u22 Z1194 22) 24),Z5595,(R u24 (R u22 Z1194 22) 24),(R u24 (R u22 Z1194 22) 24)⟩,⟨Z2329,Z7161,Z2329,Z2329⟩,(R u63 Z3126 63)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4664,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R u92 (R u90 Z1434 90) 92),Z5990,(R u92 (R u90 Z1434 90) 92),(R u92 (R u90 Z1434 90) 92)⟩,⟨(R u113 Z2529 113),Z7595,(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z751 79),(R Z4928 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6442,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2700,Z3614⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3883,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u22 Z1032 22),Z5251,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z2144,Z6943,Z2144,Z2144⟩,Z2965⟩,⟨⟨(R Z400 u88 88),Z4324,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u90 Z1262 90),Z5692,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2357,Z7217,Z2357,Z2357⟩,Z3194⟩,⟨⟨(R u15 Z632 15),Z4736,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1494,Z6098,Z1494,Z1494⟩,⟨(R u49 Z2547 49),Z7716,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3380⟩,⟨⟨(R u79 Z787 79),Z4999,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1791 u39 39),Z6566,(R Z1791 u39 39),(R Z1791 u39 39)⟩,Z2761,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3735,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z913 u86 86),Z5069,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1940,Z6720,Z1940,Z1940⟩,(R u127 Z2841 127)⟩,⟨⟨(R u65 Z225 65),Z4036,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u24 (R u22 Z1090 22) 24),Z5303,(R u24 (R u22 Z1090 22) 24),(R u24 (R u22 Z1090 22) 24)⟩,⟨Z2189,Z7014,Z2189,Z2189⟩,(R u127 Z3045 127)⟩,⟨⟨(R u65 Z452 65),(R (R Z4476 u36 36) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u92 (R u90 Z1330 90) 92),(R (R Z5785 u36 36) u100 100),(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨(R Z2395 u102 102),Z7275,(R Z2395 u102 102),(R Z2395 u102 102)⟩,(R u63 Z3237 63)⟩,⟨⟨Z696,Z4811,Z696,Z696⟩,⟨(R u90 Z1533 90),Z6198,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2610 49),Z7813,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3793,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z966,(R (R Z5138 u36 36) u100 100),Z966,Z966⟩,⟨Z2044,Z6837,Z2044,Z2044⟩,Z2896⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4124,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1179 u88 88),Z5463,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2281 108),Z7105,(R u108 Z2281 108),(R u108 Z2281 108)⟩,(R u108 Z3105 108)⟩,⟨⟨(R u79 Z539 79),(R (R Z4576 u36 36) u100 100),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1393,Z5887,Z1393,Z1393⟩,⟨(R u108 Z2498 108),Z7434,(R u108 Z2498 108),(R u108 Z2498 108)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u15 Z726 15),Z4904,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1606,Z6334,Z1606,Z1606⟩,(R Z2672 u36 36),Z3553⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3863,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z999,Z5215,Z999,Z999⟩,⟨Z2108,Z6910,Z2108,Z2108⟩,(R u49 Z2930 49)⟩,⟨⟨(R u24 Z365 24),Z4203,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 (R u22 Z1198 22) 24),(R (R Z5614 u36 36) u100 100),(R u24 (R u22 Z1198 22) 24),(R u24 (R u22 Z1198 22) 24)⟩,⟨(R Z2344 u111 111),Z7173,(R Z2344 u111 111),(R Z2344 u111 111)⟩,(R u63 Z3140 63)⟩,⟨⟨(R u108 Z600 108),Z4684,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u92 Z1438 92),Z6022,(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨(R u113 Z2534 113),Z7689,(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 Z3300 127)⟩,⟨⟨Z758,Z4936,Z758,Z758⟩,⟨Z1730,Z6510,Z1730,Z1730⟩,(R u49 Z2719 49),Z3618⟩⟩,⟨⟨⟨Z172,Z3922,Z172,Z172⟩,⟨(R Z1071 u86 86),(R (R Z5258 u36 36) u100 100),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2154,Z6982,Z2154,Z2154⟩,Z2977⟩,⟨⟨(R Z405 u88 88),(R Z4336 u102 102),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1274,(R (R (R Z5708 u36 36) u100 100) u102 102),Z1274,Z1274⟩,⟨Z2362,Z7238,Z2362,Z2362⟩,Z3200⟩,⟨⟨(R u79 Z647 79),Z4751,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1499,Z6126,Z1499,Z1499⟩,⟨(R u49 Z2551 49),Z7722,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3418⟩,⟨⟨(R u79 Z792 79),(R (R Z5018 u36 36) u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1894 u39 39),Z6594,(R Z1894 u39 39),(R Z1894 u39 39)⟩,(R u22 Z2773 22),Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3694,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5051,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1927,Z6666,Z1927,Z1927⟩,(R (R Z2802 u86 86) u102 102)⟩,⟨⟨Z188,Z3982,Z188,Z188⟩,⟨(R u24 (R u22 Z1078 22) 24),Z5266,(R u24 (R u22 Z1078 22) 24),(R u24 (R u22 Z1078 22) 24)⟩,⟨(R u108 Z2165 108),Z6989,(R u108 Z2165 108),(R u108 Z2165 108)⟩,(R u90 Z3001 90)⟩,⟨⟨(R u1 Z415 1),Z4356,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u92 (R u90 Z1318 90) 92),(R (R Z5716 u36 36) u100 100),(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨Z2367,Z7244,Z2367,Z2367⟩,Z3212⟩,⟨⟨(R u79 Z659 79),(R (R Z4774 u36 36) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u22 Z1508 22),Z6154,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2572 113),Z7732,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3759,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z934,Z5090,Z934,Z934⟩,⟨Z1948,Z6753,Z1948,Z1948⟩,(R u127 (R u103 Z2852 103) 127)⟩,⟨⟨(R u65 Z238 65),Z4062,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u22 Z1095 22),Z5310,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u108 Z2219 108),Z7033,(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u127 Z3062 127)⟩,⟨⟨(R Z483 u26 26),Z4504,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1341,(R Z5809 u102 102),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7290,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3250 127)⟩,⟨⟨Z708,Z4855,Z708,Z708⟩,⟨(R u90 Z1545 90),Z6222,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2633 113),Z7839,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3829,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z973,(R (R Z5153 u36 36) u100 100),Z973,Z973⟩,⟨(R Z2056 u36 36),Z6890,(R Z2056 u36 36),(R Z2056 u36 36)⟩,(R Z2907 u88 88)⟩,⟨⟨(R u15 Z308 15),(R (R Z4152 u36 36) u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u24 (R u22 Z1185 22) 24),(R (R Z5471 u36 36) u100 100),(R u24 (R u22 Z1185 22) 24),(R u24 (R u22 Z1185 22) 24)⟩,⟨(R u108 (R Z2293 u100 100) 108),Z7127,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,(R u108 (R u92 Z3113 92) 108)⟩,⟨⟨(R u79 Z551 79),(R Z4600 u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u92 Z1425 92),Z5943,(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨(R u49 Z2514 49),Z7451,(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u79 Z742 79),Z4917,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1659,Z6410,Z1659,Z1659⟩,Z2691,Z3578⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3875,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u92 Z1010 92),Z5235,(R u92 Z1010 92),(R u92 Z1010 92)⟩,⟨Z2130,Z6916,Z2130,Z2130⟩,(R u113 Z2947 113)⟩,⟨⟨Z380,Z4228,Z380,Z380⟩,⟨Z1235,(R (R Z5653 u36 36) u100 100),Z1235,Z1235⟩,⟨Z2350,Z7192,Z2350,Z2350⟩,(R u127 Z3162 127)⟩,⟨⟨(R u92 Z608 92),Z4708,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1471,Z6042,Z1471,Z1471⟩,⟨(R u113 Z2540 113),Z7695,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3324⟩,⟨⟨(R u15 Z763 15),Z4959,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1759 u100 100) u102 102),Z6527,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,(R u113 Z2739 113),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3704,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5060,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1931,Z6698,Z1931,Z1931⟩,Z2806⟩,⟨⟨(R Z192 u100 100),Z4004,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u22 Z1082 22),(R (R Z5274 u36 36) u100 100),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u108 Z2174 108),Z6994,(R u108 Z2174 108),(R u108 Z2174 108)⟩,Z3012⟩,⟨⟨(R u65 Z437 65),(R Z4436 u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1323 90),Z5751,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2380,Z7249,Z2380,Z2380⟩,Z3221⟩,⟨⟨Z677,Z4801,Z677,Z677⟩,⟨(R u22 Z1515 22),Z6170,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2576 113),Z7752,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3763,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z941,Z5115,Z941,Z941⟩,⟨(R u103 Z2009 103),Z6776,(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u24 Z2872 24)⟩,⟨⟨(R u22 Z263 22),(R Z4086 u102 102),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u24 Z1130 24),Z5447,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R Z2241 u111 111),Z7042,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3073⟩,⟨⟨(R u90 Z504 90),(R (R Z4516 u36 36) u100 100),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R Z1364 u28 28),(R Z5814 u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2475 u44 44),Z7305,(R Z2475 u44 44),(R Z2475 u44 44)⟩,(R u127 Z3256 127)⟩,⟨⟨Z714,(R (R Z4861 u36 36) u100 100),Z714,Z714⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6250,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z2645,Z3531⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3847,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z980,Z5187,Z980,Z980⟩,⟨Z2076,Z6901,Z2076,Z2076⟩,(R Z2911 u88 88)⟩,⟨⟨(R u79 Z334 79),Z4172,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u24 Z1191 24),Z5507,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2318,Z7136,Z2318,Z2318⟩,(R u108 (R u92 Z3117 92) 108)⟩,⟨⟨Z562,(R Z4620 u102 102),Z562,Z562⟩,⟨(R u92 (R u90 Z1431 90) 92),Z5970,(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨(R u113 Z2526 113),Z7486,(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z747 79),Z4925,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6426,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z2697 u100 100),Z3595⟩⟩,⟨⟨⟨Z139,Z3880,Z139,Z139⟩,⟨Z1023,Z5244,Z1023,Z1023⟩,⟨Z2136,Z6930,Z2136,Z2136⟩,(R u113 Z2956 113)⟩,⟨⟨Z392,Z4242,Z392,Z392⟩,⟨(R Z1257 u26 26),Z5688,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2354,Z7199,Z2354,Z2354⟩,(R u127 Z3166 127)⟩,⟨⟨(R u15 Z620 15),Z4724,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1490,Z6066,Z1490,Z1490⟩,⟨(R u49 Z2544 49),Z7709,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3357⟩,⟨⟨(R u15 Z768 15),Z4964,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1763 u102 102),Z6554,(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z2750,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z888 u26 26),(R Z5064 u102 102),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1935,Z6713,Z1935,Z1935⟩,(R u127 Z2834 127)⟩,⟨⟨(R u1 Z213 1),Z4024,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 (R u22 Z1087 22) 24),(R Z5282 u102 102),(R u24 (R u22 Z1087 22) 24),(R u24 (R u22 Z1087 22) 24)⟩,⟨Z2179,Z7007,Z2179,Z2179⟩,(R u63 Z3024 63)⟩,⟨⟨(R u65 Z447 65),Z4456,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u92 (R u90 Z1327 90) 92),(R (R Z5776 u36 36) u100 100),(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨Z2387,Z7256,Z2387,Z2387⟩,Z3225⟩,⟨⟨Z693,Z4806,Z693,Z693⟩,⟨Z1529,Z6190,Z1529,Z1529⟩,⟨(R u49 Z2595 49),Z7768,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3771,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z960,(R (R Z5128 u36 36) u100 100),Z960,Z960⟩,⟨(R (R u103 Z2028 103) u111 111),Z6815,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,Z2886⟩,⟨⟨Z284,Z4108,Z284,Z284⟩,⟨Z1168,Z5460,Z1168,Z1168⟩,⟨(R u108 Z2274 108),Z7050,(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R (R Z3096 u28 28) u44 44)⟩,⟨⟨(R u15 Z518 15),(R (R Z4564 u36 36) u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u92 Z1376 92),Z5871,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R Z2479 u44 44),Z7375,(R Z2479 u44 44),(R Z2479 u44 44)⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨Z719,(R (R Z4867 u36 36) u100 100),Z719,Z719⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6310,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z2665,Z3547⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3859,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z989 24),Z5211,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2095,Z6907,Z2095,Z2095⟩,(R u49 Z2921 49)⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z4188,(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨(R u24 (R u22 Z1195 22) 24),(R (R Z5598 u36 36) u100 100),(R u24 (R u22 Z1195 22) 24),(R u24 (R u22 Z1195 22) 24)⟩,⟨Z2331,Z7162,Z2331,Z2331⟩,(R u63 Z3127 63)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4672,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R u92 (R u90 Z1435 90) 92),Z5994,(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨(R u113 Z2530 113),Z7621,(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u79 Z752 79),Z4933,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6446,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2706 49),Z3615⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3885,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1063,Z5254,Z1063,Z1063⟩,⟨Z2145,Z6944,Z2145,Z2145⟩,Z2966⟩,⟨⟨(R Z402 u88 88),Z4328,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u90 Z1267 90),Z5700,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2358,Z7220,Z2358,Z2358⟩,Z3195⟩,⟨⟨(R u15 Z634 15),Z4740,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1495,Z6102,Z1495,Z1495⟩,⟨(R u49 Z2548 49),Z7719,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3395⟩,⟨⟨(R u79 Z788 79),(R (R Z5002 u36 36) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1815 u100 100),Z6570,(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2767,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3737,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z917,Z5070,Z917,Z917⟩,⟨Z1941,Z6729,Z1941,Z1941⟩,(R u127 (R u103 Z2846 103) 127)⟩,⟨⟨(R u65 Z226 65),Z4046,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 (R u22 Z1091 22) 24),Z5304,(R u24 (R u22 Z1091 22) 24),(R u24 (R u22 Z1091 22) 24)⟩,⟨(R Z2212 u44 44),Z7020,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u127 Z3049 127)⟩,⟨⟨Z455,(R Z4480 u102 102),Z455,Z455⟩,⟨(R u90 Z1331 90),(R (R Z5786 u36 36) u100 100),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R Z2396 u102 102),Z7276,(R Z2396 u102 102),(R Z2396 u102 102)⟩,(R u63 Z3241 63)⟩,⟨⟨Z697,Z4827,Z697,Z697⟩,⟨Z1536,Z6202,Z1536,Z1536⟩,⟨(R u113 Z2621 113),Z7814,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3794,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z967,Z5144,Z967,Z967⟩,⟨Z2045,Z6845,Z2045,Z2045⟩,Z2897⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4132,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1180 u88 88),(R (R (R Z5464 u36 36) u100 100) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z7118,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,(R u92 Z3106 92)⟩,⟨⟨(R u79 Z543 79),(R (R Z4580 u36 36) u100 100),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u92 (R u90 Z1421 90) 92),Z5895,(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨(R Z2504 u111 111),Z7435,(R Z2504 u111 111),(R Z2504 u111 111)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u15 Z727 15),Z4906,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1629 u28 28),Z6338,(R Z1629 u28 28),(R Z1629 u28 28)⟩,(R Z2673 u36 36),Z3560⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3866,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1000,Z5216,Z1000,Z1000⟩,⟨Z2110,Z6911,Z2110,Z2110⟩,(R u49 Z2932 49)⟩,⟨⟨(R u24 Z369 24),Z4208,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u24 Z1199 24),(R (R Z5616 u36 36) u100 100),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R Z2345 u111 111),Z7177,(R Z2345 u111 111),(R Z2345 u111 111)⟩,(R u127 Z3151 127)⟩,⟨⟨Z602,Z4692,Z602,Z602⟩,⟨(R u92 Z1439 92),Z6026,(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R u113 Z2535 113),Z7690,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3316⟩,⟨⟨(R u15 Z759 15),Z4953,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1735 u36 36),Z6518,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u113 Z2727 113),Z3619⟩⟩,⟨⟨⟨Z173,(R (R Z3934 u36 36) u100 100),Z173,Z173⟩,⟨(R Z1072 u86 86),(R Z5259 u102 102),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2155,Z6983,Z2155,Z2155⟩,Z2986⟩,⟨⟨Z406,Z4343,Z406,Z406⟩,⟨Z1287,(R (R Z5710 u36 36) u100 100),Z1287,Z1287⟩,⟨Z2363,Z7239,Z2363,Z2363⟩,Z3201⟩,⟨⟨(R u79 Z648 79),Z4753,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1500,Z6130,Z1500,Z1500⟩,⟨(R u113 Z2568 113),Z7727,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3420⟩,⟨⟨(R u79 Z793 79),(R Z5026 u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1896,Z6598,Z1896,Z1896⟩,Z2781,Z3672⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22859 ok22859)
