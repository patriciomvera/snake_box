import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s25061 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 963877532842246168) (lf 90117) (lf 90117)) (node (lf 819750800901554310) (lf 131948912214068) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 103367511432038389123694614) (lf 1044950569250865164) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 9445854497302812360920)) (node (node (lf 13624270987) (lf 16107462768) (lf 13624270987) (lf 13624270987)) (node (lf 7010591510958326464662) (lf 136354072559706) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980353229) (lf 108862791794726) (lf 16980353229) (lf 16980353229)) (lf 8657969217)) (node (node (lf 1237015) (lf 819738698689445912) (lf 1237015) (lf 1237015)) (node (lf 1441222253865320480) (lf 16376127604) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 13282160193960349040680) (lf 14764834908) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3506479)) (node (node (lf 8043618171440365453450) (lf 112155286732840) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12249124504285601153036) (lf 828737105475076104) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 68727597867123) (lf 8560280153176907939914) (lf 68727597867123) (lf 68727597867123)) (lf 3277149))) (node (node (node (lf 1335443) (lf 1597480) (lf 1335443) (lf 1335443)) (node (lf 11142328850567594852366) (lf 1116992771199762486) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48934106603545) (lf 108861583835156) (lf 48934106603545) (lf 48934106603545)) (lf 16846315739)) (node (node (lf 3154239495) (lf 1117010368419266646) (lf 3154239495) (lf 3154239495)) (node (lf 35737953542185) (lf 981897974504915022) (lf 35737953542185) (lf 35737953542185)) (node (lf 942187) (lf 101167015591986) (lf 942187) (lf 942187)) (lf 3285391)) (node (node (lf 7896026202252887867526) (lf 112160387203096) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11953940565910645915652) (lf 111057922941002) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 68727060930667) (lf 7453367412465659838520) (lf 68727060930667) (lf 68727060930667)) (lf 3506491)) (node (node (lf 990879889489084564) (lf 13825065000) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 131405532717255) (lf 990866692060708872) (lf 131405532717255) (lf 131405532717255)) (node (lf 138554908754148) (lf 1098997064119713880) (lf 138554908754148) (lf 138554908754148)) (lf 3309933))) (node (node (node (lf 4764803079) (lf 10939433012) (lf 4764803079) (lf 4764803079)) (node (lf 32439284441139) (lf 119859653066816) (lf 32439284441139) (lf 32439284441139)) (node (lf 121510733439131) (lf 8117396136133673811988) (lf 121510733439131) (lf 121510733439131)) (lf 141304224719069)) (node (node (lf 1224996691971768328) (lf 95667175669776) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1116998273120780440) (lf 12819005460) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 8929278100447367282850) (lf 127555697705016) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490065)) (node (node (lf 101715094462601) (lf 85767544438812) (lf 101715094462601) (lf 101715094462601)) (node (lf 963883583311200390) (lf 747672307484426248) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175194287) (lf 990893080339775544) (lf 16175194287) (lf 16175194287)) (lf 3162439)) (node (node (lf 1269911) (lf 100067235512366) (lf 1269911) (lf 1269911)) (node (lf 102158438020455122562727954) (lf 14496235532) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16577781943) (lf 3424633))) (node (node (node (lf 13745036271621) (lf 102265520816186) (lf 13745036271621) (lf 13745036271621)) (node (lf 1387139475112869908) (lf 13825114190) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 51133398294557) (lf 8117513229723985657876) (lf 51133398294557) (lf 51133398294557)) (lf 2105591)) (node (node (lf 1220629) (lf 136349106503696) (lf 1220629) (lf 1220629)) (node (lf 1581213) (lf 12819300408) (lf 1581213) (lf 1581213)) (node (lf 6912794663) (lf 115462277578826) (lf 6912794663) (lf 6912794663)) (lf 3522845)) (node (node (lf 7969822186296669536392) (lf 117658213859356) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8634058124478226456770) (lf 9127149576) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 17248952553) (lf 8117540277710028996676) (lf 17248952553) (lf 17248952553)) (lf 3195219)) (node (node (lf 12953329817) (lf 12885426228) (lf 12953329817) (lf 12953329817)) (node (lf 46734814781461) (lf 101162317971468) (lf 46734814781461) (lf 46734814781461)) (lf 136905775554793) (lf 3539327)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837759151358033948) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 105565330604086) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 135804250415303) (lf 118754504278028) (lf 135804250415303) (lf 135804250415303)) (lf 9445854497302006923448)) (node (node (lf 42333143932939) (lf 16644595832) (lf 42333143932939) (lf 42333143932939)) (node (lf 9076653868811560468630) (lf 138555109113976) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1135028616763637916) (lf 120957419880486) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 17249018097)) (node (node (lf 3691175955) (lf 83568521281560) (lf 3691175955) (lf 3691175955)) (node (lf 565315) (lf 909834883244310596) (lf 565315) (lf 565315)) (node (lf 1117024664621465828) (lf 16375513196) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3326259)) (node (node (lf 51129237020685) (lf 12214255656) (lf 51129237020685) (lf 51129237020685)) (node (lf 14832738501) (lf 882780301003620360) (lf 14832738501) (lf 14832738501)) (node (lf 66528305913909) (lf 1098989367538319434) (lf 66528305913909) (lf 66528305913909)) (lf 3195235))) (node (node (node (lf 872488965) (lf 136352529055784) (lf 872488965) (lf 872488965)) (node (lf 16040452239) (lf 12482936890) (lf 16040452239) (lf 16040452239)) (node (lf 16711885015) (lf 120956211920916) (lf 16711885015) (lf 16711885015)) (lf 9298289549712696230074)) (node (node (lf 11745222795) (lf 83572547584016) (lf 11745222795) (lf 11745222795)) (node (lf 66524279119913) (lf 105012487356424) (lf 66524279119913) (lf 66524279119913)) (node (lf 1990885) (lf 115460666966066) (lf 1990885) (lf 1990885)) (lf 3350935)) (node (node (lf 48929945329673) (lf 119856968712216) (lf 48929945329673) (lf 48929945329673)) (node (lf 112163408068740) (lf 115455969452114) (lf 112163408068740) (lf 112163408068740)) (node (lf 13429734148749317144652) (lf 882806689282687032) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3408193)) (node (node (lf 778273) (lf 16107044904) (lf 778273) (lf 778273)) (node (lf 1695889) (lf 882786895388639244) (lf 1695889) (lf 1695889)) (lf 8121147495) (lf 3408241))) (node (node (node (lf 10134560903) (lf 138551552344116) (lf 10134560903) (lf 10134560903)) (node (lf 92487031301390908245950482) (lf 8855355995265201438784) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 138003407855819) (lf 7969876226739257507860) (lf 138003407855819) (lf 138003407855819)) (lf 1153060609606975708)) (node (node (lf 3422724115) (lf 100065222246416) (lf 3422724115) (lf 3422724115)) (node (lf 1531963) (lf 882786897200971796) (lf 1531963) (lf 1531963)) (node (lf 7047258181) (lf 115461874925636) (lf 7047258181) (lf 7047258181)) (lf 3293461)) (node (node (lf 101715631349909) (lf 864776894657495068) (lf 101715631349909) (lf 101715631349909)) (node (lf 1663051) (lf 1044909887320064008) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 7969885260326791331908) (lf 16040911023) (lf 16040911023)) (lf 3342663)) (node (node (lf 1564823) (lf 112161863598126) (lf 1564823) (lf 1564823)) (node (lf 981902380672499858) (lf 16375513100) (lf 981902380672499858) (lf 981902380672499858)) (lf 66528440393833) (lf 3187075))) (node (node (node (lf 9740061028098481635332) (lf 105564055699520) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1499191) (lf 136353267253326) (lf 1499191) (lf 1499191)) (node (lf 68725718556749) (lf 8117540251321749930004) (lf 68725718556749) (lf 68725718556749)) (lf 2056431)) (node (node (lf 46732801187861) (lf 963849490866536464) (lf 46732801187861) (lf 46732801187861)) (node (lf 532543) (lf 13557555274) (lf 532543) (lf 532543)) (node (lf 15638257831) (lf 13556875338) (lf 15638257831) (lf 15638257831)) (lf 3490079)) (node (node (lf 3959660571) (lf 138548935098396) (lf 3959660571) (lf 3959660571)) (node (lf 8634058124478159274122) (lf 111059801817096) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852679219) (lf 990899677409542212) (lf 7852679219) (lf 7852679219)) (lf 3359063)) (node (node (lf 319523) (lf 13690830900) (lf 319523) (lf 319523)) (node (lf 51133264076821) (lf 972885277557686284) (lf 51133264076821) (lf 51133264076821)) (lf 136905775456441) (lf 89619861667856)))) (node (node (node (node (lf 1335429) (lf 963877533110681628) (lf 1335429) (lf 1335429)) (node (lf 57728185999369) (lf 112162400469046) (lf 57728185999369) (lf 57728185999369)) (node (lf 135804116066455) (lf 127550597431308) (lf 135804116066455) (lf 135804116066455)) (lf 8389615723)) (node (node (lf 9887797112474236461066) (lf 112155823800355) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 31339772813337) (lf 981896874993287244) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810649) (lf 11945787434) (lf 1810649) (lf 1810649)) (lf 17248952513)) (node (node (lf 10268893319) (lf 100065759117336) (lf 10268893319) (lf 10268893319)) (node (lf 1614019) (lf 107759388057668) (lf 1614019) (lf 1614019)) (node (lf 136355549880550) (lf 7453367402570055188518) (lf 136355549880550) (lf 136355549880550)) (lf 3408183)) (node (node (lf 10478164982626875768844) (lf 12482723880) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 12322920488879339945998) (lf 7969939270536971042824) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 112434528969722038816768052) (lf 8560280157574954451026) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3342691))) (node (node (node (lf 4630618117) (lf 100066497314868) (lf 4630618117) (lf 4630618117)) (node (lf 1433745) (lf 136351925076026) (lf 1433745) (lf 1433745)) (node (lf 136354006220952) (lf 7231871355800711905300) (lf 136354006220952) (lf 136354006220952)) (lf 114852675792889672658419804)) (node (node (lf 13892968591) (lf 8855139796094808195088) (lf 13892968591) (lf 13892968591)) (node (lf 66524816023577) (lf 882780300131205128) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990887) (lf 11946262578) (lf 1990887) (lf 1990887)) (lf 3178765)) (node (node (lf 84628054144109948558278664) (lf 918817892505059352) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1630279) (lf 1098997064119550015) (lf 1630279) (lf 1630279)) (node (lf 7584211047) (lf 7969939296925250109496) (lf 7584211047) (lf 7584211047)) (lf 3522881)) (node (node (lf 188431) (lf 1080976068271767592) (lf 188431) (lf 188431)) (node (lf 131955221430416) (lf 81371108376588) (lf 131955221430416) (lf 131955221430416)) (lf 7986667575) (lf 3506545))) (node (node (node (lf 13355835527) (lf 12215148598) (lf 13355835527) (lf 13355835527)) (node (lf 1089973376620322978) (lf 9298276011418640646208) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1126020867820241098) (lf 9002893894868871446548) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 1007735)) (node (node (lf 10403094675) (lf 105562780467216) (lf 10403094675) (lf 10403094675)) (node (lf 16845856947) (lf 972858889748545556) (lf 16845856947) (lf 16845856947)) (node (lf 16443580645) (lf 13154222148) (lf 16443580645) (lf 16443580645)) (lf 3424537)) (node (node (lf 119309428007061) (lf 1134992876326256668) (lf 119309428007061) (lf 119309428007061)) (node (lf 99740291233317385855918146) (lf 7231790284410349322248) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 70926084186217) (lf 8560199085085080240196) (lf 70926084186217) (lf 70926084186217)) (lf 3260747)) (node (node (lf 4362346525) (lf 131953073193006) (lf 4362346525) (lf 4362346525)) (node (lf 51133264076883) (lf 828760191729549324) (lf 51133264076883) (lf 51133264076883)) (lf 66528305946681) (lf 3416479))) (node (node (node (lf 79174032212100) (lf 13826023502) (lf 79174032212100) (lf 79174032212100)) (node (lf 93696104730989123407757334) (lf 16107044948) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12839492372788973043788) (lf 8560280123490093989908) (lf 12839492372788973043788) (lf 12839492372788973043788)) (lf 1958079)) (node (node (lf 86321931657363) (lf 8855139800492854706200) (lf 86321931657363) (lf 86321931657363)) (node (lf 1581247) (lf 14497079384) (lf 1581247) (lf 1581247)) (node (lf 16577781927) (lf 127557442535506) (lf 16577781927) (lf 16577781927)) (lf 3326247)) (node (node (lf 10537361547) (lf 8043708243428550230044) (lf 10537361547) (lf 10537361547)) (node (lf 42336231399437) (lf 127552476479496) (lf 42336231399437) (lf 42336231399437)) (node (lf 16443662547) (lf 1098986069003436100) (lf 16443662547) (lf 16443662547)) (lf 3211609)) (node (node (lf 1466531) (lf 14630469684) (lf 1466531) (lf 1466531)) (node (lf 64327672045637) (lf 1098986069003108364) (lf 64327672045637) (lf 64327672045637)) (lf 141303956283577) (lf 13087408144)))) (node (node (node (node (lf 1335431) (lf 105564055535656) (lf 1335431) (lf 1335431)) (node (lf 10994736881380318601250) (lf 136351656640566) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1108004270018969750) (lf 9932455956) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 16980599027)) (node (node (lf 1140973579) (lf 117660831105108) (lf 1140973579) (lf 1140973579)) (node (lf 66524816023607) (lf 9298122895628379537484) (lf 66524816023607) (lf 66524816023607)) (node (lf 1777825) (lf 14764703786) (lf 1777825) (lf 1777825)) (lf 3195139)) (node (node (lf 14429642899) (lf 105563317338136) (lf 14429642899) (lf 14429642899)) (node (lf 1613893) (lf 1044943972181205062) (lf 1613893) (lf 1613893)) (node (lf 7181262891) (lf 891803992932794406) (lf 7181262891) (lf 7181262891)) (lf 3522871)) (node (node (lf 10805813397) (lf 927847081589604392) (lf 10805813397) (lf 10805813397)) (node (lf 13893197967) (lf 8560262102494514708488) (lf 13893197967) (lf 13893197967)) (node (lf 1135043461982863588) (lf 9003056058540317540434) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3178861))) (node (node (node (lf 13221666949) (lf 1335348) (lf 13221666949) (lf 13221666949)) (node (lf 1974465) (lf 112163071557696) (lf 1974465) (lf 1974465)) (node (lf 104576584825608357357961242) (lf 7231952420594004721684) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 14020102025498824900700)) (node (node (lf 10035172900632860393480) (lf 9664004112) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 136901614297241) (lf 778252) (lf 136901614297241) (lf 136901614297241)) (node (lf 1925315) (lf 111063023042616) (lf 1925315) (lf 1925315)) (lf 3375377)) (node (node (lf 84628054252200188107194376) (lf 85765396955164) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12027736546106338197510) (lf 1098999263142838335) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449731119) (lf 8117540271112959230008) (lf 7449731119) (lf 7449731119)) (lf 3227973)) (node (node (lf 1319067) (lf 136347495596072) (lf 1319067) (lf 1319067)) (node (lf 47834460741651) (lf 12348489740) (lf 47834460741651) (lf 47834460741651)) (lf 16712130743) (lf 3309941))) (node (node (node (lf 7305658333200028598407) (lf 981891933365026870) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31339638579221) (lf 119860458373196) (lf 31339638579221) (lf 31339638579221)) (node (lf 1126020317460381850) (lf 8117477200926966628372) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 974943)) (node (node (lf 14161207443) (lf 9664364560) (lf 14161207443) (lf 14161207443)) (node (lf 1581243) (lf 12819152934) (lf 1581243) (lf 1581243)) (node (lf 1892455) (lf 120959567364166) (lf 1892455) (lf 1892455)) (lf 3375389)) (node (node (lf 119309428007049) (lf 864776895999770652) (lf 119309428007049) (lf 119309428007049)) (node (lf 120410416455883) (lf 8559955857719852957704) (lf 120410416455883) (lf 120410416455883)) (node (lf 1657395039200723048) (lf 8117513256112264724548) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3408207)) (node (node (lf 10805813401) (lf 12214255668) (lf 10805813401) (lf 10805813401)) (node (lf 51132995625029) (lf 945857082320945164) (lf 51132995625029) (lf 51132995625029)) (lf 113643749955258445950812216) (lf 3359103))) (node (node (node (lf 2885787659) (lf 1597524) (lf 2885787659) (lf 2885787659)) (node (lf 101717107859607) (lf 131955757547606) (lf 101717107859607) (lf 101717107859607)) (node (lf 16980353243) (lf 11140415526) (lf 16980353243) (lf 16980353243)) (lf 8658067569)) (node (node (lf 85772108734610) (lf 10200875032) (lf 85772108734610) (lf 85772108734610)) (node (lf 1581121) (lf 15570821224) (lf 1581121) (lf 1581121)) (node (lf 66527500754985) (lf 127557845188696) (lf 66527500754985) (lf 66527500754985)) (lf 3309867)) (node (node (lf 14698111123) (lf 927837185984806952) (lf 14698111123) (lf 14698111123)) (node (lf 59929625468997) (lf 7305739390291907379208) (lf 59929625468997) (lf 59929625468997)) (node (lf 16846315731) (lf 8117513259410799607882) (lf 16846315731) (lf 16846315731)) (lf 3473755)) (node (node (lf 88859811120682653817520134) (lf 112155823800372) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1761367) (lf 111057922768908) (lf 1761367) (lf 1761367)) (lf 141303956185305) (lf 878307490654584856))))) (node (node (node (node (node (lf 155655) (lf 1116999920173121560) (lf 155655) (lf 155655)) (node (lf 1035927981531652258) (lf 138546787287092) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 119311441748167) (lf 1098993765584617484) (lf 119311441748167) (lf 119311441748167)) (lf 9445854497302812360888)) (node (node (lf 13624369291) (lf 16107044931) (lf 13624369291) (lf 13624369291)) (node (lf 9076653869361651925158) (lf 138553095848026) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832738461) (lf 111061815083046) (lf 14832738461) (lf 14832738461)) (lf 17249050873)) (node (node (lf 1677910035) (lf 864774695634239512) (lf 1677910035) (lf 1677910035)) (node (lf 1581241) (lf 16375513183) (lf 1581241) (lf 1581241)) (node (lf 13282196222757368004648) (lf 134155183489116) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3162419)) (node (node (lf 1286173) (lf 5637570600) (lf 1286173) (lf 1286173)) (node (lf 13758980293) (lf 7748515291257270468616) (lf 13758980293) (lf 13758980293)) (node (lf 66528306159669) (lf 990902975944425546) (lf 66528306159669) (lf 66528306159669)) (lf 3318163))) (node (node (node (lf 1597587) (lf 117658683621416) (lf 1597587) (lf 1597587)) (node (lf 11142328850567594819598) (lf 105565599039546) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 66526426882073) (lf 111060607123476) (lf 66526426882073) (lf 66526426882073)) (lf 16846250203)) (node (node (lf 5301985295) (lf 1135043458626453624) (lf 5301985295) (lf 5301985295)) (node (lf 35737953542169) (lf 8043744299713359953998) (lf 35737953542169) (lf 35737953542169)) (node (lf 106994141370981130044981282) (lf 107764085456946) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293443)) (node (node (lf 1253401) (lf 113259898847256) (lf 1253401) (lf 1253401)) (node (lf 97926681115943859833552900) (lf 972892974609006674) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 68726792478797) (lf 7748515317645549535288) (lf 68726792478797) (lf 68726792478797)) (lf 3522875)) (node (node (lf 270363) (lf 688168) (lf 270363) (lf 270363)) (node (lf 1071970524325265550) (lf 9003001974662858768392) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 138555110105316) (lf 1044956067077619804) (lf 138555110105316) (lf 138555110105316)) (lf 3342701))) (node (node (node (lf 2617368583) (lf 13086916660) (lf 2617368583) (lf 2617368583)) (node (lf 63225878470707) (lf 131954281152576) (lf 63225878470707) (lf 63225878470707)) (node (lf 138003542139083) (lf 9002839851673342902292) (lf 138003542139083) (lf 138003542139083)) (lf 17249050869)) (node (node (lf 1187983) (lf 9664102416) (lf 1187983) (lf 1187983)) (node (lf 136351858475160) (lf 9932890132) (lf 136351858475160) (lf 136351858475160)) (node (lf 1876069) (lf 12348915768) (lf 1876069) (lf 1876069)) (lf 3522833)) (node (node (lf 119307280507017) (lf 95667980976156) (lf 119307280507017) (lf 119307280507017)) (node (lf 1035941177349128326) (lf 828737101985054728) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040943823) (lf 9003002001051137835064) (lf 16040943823) (lf 16040943823)) (lf 3211591)) (node (node (lf 1269903) (lf 9150404811357684154414) (lf 1269903) (lf 1269903)) (node (lf 102158438020456222074355730) (lf 14764703756) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 16577650871) (lf 3449251))) (node (node (node (lf 22541666230281) (lf 12885426211) (lf 22541666230281) (lf 22541666230281)) (node (lf 1387172460663054386) (lf 117661569302606) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 68725718605901) (lf 8560235087493820203028) (lf 68725718605901) (lf 68725718605901)) (lf 2105583)) (node (node (lf 29139004497941) (lf 138548129792016) (lf 29139004497941) (lf 29139004497941)) (node (lf 2072769) (lf 13154902084) (lf 2072769) (lf 2072769)) (node (lf 16040927463) (lf 118760812511306) (lf 16040927463) (lf 16040927463)) (lf 3359007)) (node (node (lf 7969822190145161576584) (lf 119857237147676) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8043708269824413548682) (lf 97865662087176) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1974505) (lf 972885278900027460) (lf 1974505) (lf 1974505)) (lf 3277139)) (node (node (lf 1319065) (lf 918839882200645684) (lf 1319065) (lf 1319065)) (node (lf 64327135158293) (lf 1098979471933243404) (lf 64327135158293) (lf 64327135158293)) (lf 136905775554777) (lf 1597475)))) (node (node (node (node (lf 1106053) (lf 10940022812) (lf 1106053) (lf 1106053)) (node (lf 31338833174537) (lf 7527136373262611120182) (lf 31338833174537) (lf 31338833174537)) (node (lf 119311441649815) (lf 1098997064119549964) (lf 119311441649815) (lf 119311441649815)) (lf 9445854496202495295672)) (node (node (lf 15944059559941) (lf 16912449571) (lf 15944059559941) (lf 15944059559941)) (node (lf 1515577) (lf 927853679062138956) (lf 1515577) (lf 1515577)) (node (lf 778331) (lf 127554489745446) (lf 778331) (lf 778331)) (lf 2105593)) (node (node (lf 3691175943) (lf 1080947480969248792) (lf 3691175943) (lf 3691175943)) (node (lf 581699) (lf 945863680263340100) (lf 581699) (lf 581699)) (node (lf 1117024664621465828) (lf 7231952430489609371686) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3375413)) (node (node (lf 10478164982626875818004) (lf 918834384642424872) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 120960038027460) (lf 9002893888271801679880) (lf 120960038027460) (lf 120960038027460)) (node (lf 68727329300565) (lf 8117540285406610391122) (lf 68727329300565) (lf 68727329300565)) (lf 3228003))) (node (node (node (lf 1409359877) (lf 138549404860456) (lf 1409359877) (lf 1409359877)) (node (lf 131403384938639) (lf 117660227125306) (lf 131403384938639) (lf 131403384938639)) (node (lf 14564384921) (lf 127553281785876) (lf 14564384921) (lf 14564384921)) (lf 2072701)) (node (node (lf 13892706443) (lf 7526956208386795044880) (lf 13892706443) (lf 13892706443)) (node (lf 66524279119897) (lf 666607518017028104) (lf 66524279119897) (lf 66524279119897)) (node (lf 1876163) (lf 118759201898546) (lf 1876163) (lf 1876163)) (lf 3211529)) (node (node (lf 48932092846101) (lf 131951596797976) (lf 48932092846101) (lf 48932092846101)) (node (lf 1026932878448541828) (lf 990910671653404760) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13429788191944845590604) (lf 9002893914660080746552) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3440961)) (node (node (lf 221207) (lf 16643981352) (lf 221207) (lf 221207)) (node (lf 1974477) (lf 909808493555515404) (lf 1974477) (lf 1974477)) (lf 8121147479) (lf 3441009))) (node (node (node (lf 11208302727) (lf 837769597188259894) (lf 11208302727) (lf 11208302727)) (node (lf 92487031319405306755432466) (lf 9150503900445091135552) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 120410684874907) (lf 8117450179329202356244) (lf 120410684874907) (lf 120410684874907)) (lf 1056887)) (node (node (lf 5570207763) (lf 819734302656217104) (lf 5570207763) (lf 5570207763)) (node (lf 11585104751532957909018) (lf 891794096455729172) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7852630117) (lf 118760409858116) (lf 7852630117) (lf 7852630117)) (lf 3326229)) (node (node (lf 119307817394325) (lf 10469408796) (lf 119307817394325) (lf 119307817394325)) (node (lf 50033081294923) (lf 74774038544392) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040714415) (lf 7748542345840383574084) (lf 16040714415) (lf 16040714415)) (lf 3162443)) (node (node (lf 855771900466610318) (lf 113261375242286) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1089988771729391762) (lf 828753594659684364) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 66528440295513) (lf 3219847))) (node (node (node (lf 84122371432583) (lf 13691543628) (lf 84122371432583) (lf 84122371432583)) (node (lf 31339772796967) (lf 138552290541646) (lf 31339772796967) (lf 31339772796967)) (node (lf 51132995575837) (lf 8560262109091584475156) (lf 51132995575837) (lf 51132995575837)) (lf 2056383)) (node (node (lf 83418980732527781374738436) (lf 7084252369413516525592) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 516155) (lf 13556768842) (lf 516155) (lf 516155)) (node (lf 16040911047) (lf 134153975529546) (lf 16040911047) (lf 16040911047)) (lf 3162407)) (node (node (lf 6107144219) (lf 7896125283639350624284) (lf 6107144219) (lf 6107144219)) (node (lf 1679437) (lf 115457848393736) (lf 1679437) (lf 1679437)) (node (lf 7718199347) (lf 9003002007648207601732) (lf 7718199347) (lf 7718199347)) (lf 3408215)) (node (node (lf 352291) (lf 13825065012) (lf 352291) (lf 352291)) (node (lf 64327403610181) (lf 990899676335603724) (lf 64327403610181) (lf 64327403610181)) (lf 136905775325369) (lf 89619861766160)))) (node (node (node (node (lf 1597573) (lf 10939170856) (lf 1597573) (lf 1597573)) (node (lf 1333096278779019272) (lf 12214501430) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 1108004270019068102) (lf 1099005860212703244) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 8389615707)) (node (node (lf 9887797112474035109892) (lf 112163272949836) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 66524279136309) (lf 1080976068271833164) (lf 66524279136309) (lf 66524279136309)) (node (lf 2105565) (lf 12348489770) (lf 2105565) (lf 2105565)) (lf 2105537)) (node (node (lf 12282175639) (lf 819738700702728216) (lf 12282175639) (lf 12282175639)) (node (lf 1630403) (lf 945864779774967878) (lf 1630403) (lf 1630403)) (node (lf 136355549880548) (lf 7748515307749944885286) (lf 136355549880548) (lf 136355549880548)) (lf 3424567)) (node (node (lf 10537361557) (lf 102260219002920) (lf 10537361557) (lf 10537361557)) (node (lf 12322920488879339913230) (lf 8117513223126915891208) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 112434676543674628493180980) (lf 990907373990936658) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 3178857))) (node (node (node (lf 4630683653) (lf 107214597963828) (lf 4630683653) (lf 4630683653)) (node (lf 1974447) (lf 138550948364346) (lf 1974447) (lf 1974447)) (node (lf 1794139) (lf 7748380189865518874644) (lf 1794139) (lf 1794139)) (lf 14020102025499227619436)) (node (node (lf 7600842263877932630150) (lf 79168327188496) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 66524279021593) (lf 945830694914506760) (lf 66524279021593) (lf 66524279021593)) (node (lf 1892547) (lf 134152364916786) (lf 1892547) (lf 1892547)) (lf 3195149)) (node (node (lf 84628054252200188107210772) (lf 8043699234030272217112) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 56630687948871) (lf 1044956066809110620) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584211023) (lf 8117513249515194957880) (lf 7584211023) (lf 7584211023)) (lf 3547567)) (node (node (lf 778263) (lf 1117004865827602472) (lf 778263) (lf 778263)) (node (lf 1728595) (lf 11140382732) (lf 1728595) (lf 1728595)) (lf 16712130803) (lf 3539313))) (node (node (node (lf 11208417415) (lf 13087719478) (lf 11208417415) (lf 11208417415)) (node (lf 1089971177395601554) (lf 113263388508236) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 990912328639266970) (lf 8117459186528457113620) (lf 990912328639266970) (lf 990912328639266970)) (lf 1007727)) (node (node (lf 12013707411) (lf 7527136352371890192400) (lf 12013707411) (lf 12013707411)) (node (lf 16845856923) (lf 990873288258060308) (lf 16845856923) (lf 16845856923)) (node (lf 15638241477) (lf 134153572876356) (lf 15638241477) (lf 15638241477)) (lf 3473689)) (node (node (lf 101715631349897) (lf 100066027552796) (lf 101715631349897) (lf 101715631349897)) (node (lf 99739700883462732043010058) (lf 7748299118475156291592) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13577380161132323242088) (lf 909834884116725828) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3293515)) (node (node (lf 2214797329) (lf 136351119769646) (lf 2214797329) (lf 2214797329)) (node (lf 48933972369477) (lf 882806686598234124) (lf 48933972369477) (lf 48933972369477)) (lf 66527500640313) (lf 3441021))) (node (node (node (lf 83572078723204) (lf 688163) (lf 83572078723204) (lf 83572078723204)) (node (lf 101717107957927) (lf 16643981396) (lf 101717107957927) (lf 101717107957927)) (node (lf 12839352759550854397980) (lf 990873289130475540) (lf 12839352759550854397980) (lf 12839352759550854397980)) (lf 1153058960071049406)) (node (node (lf 86321931657349) (lf 83566373699608) (lf 86321931657349) (lf 86321931657349)) (node (lf 1564859) (lf 14496292952) (lf 1564859) (lf 1564859)) (node (lf 15503777959) (lf 14093746258) (lf 15503777959) (lf 15503777959)) (lf 3424553)) (node (node (lf 12550643867) (lf 1080949679992766492) (lf 12550643867) (lf 12550643867)) (node (lf 59929625469003) (lf 9127690248) (lf 59929625469003) (lf 59929625469003)) (node (lf 16443662515) (lf 7969939304621831503942) (lf 16443662515) (lf 16443662515)) (lf 3342681)) (node (node (lf 1368103) (lf 16107044916) (lf 1368103) (lf 1368103)) (node (lf 51132995510293) (lf 972888576092618764) (lf 51132995510293) (lf 51132995510293)) (lf 136905641238745) (lf 107212584583192)))) (node (node (node (node (lf 1597575) (lf 327715) (lf 1597575) (lf 1597575)) (node (lf 10994736874783047434250) (lf 138550679928886) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1108003719927611542) (lf 97866467393556) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 16980599019)) (node (node (lf 1140973575) (lf 136352529055828) (lf 1140973575) (lf 1140973575)) (node (lf 31339772715033) (lf 9298239989218691383372) (lf 31339772715033) (lf 31339772715033)) (node (lf 140752254075040) (lf 15570108458) (lf 140752254075040) (lf 140752254075040)) (lf 3219847)) (node (node (lf 12282159239) (lf 7527136356769936703512) (lf 12282159239) (lf 12282159239)) (node (lf 55531042086981) (lf 108858899685446) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040943819) (lf 9002956955159259398182) (lf 16040943819) (lf 16040943819)) (lf 3359035)) (node (node (lf 121506840682645) (lf 105558753935400) (lf 121506840682645) (lf 121506840682645)) (node (lf 16040714439) (lf 972852293551194120) (lf 16040714439) (lf 16040714439)) (node (lf 1135043461982863588) (lf 1098993765584830546) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3195245))) (node (node (node (lf 107762072748165) (lf 1597492) (lf 107762072748165) (lf 107762072748165)) (node (lf 1974417) (lf 113262583201856) (lf 1974417) (lf 1974417)) (node (lf 104576584825608357357895706) (lf 7453313349478921994260) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 139105067245789)) (node (node (lf 1224988445433233416) (lf 918813493921382416) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 136902151184537) (lf 107764957872140) (lf 136902151184537) (lf 136902151184537)) (node (lf 1925283) (lf 115461069619256) (lf 1925283) (lf 1925283)) (lf 3408145)) (node (node (lf 84122774184073) (lf 10469310492) (lf 84122774184073) (lf 84122774184073)) (node (lf 12027736550504384708614) (lf 127550597431391) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175194347) (lf 8560262128882793775160) (lf 16175194347) (lf 16175194347)) (lf 3260741)) (node (node (lf 1319063) (lf 138546787287080) (lf 1319063) (lf 1319063)) (node (lf 102158438020456222141603906) (lf 13153894412) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 16577880279) (lf 3342709))) (node (node (node (lf 1122313) (lf 1080963977066709046) (lf 1122313) (lf 1122313)) (node (lf 64325255864371) (lf 131955086458956) (lf 64325255864371) (lf 64325255864371)) (node (lf 1810525) (lf 909808495837659156) (lf 1810525) (lf 1810525)) (lf 909407)) (node (node (lf 12013756563) (lf 117657408552976) (lf 12013756563) (lf 12013756563)) (node (lf 12953542813) (lf 1564714) (lf 12953542813) (lf 12953542813)) (node (lf 7449944167) (lf 127556637229126) (lf 7449944167) (lf 7449944167)) (lf 3391773)) (node (node (lf 6789122479188201341064) (lf 112160655638556) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 120410282221707) (lf 666607518889443336) (lf 120410282221707) (lf 120410282221707)) (node (lf 1657395039200706664) (lf 8560235113882099269700) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3490127)) (node (node (lf 10805813393) (lf 918834384642424884) (lf 10805813393) (lf 10805813393)) (node (lf 64327672045651) (lf 972878680487821324) (lf 64327672045651) (lf 64327672045651)) (lf 113643491687329514818043960) (lf 3383707))) (node (node (node (lf 5033271307) (lf 14362894422) (lf 5033271307) (lf 5033271307)) (node (lf 135802102669479) (lf 136353804124246) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832853149) (lf 97867675353126) (lf 14832853149) (lf 14832853149)) (lf 8658067521)) (node (node (lf 83572884127876) (lf 918817891967893528) (lf 83572884127876) (lf 83572884127876)) (node (lf 1441187619047669792) (lf 884799) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 62129454227497) (lf 14496399448) (lf 62129454227497) (lf 62129454227497)) (lf 3326251)) (node (node (lf 12550627467) (lf 100059182432296) (lf 12550627467) (lf 12550627467)) (node (lf 51132458639373) (lf 7969822176946659196936) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846315699) (lf 8117540281008563880010) (lf 16846315699) (lf 16846315699)) (lf 3490139)) (node (node (lf 100617059360903) (lf 1135019264605519924) (lf 100617059360903) (lf 100617059360903)) (node (lf 48934106587207) (lf 1098989367538040844) (lf 48934106587207) (lf 48934106587207)) (lf 141303956185273) (lf 10939990040))))) (node (node (node (node (node (lf 155659) (lf 89620667072540) (lf 155659) (lf 155659)) (node (lf 1035923583015338118) (lf 102266795671606) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 135804250415315) (lf 990910671452045324) (lf 135804250415315) (lf 135804250415315)) (lf 9445854497302812229816)) (node (node (lf 111061010333835) (lf 16107724912) (lf 111061010333835) (lf 111061010333835)) (node (lf 9076653869361651925142) (lf 136355548954736) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980353181) (lf 115459861659686) (lf 16980353181) (lf 16980353181)) (lf 17249050865)) (node (node (lf 3691192343) (lf 10200973336) (lf 3691192343) (lf 3691192343)) (node (lf 2105537) (lf 97863783407666) (lf 2105537) (lf 2105537)) (node (lf 136905372803303) (lf 15570141288) (lf 136905372803303) (lf 136905372803303)) (lf 3277107)) (node (node (lf 15944730714125) (lf 138546787024936) (lf 15944730714125) (lf 15944730714125)) (node (lf 14832738507) (lf 7969876220142187741192) (lf 14832738507) (lf 14832738507)) (node (lf 68727597867093) (lf 9003002010946742485066) (lf 68727597867093) (lf 68727597867093)) (lf 3514795))) (node (node (node (lf 7158066364012550996100) (lf 117660831105064) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745419407) (lf 112162668904506) (lf 11745419407) (lf 11745419407)) (node (lf 66526426865689) (lf 115458653700116) (lf 66526426865689) (lf 66526426865689)) (lf 16846250171)) (node (node (lf 9731956875) (lf 5756068777307456864272) (lf 9731956875) (lf 9731956875)) (node (lf 66524816023605) (lf 9298122896727891165262) (lf 66524816023605) (lf 66524816023605)) (node (lf 1892581) (lf 108863597101106) (lf 1892581) (lf 1892581)) (lf 3318163)) (node (node (lf 13745439023113) (lf 10201235480) (lf 13745439023113) (lf 13745439023113)) (node (lf 125907840311429) (lf 990907373118521426) (lf 125907840311429) (lf 125907840311429)) (node (lf 68727060930661) (lf 7969876246530466807864) (lf 68727060930661) (lf 68727060930661)) (lf 3350935)) (node (node (lf 270359) (lf 14362001448) (lf 270359) (lf 270359)) (node (lf 1695949) (lf 9003056017858387312648) (lf 1695949) (lf 1695949)) (node (lf 2023543) (lf 9003056064037875679324) (lf 2023543) (lf 2023543)) (lf 3285391))) (node (node (node (lf 4765048839) (lf 117658683621428) (lf 4765048839) (lf 4765048839)) (node (lf 63225610002451) (lf 136352327729216) (lf 63225610002451) (lf 63225610002451)) (node (lf 121510733373595) (lf 7453367392674450538516) (lf 121510733373595) (lf 121510733373595)) (lf 17249050845)) (node (node (lf 1187977) (lf 918813493921480720) (lf 1187977) (lf 1187977)) (node (lf 1116998273120780440) (lf 747678908379611156) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 7315726437) (lf 134152767569976) (lf 7315726437) (lf 7315726437)) (lf 3178773)) (node (node (lf 119309428007063) (lf 8855220867485170778140) (lf 119309428007063) (lf 119309428007063)) (node (lf 1035945575395639430) (lf 882780298318807048) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943791) (lf 1044936275868319800) (lf 16040943791) (lf 16040943791)) (lf 3260743)) (node (node (lf 1564827) (lf 102266258800686) (lf 1564827) (lf 1564827)) (node (lf 133605361344659) (lf 15570108428) (lf 133605361344659) (lf 133605361344659)) (lf 9150697582724241866934) (lf 3506553))) (node (node (node (lf 9739988966106397196292) (lf 12886237248) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11363716797751741530132) (lf 119860592590926) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 51133398229021) (lf 945837292856688660) (lf 51133398229021) (lf 51133398229021)) (lf 2105535)) (node (node (lf 46731190542357) (lf 9298077826646756917264) (lf 46731190542357) (lf 46731190542357)) (node (lf 2072733) (lf 13154115652) (lf 2072733) (lf 2072733)) (node (lf 16577798375) (lf 120959835799626) (lf 16577798375) (lf 16577798375)) (lf 3408159)) (node (node (lf 7969822190145161560200) (lf 131951865233436) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8634004080183119200394) (lf 101164197019656) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2105585) (lf 9002983993249698086980) (lf 2105585) (lf 2105585)) (lf 3293523)) (node (node (lf 1319057) (lf 105558753935412) (lf 1319057) (lf 1319057)) (node (lf 51133264076869) (lf 909834881834975244) (lf 51133264076869) (lf 51133264076869)) (lf 136905775554745) (lf 878285499884830736)))) (node (node (node (node (lf 1138821) (lf 10469531676) (lf 1138821) (lf 1138821)) (node (lf 57728185999399) (lf 864791189650931766) (lf 57728185999399) (lf 57728185999399)) (node (lf 135804116164807) (lf 1044956066809085964) (lf 135804116164807) (lf 135804116164807)) (lf 2056315)) (node (node (lf 42333143965709) (lf 16912449603) (lf 42333143965709) (lf 42333143965709)) (node (lf 35737953558581) (lf 8043708269816829296716) (lf 35737953558581) (lf 35737953558581)) (node (lf 778327) (lf 11140956198) (lf 778327) (lf 778327)) (lf 17249018049)) (node (node (lf 5838921751) (lf 1116976278525083672) (lf 5838921751) (lf 5838921751)) (node (lf 614467) (lf 972885278027612228) (lf 614467) (lf 614467)) (node (lf 131957033582820) (lf 7969822193439333613606) (lf 131957033582820) (lf 131957033582820)) (lf 3424565)) (node (node (lf 10478164982626875817996) (lf 100061195714600) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1695823) (lf 9002902895471056437256) (lf 1695823) (lf 1695823)) (node (lf 68727329169461) (lf 972892975481421906) (lf 68727329169461) (lf 68727329169461)) (lf 3260771))) (node (node (node (lf 4630585349) (lf 107214061076526) (lf 4630585349) (lf 4630585349)) (node (lf 1071961176664227982) (lf 119859250413626) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 136903762043033) (lf 9932996628) (lf 136903762043033) (lf 136903762043033)) (lf 68727732084845)) (node (node (lf 11745222791) (lf 7084252365015470014480) (lf 11745222791) (lf 11745222791)) (node (lf 35737953443865) (lf 12818907144) (lf 35737953443865) (lf 35737953443865)) (node (lf 1876131) (lf 120958225186866) (lf 1876131) (lf 1876131)) (lf 3293449)) (node (node (lf 48932092846089) (lf 136349643374616) (lf 48932092846089) (lf 48932092846089)) (node (lf 125357547602052) (lf 1044953867785855064) (lf 125357547602052) (lf 125357547602052)) (node (lf 1957999) (lf 8117477220718175928376) (lf 1957999) (lf 1957999)) (lf 3473729)) (node (node (lf 221199) (lf 16912449576) (lf 221199) (lf 221199)) (node (lf 1679505) (lf 945837291111350284) (lf 1679505) (lf 1679505)) (lf 8121147447) (lf 3457393))) (node (node (node (lf 13355786375) (lf 864791194952532022) (lf 13355786375) (lf 13355786375)) (node (lf 133603213631667) (lf 9298077853035035983936) (lf 133603213631667) (lf 133603213631667)) (node (lf 138003407855771) (lf 8560172037099036901396) (lf 138003407855771) (lf 138003407855771)) (lf 1056879)) (node (node (lf 5570453523) (lf 102264245534736) (lf 5570453523) (lf 5570453523)) (node (lf 11585104751532957843482) (lf 909808494965243924) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7315693637) (lf 120959433146436) (lf 7315693637) (lf 7315693637)) (lf 3375385)) (node (node (lf 101715094446217) (lf 85767544537116) (lf 101715094446217) (lf 101715094446217)) (node (lf 58829174317131) (lf 81372987424776) (lf 58829174317131) (lf 58829174317131)) (node (lf 8855513644349823500462) (lf 7969903274725300846660) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3195211)) (node (node (lf 2214830105) (lf 11677630510) (lf 2214830105) (lf 2214830105)) (node (lf 1089990970752647314) (lf 1044926379994693644) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 66528306077785) (lf 3375485))) (node (node (node (lf 684626317392527492) (lf 13691805772) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 93694038668630720082395158) (lf 14362001492) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 68725718556701) (lf 972858890620960788) (lf 68725718556701) (lf 68725718556701)) (lf 2023663)) (node (node (lf 83418980840614172431630340) (lf 85772107743256) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 516151) (lf 14094426194) (lf 516151) (lf 516151)) (node (lf 16040911015) (lf 118761349382226) (lf 16040911015) (lf 16040911015)) (lf 3211559)) (node (node (lf 6107389979) (lf 8043699236229295472668) (lf 6107389979) (lf 6107389979)) (node (lf 51132458688581) (lf 118756383326216) (lf 51132458688581) (lf 51132458688581)) (node (lf 16577896691) (lf 1044942872938086468) (lf 16577896691) (lf 16577896691)) (lf 3424599)) (node (node (lf 417827) (lf 688180) (lf 417827) (lf 417827)) (node (lf 48933972254741) (lf 1044942872669356044) (lf 48933972254741) (lf 48933972254741)) (lf 141303956283625) (lf 819744752043212816)))) (node (node (node (node (lf 1138823) (lf 13086654504) (lf 1138823) (lf 1138823)) (node (lf 10920940896786378440712) (lf 119858981978166) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 972895731106496662) (lf 134148204101644) (lf 972895731106496662) (lf 972895731106496662)) (lf 8389615675)) (node (node (lf 9887797112474236461060) (lf 963882483530252364) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 35737953558569) (lf 1117004865827668044) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810593) (lf 13288128554) (lf 1810593) (lf 1810593)) (lf 3162371)) (node (node (lf 14429659287) (lf 9150404799263056248856) (lf 14429659287) (lf 14429659287)) (node (lf 1663171) (lf 972886377539240006) (lf 1663171) (lf 1663171)) (node (lf 7315742795) (lf 7969876236634862157862) (lf 7315742795) (lf 7315742795)) (lf 3473719)) (node (node (lf 121506572230805) (lf 12885426216) (lf 121506572230805) (lf 121506572230805)) (node (lf 13893198023) (lf 945830695786921992) (lf 13893198023) (lf 13893198023)) (node (lf 139104933028083) (lf 9003002015344788996178) (lf 139104933028083) (lf 139104933028083)) (lf 3211625))) (node (node (node (lf 10000343173) (lf 102265520603188) (lf 10000343173) (lf 10000343173)) (node (lf 16174817455) (lf 918836584202731578) (lf 16174817455) (lf 16174817455)) (node (lf 51133398278219) (lf 7969741118750436147220) (lf 51133398278219) (lf 51133398278219)) (lf 14020102025499227619420)) (node (node (lf 1187857) (lf 819734300642836496) (lf 1187857) (lf 1187857)) (node (lf 106115288719513) (lf 990866690986729480) (lf 106115288719513) (lf 106115288719513)) (node (lf 1892515) (lf 107764488110136) (lf 1892515) (lf 1892515)) (lf 3293453)) (node (node (lf 84628054252196339615170568) (lf 9150503878454858579992) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12027736550504854511682) (lf 120959097733212) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7584210991) (lf 945857084065988664) (lf 7584210991) (lf 7584210991)) (lf 3178821)) (node (node (lf 516111) (lf 1135019264605519912) (lf 516111) (lf 516111)) (node (lf 50033618231379) (lf 344076) (lf 50033618231379) (lf 50033618231379)) (lf 16712130791) (lf 3178869))) (node (node (node (lf 13355901063) (lf 918841538581725238) (lf 13355901063) (lf 13355901063)) (node (lf 1089973376418857106) (lf 13690896460) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1126020867820241050) (lf 7748542319452104507412) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 1007711)) (node (node (lf 14161191059) (lf 112159850332176) (lf 14161191059) (lf 14161191059)) (node (lf 138001260109979) (lf 1044916484390510612) (lf 138001260109979) (lf 138001260109979)) (node (lf 16443547845) (lf 111063962566726) (lf 16443547845) (lf 16443547845)) (lf 3490073)) (node (node (lf 119307817394313) (lf 102265050841116) (lf 119307817394313) (lf 119307817394313)) (node (lf 99740291179273090748661770) (lf 7969660047360073564168) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1657386792662171752) (lf 9002920942854914785348) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3391821)) (node (node (lf 4362346521) (lf 138550143057966) (lf 4362346521) (lf 4362346521)) (node (lf 64327403610195) (lf 891813885987192844) (lf 64327403610195) (lf 64327403610195)) (lf 113643749955258445950943320) (lf 3506557))) (node (node (node (lf 83572548509830) (lf 1335380) (lf 83572548509830) (lf 83572548509830)) (node (lf 101717107957911) (lf 16912449620) (lf 101717107957911) (lf 101717107957911)) (node (lf 105181121517887267174711324) (lf 9003001981259928535060) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 2105473)) (node (node (lf 702645114753925252) (lf 819738698689347608) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1564855) (lf 14765514844) (lf 1564855) (lf 1564855)) (node (lf 9076870068535266164902) (lf 134154512400466) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3457321)) (node (node (lf 14698127515) (lf 9298140883638609985564) (lf 14698127515) (lf 14698127515)) (node (lf 51132458688525) (lf 134149546344456) (lf 51132458688525) (lf 51132458688525)) (node (lf 16577880275) (lf 9002983994349209714758) (lf 16577880275) (lf 16577880275)) (lf 3359067)) (node (node (lf 30239724216359) (lf 16643981364) (lf 30239724216359) (lf 30239724216359)) (node (lf 64327672045589) (lf 990902974870536204) (lf 64327672045589) (lf 64327672045589)) (lf 136905641238713) (lf 107212584681496)))) (node (node (node (node (lf 1204363) (lf 1335336) (lf 1204363) (lf 1204363)) (node (lf 10994736881380117200906) (lf 918834385179476022) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1777753) (lf 101165002326036) (lf 1777753) (lf 1777753)) (lf 16980599003)) (node (node (lf 3154255887) (lf 138551552344148) (lf 3154255887) (lf 3154255887)) (node (lf 66524279136297) (lf 9298276018015710412876) (lf 66524279136297) (lf 66524279136297)) (node (lf 843877) (lf 884778) (lf 843877) (lf 843877)) (lf 3227907)) (node (node (lf 14429642887) (lf 864774696976515096) (lf 14429642887) (lf 14429642887)) (node (lf 11953868503918561476612) (lf 972888576562495562) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16846250187) (lf 9002983976757023670310) (lf 16846250187) (lf 16846250187)) (lf 3391803)) (node (node (lf 14832378013) (lf 1116998268757737512) (lf 14832378013) (lf 14832378013)) (node (lf 13893165199) (lf 9002983960264349253640) (lf 13893165199) (lf 13893165199)) (node (lf 138555110105330) (lf 990910672525819992) (lf 138555110105330) (lf 138555110105330)) (lf 3244397))) (node (node (node (lf 1105927) (lf 112163272884276) (lf 1105927) (lf 1105927)) (node (lf 131954281660560) (lf 12885590080) (lf 131954281660560) (lf 131954281660560)) (node (lf 121510733439179) (lf 7748461254658811691028) (lf 121510733439179) (lf 121510733439179)) (lf 16980599029)) (node (node (lf 1224996691971784716) (lf 79170474672144) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 105565532897432) (lf 120959097602060) (lf 105565532897432) (lf 105565532897432)) (node (lf 1990851) (lf 118759604551736) (lf 1990851) (lf 1990851)) (lf 3440913)) (node (node (lf 101715094462613) (lf 918820090991149084) (lf 101715094462613) (lf 101715094462613)) (node (lf 98531217821735768159698950) (lf 666607512983797768) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175194343) (lf 972878681830260792) (lf 16175194343) (lf 16175194343)) (lf 3293509)) (node (node (lf 1319055) (lf 11677368366) (lf 1319055) (lf 1319055)) (node (lf 102157552558725185994768402) (lf 13556596748) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 16577880247) (lf 3252619))) (node (node (node (lf 13745036271623) (lf 1135007172595253302) (lf 13745036271623) (lf 13745036271623)) (node (lf 64324987412501) (lf 136353133035596) (lf 64324987412501) (lf 64324987412501)) (node (lf 51133398294605) (lf 9002920916466635718676) (lf 51133398294605) (lf 51133398294605)) (lf 115457138689183988937637950)) (node (node (lf 14161240211) (lf 119856431841296) (lf 14161240211) (lf 14161240211)) (node (lf 1532061) (lf 778282) (lf 1532061) (lf 1532061)) (node (lf 7047274567) (lf 13288439878) (lf 7047274567) (lf 7047274567)) (lf 3473693)) (node (node (lf 7969714099905612644488) (lf 113260167282716) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 120410416439435) (lf 9002677715489687502856) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194345) (lf 945863681135755332) (lf 16175194345) (lf 16175194345)) (lf 3539279)) (node (node (lf 1319069) (lf 100061195714612) (lf 1319069) (lf 1319069)) (node (lf 51132995624981) (lf 990893079265738764) (lf 51132995624981) (lf 51132995624981)) (lf 113643749955258445145505848) (lf 3408255))) (node (node (node (lf 2885804043) (lf 14631329882) (lf 2885804043) (lf 2885804043)) (node (lf 100617327796375) (lf 138552827412566) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103053766861) (lf 101166210285606) (lf 139103053766861) (lf 139103053766861)) (lf 8658034801)) (node (node (lf 85771907383428) (lf 83568521183256) (lf 85771907383428) (lf 85771907383428)) (node (lf 1441222253865320504) (lf 1564780) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 66528037642281) (lf 134154915053656) (lf 66528037642281) (lf 66528037642281)) (lf 3359023)) (node (node (lf 14698111115) (lf 102258474123304) (lf 14698111115) (lf 14698111115)) (node (lf 59928551661581) (lf 8117396129536604045320) (lf 59928551661581) (lf 59928551661581)) (node (lf 16309182643) (lf 972888577434910794) (lf 16309182643) (lf 16309182643)) (lf 3539291)) (node (node (lf 127005875364007) (lf 113255335444532) (lf 127005875364007) (lf 127005875364007)) (node (lf 103367511432038939215151126) (lf 972892974139195404) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 141303956054201) (lf 13087473688))))) (node (node (node (node (node (lf 286739) (lf 819744752848519196) (lf 286739) (lf 286739)) (node (lf 1035927981061849222) (lf 7527109351664846848054) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119311441748119) (lf 1044953867785797644) (lf 119311441748119) (lf 119311441748119)) (lf 9187586568371679461560)) (node (node (lf 15944059559947) (lf 16644333688) (lf 15944059559947) (lf 15944059559947)) (node (lf 9076653869361651826838) (lf 138554572243056) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103053652125) (lf 118758396592166) (lf 139103053652125) (lf 139103053652125)) (lf 2105597)) (node (node (lf 5838675991) (lf 918817891967991832) (lf 5838675991) (lf 5838675991)) (node (lf 1597507) (lf 1098983324787834936) (lf 1597507) (lf 1597507)) (node (lf 136905372803301) (lf 134155988795496) (lf 136905372803301) (lf 136905372803301)) (lf 3309875)) (node (node (lf 18143888187405) (lf 864791188308672552) (lf 18143888187405) (lf 18143888187405)) (node (lf 121509793849541) (lf 8117450172732132589576) (lf 121509793849541) (lf 121509793849541)) (node (lf 68727597867061) (lf 1044946171472969802) (lf 68727597867061) (lf 68727597867061)) (lf 3162467))) (node (node (node (lf 1089541) (lf 136350381572136) (lf 1089541) (lf 1089541)) (node (lf 16040452263) (lf 113262180548666) (lf 16040452263) (lf 16040452263)) (node (lf 1549304248486494232) (lf 118757188632596) (lf 1549304248486494232) (lf 1549304248486494232)) (lf 16846119099)) (node (node (lf 9731956871) (lf 7084234350616960499728) (lf 9731956871) (lf 9731956871)) (node (lf 31339638497305) (lf 9298276037806919712880) (lf 31339638497305) (lf 31339638497305)) (node (lf 1925349) (lf 111062620389426) (lf 1925349) (lf 1925349)) (lf 3326211)) (node (node (lf 31337759285257) (lf 117657945423896) (lf 31337759285257) (lf 31337759285257)) (node (lf 125358017388738) (lf 1044950569250971730) (lf 125358017388738) (lf 125358017388738)) (node (lf 68727060930637) (lf 8117450199120411656248) (lf 68727060930637) (lf 68727060930637)) (lf 3375425)) (node (node (lf 270351) (lf 14630469672) (lf 270351) (lf 270351)) (node (lf 1974479) (lf 9932275724) (lf 1974479) (lf 1974479)) (lf 8121147507) (lf 3375473))) (node (node (node (lf 9597689991) (lf 138549404860468) (lf 9597689991) (lf 9597689991)) (node (lf 63225878437907) (lf 138551351017536) (lf 63225878437907) (lf 63225878437907)) (node (lf 138003542139035) (lf 7748515297854340235284) (lf 138003542139035) (lf 138003542139035)) (lf 16980549853)) (node (node (lf 1319057) (lf 79170474770448) (lf 1319057) (lf 1319057)) (node (lf 136352328261784) (lf 860288693830090772) (lf 136352328261784) (lf 136352328261784)) (node (lf 7852597349) (lf 111063828348996) (lf 7852597349) (lf 7852597349)) (lf 3195157)) (node (node (lf 88520954912905) (lf 819740897712701468) (lf 88520954912905) (lf 88520954912905)) (node (lf 8486466157489704943750) (lf 990866690986311688) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911055) (lf 9003056044246666379320) (lf 16040911055) (lf 16040911055)) (lf 3293511)) (node (node (lf 1237135) (lf 105564793733166) (lf 1237135) (lf 1237135)) (node (lf 1089990970954113218) (lf 884748) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 2039929) (lf 3539321))) (node (node (node (lf 9740061023700435124228) (lf 13087801408) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1387172460663054356) (lf 131955220676686) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 68725718605853) (lf 9002956945263654748180) (lf 68725718605853) (lf 68725718605853)) (lf 2056439)) (node (node (lf 46732801155093) (lf 8043708236831480463376) (lf 46732801155093) (lf 46732801155093)) (node (lf 138551351525532) (lf 13289119814) (lf 138551351525532) (lf 138551351525532)) (node (lf 15638257863) (lf 127556905664586) (lf 15638257863) (lf 15638257863)) (lf 3473695)) (node (node (lf 1269787) (lf 136349911810076) (lf 1269787) (lf 1269787)) (node (lf 8634058123378647646346) (lf 107761266884616) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7852679251) (lf 8560280149878373056580) (lf 7852679251) (lf 7852679251)) (lf 3342675)) (node (node (lf 1581217) (lf 1116998268757737524) (lf 1581217) (lf 1581217)) (node (lf 64327672078421) (lf 945863679390810124) (lf 64327672078421) (lf 64327672078421)) (lf 136905775456473) (lf 878287698908119056)))) (node (node (node (node (lf 1204357) (lf 13087506460) (lf 1204357) (lf 1204357)) (node (lf 57727112241161) (lf 9150449851752004452406) (lf 57727112241161) (lf 57727112241161)) (node (lf 135804116164759) (lf 120953527566348) (lf 135804116164759) (lf 135804116164759)) (lf 8389615731)) (node (node (lf 9887797105876965343236) (lf 16913031292) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 31339772813353) (lf 963882476215369804) (lf 31339772813353) (lf 31339772813353)) (node (lf 778319) (lf 134151559610406) (lf 778319) (lf 778319)) (lf 2105585)) (node (node (lf 10268893331) (lf 7084369463003828371480) (lf 10268893331) (lf 10268893331)) (node (lf 680003) (lf 990899676537126980) (lf 680003) (lf 680003)) (node (lf 136355080093924) (lf 8560118003799113007142) (lf 136355080093924) (lf 136355080093924)) (lf 3359031)) (node (node (lf 10478164980977407000588) (lf 1116992771199516712) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 61028197556295) (lf 9002920909869565952008) (lf 61028197556295) (lf 61028197556295)) (node (lf 112434676557187077582389332) (lf 9002984000946279481426) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3309923))) (node (node (node (lf 1409392645) (lf 11678277678) (lf 1409392645) (lf 1409392645)) (node (lf 1581231) (lf 131953878499386) (lf 1581231) (lf 1581231)) (node (lf 16711884953) (lf 134150351650836) (lf 16711884953) (lf 16711884953)) (lf 68727329366109)) (node (node (lf 13892706439) (lf 85771570872336) (lf 13892706439) (lf 13892706439)) (node (lf 66524816023593) (lf 882810539452432392) (lf 66524816023593) (lf 66524816023593)) (node (lf 1925351) (lf 127555295051826) (lf 1925351) (lf 1925351)) (lf 3326217)) (node (node (lf 84626873552489231146975240) (lf 138548666662936) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1026932878448541828) (lf 118754504335448) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7584211051) (lf 909828287046959160) (lf 7584211051) (lf 7584211051)) (lf 3506497)) (node (node (lf 778267) (lf 963882476215304232) (lf 778267) (lf 778267)) (node (lf 1974417) (lf 972858889278226444) (lf 1974417) (lf 1974417)) (lf 7986896983) (lf 3482023))) (node (node (node (lf 11208351879) (lf 878307492667850806) (lf 11208351879) (lf 11208351879)) (node (lf 837769598262853778) (lf 1116998268757901376) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 138003407790235) (lf 882786898073387028) (lf 138003407790235) (lf 138003407790235)) (lf 1056863)) (node (node (lf 10134659219) (lf 837748701165731856) (lf 10134659219) (lf 10134659219)) (node (lf 12550824091) (lf 945837291984273428) (lf 12550824091) (lf 12550824091)) (node (lf 7852564549) (lf 127556503011396) (lf 7852564549) (lf 7852564549)) (lf 3408153)) (node (node (lf 119307280490633) (lf 1080949679992504348) (lf 119307280490633) (lf 119307280490633)) (node (lf 43435877294091) (lf 666607514460258312) (lf 43435877294091) (lf 43435877294091)) (node (lf 1974385) (lf 8117477227315245695044) (lf 1974385) (lf 1974385)) (lf 3244363)) (node (node (lf 2214830097) (lf 117659421818926) (lf 2214830097) (lf 2214830097)) (node (lf 8929206034056095482002) (lf 127550328487948) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 66528306077753) (lf 3391869))) (node (node (node (lf 684626317392527492) (lf 13825761358) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 93696104730989123407855638) (lf 14630469716) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718491165) (lf 9002983966861419020308) (lf 68725718491165) (lf 68725718491165)) (lf 2023615)) (node (node (lf 83418980840616371454885892) (lf 7526974227183351070744) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 516143) (lf 14093639762) (lf 516143) (lf 516143)) (node (lf 16577781959) (lf 120960372670546) (lf 16577781959) (lf 16577781959)) (lf 3309863)) (node (node (lf 10537361555) (lf 7896134290838605381660) (lf 10537361555) (lf 10537361555)) (node (lf 59928551710789) (lf 120955406614536) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846332147) (lf 9003056050843736145988) (lf 16846332147) (lf 16846332147)) (lf 3490135)) (node (node (lf 1368227) (lf 14362001460) (lf 1368227) (lf 1368227)) (node (lf 64327403610133) (lf 107759387836428) (lf 64327403610133) (lf 64327403610133)) (lf 141303956283609) (lf 10939924496)))) (node (node (node (node (lf 1204359) (lf 107214597963816) (lf 1204359) (lf 1204359)) (node (lf 1333122668064743432) (lf 131953610063926) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 1108004270019068054) (lf 91269397528596) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 8255135803)) (node (node (lf 1171471) (lf 981896882039767116) (lf 1171471) (lf 1171471)) (node (lf 35737953558553) (lf 1135019264605585484) (lf 35737953558553) (lf 35737953558553)) (node (lf 2105561) (lf 14496235562) (lf 2105561) (lf 2105561)) (lf 3187075)) (node (node (lf 12282159251) (lf 102264782405656) (lf 12282159251) (lf 12282159251)) (node (lf 1728707) (lf 990900776048754758) (lf 1728707) (lf 1728707)) (node (lf 7315742763) (lf 9002893904764476096550) (lf 7315742763) (lf 7315742763)) (lf 3506487)) (node (node (lf 14832345243) (lf 918839882200645672) (lf 14832345243) (lf 14832345243)) (node (lf 16040714443) (lf 9002956938666584981512) (lf 16040714443) (lf 16040714443)) (node (lf 139104933028069) (lf 1044950569519480914) (lf 139104933028069) (lf 139104933028069)) (lf 3309929))) (node (node (node (lf 13221568645) (lf 105564055535668) (lf 13221568645) (lf 13221568645)) (node (lf 1581201) (lf 981886979388637242) (lf 1581201) (lf 1581201)) (node (lf 67626072694811) (lf 9002758786880050085908) (lf 67626072694811) (lf 67626072694811)) (lf 14020102025499227553884)) (node (node (lf 9346855575561) (lf 864770297587630096) (lf 9346855575561) (lf 9346855575561)) (node (lf 136902151184567) (lf 1564684) (lf 136902151184567) (lf 136902151184567)) (node (lf 1990891) (lf 108863999754296) (lf 1990891) (lf 1990891)) (lf 3326221)) (node (node (lf 84628054252200188107210760) (lf 1080947480969510936) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12027664488512300269574) (lf 120953527591004) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7449960527) (lf 9002956965054864048184) (lf 7449960527) (lf 7449960527)) (lf 3195205)) (node (node (lf 86441664369572614215221262) (lf 117653516222504) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 63227757764691) (lf 11945787404) (lf 63227757764691) (lf 63227757764691)) (lf 16712130775) (lf 3277173))) (node (node (node (lf 13356032135) (lf 100066497560630) (lf 13356032135) (lf 13356032135)) (node (lf 8929061901273685835922) (lf 117661435084876) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1126020867820175514) (lf 7969903248337021779988) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 974959)) (node (node (lf 12013723795) (lf 113259361976336) (lf 12013723795) (lf 12013723795)) (node (lf 1126004372998078618) (lf 81371108990996) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 134155989721284) (lf 118760544075846) (lf 134155989721284) (lf 134155989721284)) (lf 3522841)) (node (node (lf 119309428072601) (lf 105563585773596) (lf 119309428072601) (lf 119309428072601)) (node (lf 99740291233316286277107722) (lf 8117233999950018412552) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1657395039200723052) (lf 7969939303522319876164) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3359055)) (node (node (lf 4362346513) (lf 864791188308672564) (lf 4362346513) (lf 4362346513)) (node (lf 48933972369429) (lf 909828284765110284) (lf 48933972369429) (lf 48933972369429)) (lf 113643749955258445950943288) (lf 3539325))) (node (node (node (lf 83572548509828) (lf 688195) (lf 83572548509828) (lf 83572548509828)) (node (lf 135802102669491) (lf 119861129461846) (lf 135802102669491) (lf 135802102669491)) (node (lf 14832853197) (lf 9003056024455457079316) (lf 14832853197) (lf 14832853197)) (lf 8658067577)) (node (node (lf 702645114753925252) (lf 864774695634141208) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1564847) (lf 14764728412) (lf 1564847) (lf 1564847)) (node (lf 1908841) (lf 120960775323736) (lf 1908841) (lf 1908841)) (lf 3162411)) (node (node (lf 12550627475) (lf 11677319208) (lf 12550627475) (lf 12550627475)) (node (lf 59928551710733) (lf 7231952413996934955016) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577880243) (lf 9003002008747719229510) (lf 16577880243) (lf 16577880243)) (lf 3391835)) (node (node (lf 88859811084653856798556166) (lf 16912449588) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 64327135043605) (lf 1044946171204288524) (lf 64327135043605) (lf 64327135043605)) (lf 136905641107641) (lf 878301993096364056)))) (node (node (node (node (lf 1335435) (lf 548904) (lf 1335435) (lf 1335435)) (node (lf 1433647) (lf 9150503894947532996662) (lf 1433647) (lf 1433647)) (node (lf 66526426882133) (lf 107762072190996) (lf 66526426882133) (lf 66526426882133)) (lf 16980598971)) (node (node (lf 5301739535) (lf 981902379597906006) (lf 5301739535) (lf 5301739535)) (node (lf 66524279136281) (lf 963883575726997582) (lf 66524279136281) (lf 66524279136281)) (node (lf 942181) (lf 16375513130) (lf 942181) (lf 942181)) (lf 3260675)) (node (node (lf 14429905047) (lf 9150449835259330035736) (lf 14429905047) (lf 14429905047)) (node (lf 11953940561512599404548) (lf 990902975072010314) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 137454927306954) (lf 1044950569250865194) (lf 137454927306954) (lf 137454927306954)) (lf 3440955)) (node (node (lf 14832345237) (lf 13690830888) (lf 14832345237) (lf 14832345237)) (node (lf 16040714383) (lf 8560280116893024223240) (lf 16040714383) (lf 16040714383)) (node (lf 136355885498596) (lf 9003002018643323879512) (lf 136355885498596) (lf 136355885498596)) (lf 3260781))) (node (node (node (lf 2617319431) (lf 113260637044788) (lf 2617319431) (lf 2617319431)) (node (lf 1466419) (lf 117660629778496) (lf 1466419) (lf 1466419)) (node (lf 138003542139091) (lf 7969822183543728963604) (lf 138003542139091) (lf 138003542139091)) (lf 16980599005)) (node (node (lf 1224996691971784712) (lf 1116971880478474256) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 136352328261814) (lf 12818677772) (lf 136352328261814) (lf 136352328261814)) (node (lf 1990819) (lf 120958627840056) (lf 1990819) (lf 1990819)) (lf 3457297)) (node (node (lf 119307280507029) (lf 927827290380107804) (lf 119307280507029) (lf 119307280507029)) (node (lf 1035945575865442498) (lf 9126903816) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16175194319) (lf 9002983986652628320312) (lf 16175194319) (lf 16175194319)) (lf 3342661)) (node (node (lf 1564833) (lf 927837185984856110) (lf 1564833) (lf 1564833)) (node (lf 102158438002440724053245970) (lf 14093533196) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16577781975) (lf 3375481))) (node (node (node (lf 22541666164743) (lf 13087752250) (lf 22541666164743) (lf 22541666164743)) (node (lf 64325255864341) (lf 138552156323916) (lf 64325255864341) (lf 64325255864341)) (node (lf 68725718605909) (lf 7969939277134040809492) (lf 68725718605909) (lf 68725718605909)) (lf 2105595)) (node (node (lf 14161436819) (lf 131951059927056) (lf 14161436819) (lf 14161436819)) (node (lf 2072763) (lf 12819251250) (lf 2072763) (lf 2072763)) (node (lf 7047274535) (lf 134153707094086) (lf 7047274535) (lf 7047274535)) (lf 3490077)) (node (node (lf 7969822190145161576596) (lf 10469670940) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 129206509461643) (lf 91268592222216) (lf 129206509461643) (lf 129206509461643)) (node (lf 1974511) (lf 9002956971651933814852) (lf 1974511) (lf 1974511)) (lf 3162451)) (node (node (lf 10805780625) (lf 1116992771199516724) (lf 10805780625) (lf 10805780625)) (node (lf 64327135158341) (lf 1044936275599491084) (lf 64327135158341) (lf 64327135158341)) (lf 113643749955257345633878072) (lf 3506559))) (node (node (node (lf 5033517067) (lf 16107044899) (lf 5033517067) (lf 5033517067)) (node (lf 135801968418983) (lf 131956025983066) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103053766813) (lf 107763280150566) (lf 139103053766813) (lf 139103053766813)) (lf 8658034753)) (node (node (lf 85772108734596) (lf 95667712540696) (lf 85772108734596) (lf 85772108734596)) (node (lf 11806492703664705568800) (lf 884831) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13282196226605860044900) (lf 127558113624156) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3457327)) (node (node (lf 14698373275) (lf 426024) (lf 14698373275) (lf 14698373275)) (node (lf 59929625468941) (lf 8560117987306438590472) (lf 59929625468941) (lf 59929625468941)) (node (lf 2007157) (lf 9002983996548232970314) (lf 2007157) (lf 2007157)) (lf 3178845)) (node (node (lf 127005875298439) (lf 119852807913524) (lf 127005875298439) (lf 127005875298439)) (node (lf 103367511432038939215052822) (lf 990907372917112844) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 136904835801273) (lf 963859940656201752))))))
set_option maxRecDepth 524288 in
private def p25061 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd16189834485030bd4140428585ea0a1212bc1f104ad09460f8825084ab07c412a434786260d1a1a1c31306850cfe189833e86830c4c1a04365862a0d921b3c31506cd0f3618b83cc9b6f0c546db4d1585723452703c1f11c0d37b617a8dec9bbf07bc6ef4e8d89a2166a68ec19f00ed1b463e186d08dcb1b940db4d179a3a0fb468b4e8b8326072a744c033064130de258859a8de71f0c379476f8f0a1dba389c7c30e2530ce6198c369d0f1b243dc4e8589e213a4301422b8ce608ac0e54e83815a02a4012432186120c826ecc4b30036081268ac2f50b72044c1424d139a260f541f783eb188d344e68983e307be3122689cc5f07ee355a61acc351a2623e414b89889a270ab46ec4c359232282414d899487970c5c1e54c31986234541fb8c3498630fbc1f58c3098673a0c61983f71a253a0e1f183df18613a060b4818a9cff0f8c6ac4e7d87ee0f8c6ad46e18e661b8273dc16d0c2e0ed421c4e7983be056a72ece5d1992307c1ee8ccc865b00dc196498789d2143a487c53d0a76130247bc2f502260a023e0c7c30f8123d6487898711ee0a6447a498785620a7c4c3490f85660a74157890e97f70dbc1be8bfa9cef31446b283d71abd39d663a8d6b07c23652739c6610cce19221e5c57d0795346e2df8418986f30dc68d83e11a2d0f2e06f83ca9ce324b403188e09cdf06e40e0815a8df71c9437d4e6d81aa0f32735c013003601b2734ce631cc9399e00b806c9ccb012c1034e6389e213b4339424983da0922730c3d707c22e1272fc31701aa0f2a72ece5d184a0f646144e5d87e60f846774e0b8d0a382a72dc31707953766488829512311e5e26e80410a0601a4356c7970f061ab26ddc1df02c501ce01a814f00e5303e1438113023601ca5fcc1ef09d2080a37ecdd90df92fd604e82228d53128c0fc86a90f212fbe33b85870c692fae4eb821c97cb132428145498a921514260431d86120c7210ec1eb00f208724efc9df17ca2fac1b78c0e97cb277c5f2836d17dd2f961b989de93cf0e5c1b449df97f22fd41bc8be493af3754358490d9b7624344f389d70562277a4f3c297053e279a486cdbb121a240414c89029cb3199c32f86089caf19e431a4e55822a105a6b4c37506e235a2729c031064539460dc81c102b9393e0f5807f04390c8e26683229c9b0df42668517061207ac03c8031043a1bdc191473d8f061cf2725c1b90382058a364c7830d91392615985909c8f191c2ce46cb8e4a1b2a722cb9317460f7c5c34b4b86f20dec5a54e439c860fd41ee8b969c872e4c1f18ba29c8312bc2588628933b13cc4ce4e3f81d2062a335c66b0cd2199c0fe8289038e08b23d4c7cf0fa21ea271ec67b05fd38ee38186c49c73387434186729c6f17a42fd86729c6b04a41f780ec9c6708b404080b106c938c603f821a8e071f243814e2f996a082c63f416599a2132c669416182c206ec0b2426f85da09ba716c6ab0e6d38ae016831e9c5305d40b883629c4f1c9c712c7db0df91b6e3e886da9c470784710c11502c5387e6ec87569c3b186c30c84c09c37146c2a6420583de08124cec1ef1339386628e836506c2007c31084c09c2f13442fa850a9c2b06b405e4e138a6a1562708c53503ea088a707c11303c20ad40b14e0d8c2e05b41654e0b8a7619ca704c2f30c4e19ca195c0390655381e2be80df04a538162b684c10b6a167a6fdc4a31bf614aa3b4c4e1008a0cea355c7cb0d55182e30f86728c0f182c33086068d9b1da43ed86cc9c0718bc1bf852a9c031a5c39a4dff895612941a14dfd894637ee3cc87c90f0d37e631783f50b2537de28a85289beb145c2944df383b2057a6f8c31f0a5637a639c879d8f7a1e7237bcde90ded37be1be8bda9bdb170c08f82849bd70314038474b8e9637a63e487349bcf00540068070828f051c09d81ca9bcb15ec313825481df0f8c06580ee9bc7170c08f84169bc317842f6867281ff1b543c287c481f3187422a407781fe003c07c407580ee002c03a45f98a12179e2f385f90ce5377e274827900a6081a6ebc0d1019e072a375c5031bae1baa696c54b07451bc60f88d2c8d531aa43784ddd8dde1d1e3c187469b9b373437b4ddb8cba15643ec8dd98fb61e9a3a0c7c90e950cbe188832e8d2f1a5c3a04dd78f921e4a6eac7c90ded0ca618883289ba70c0c1634763822a072a350c6a10ec51e5626e83388d371a6c3ca47058d421c123a1c69b0e851a9635286f89ba314ac6e7c74b1b9b1f243cc4dcb8cf21562376c7cb0dd937262b1850c8ea7034c07e46a58d4a1d4a6e3c311065937165dd84d31789370e3e486ea9b83035407e46bf8f5e1afa6dfc11b022e00926dec111021e0092507c09d017d267602b8206836b06d40d68615059a18dc38d87db0f990c0617483008b47034c129459d8b4612a42ce498f933a0a9414682a1131d26766de8a0f051e26726dec2930552261a6ddcdbb1b7a0aac149890e9b7b36ec5078291123d36ee152828d05462452698cd3107a20f946914d319a4a0f646984d2d81a615cc1294d219a42349c1b88d2c9a430dd41bd8d209b73076408981629b6f05c40ba83669b6b36d4697837d1a4136d61bb83711a5136ce1f883d91a6d36c60698025097a09526d7c04f00a6072a6d6c3d307ca31826d5c30907da0c726d4cda71b5200a45d34da9969a369e015802f167d) (q (ReplayFast.packedGroup 6 0x1c9a769c1d71da53bd62bd8ef4831b02340e7818c9eeb078c08a849b0cc2106277bc0a31ded3dce1be8c489ee304540ae4f6f82fe189c22a4f6d8d1618127b5c68b1ec13da675682fe9ecf05a47b2c61505953d8e2e082889ec3077424d4f5f8b6204341384f5d820e16ac1fe4f5b8e261c7a767c46f1d9d3d6638e87909eaf14cc2ab4e9789fa3a5a7aac11f0835360e2d585d89a9f277c3e78d4f06fa360a7a9c0dd01b2072a6becd7d18120dc46b14f518c26117c72b4f4f83aa19ec15182fe9e9b19ec30984631dd13d2e179817303953cae0868f2a9e9300e407d4f47859a3c1638e87289ddf05ac2308e3e8a27073c33c808d1e09144628884a50a251b7629a809d0db21b7471286bf0f5a3bba70ac1cf0d821b7c70a4717821a16c40db871704dd3bfe77f80bc9e7f3cfc0bc824e9e8b00fc0fc4f3f9c0e3cfc1284f4381620ec27a0c0e3039a062a793cf270315379612a8de50afa115279fc57b08a93cf63338de505093cee08b82809e730a042de82549e6f09047064f3584820b2a799c0d3049d3cc608f84189e5f045420c47198e321972796c317062a114a795c5b104dd3ca674a80be9e4f1b7c3904ecf82d21854767818c9e4b054403b4f23807e137c70c4f219d9a18d278fc7250e413c760b584389e371a6c3c44f198d361cda78bc0350092009278ac03706513c4e368872b05fd3c4627783449e1f129c25b859e9e1b13442cf4f0b86020634784c6df0e5d3c1e04f80bc9e0b149c7014f0382de05c40124f018ae2397a77fc6bf0dc51d663bb87589dfb14ac3d1c6b70f453bee3ab83909df316ec339434b86963bde29c83909deb15dc33942218a720882701c09d0a6a380a779c09d01793bc6336822c9ddf384c3e1820f017d3bb626a8dc69dd719ec774c3010c6e3b9e3db87289dcb03cc07880249dc710ac7104ee1835a3b4a76fce250d713b760e3815a8877185c1a5843a9db7078c24d4ed981460e4a76bc62708b13b5608982849d5314cc7544ed386023ab405e4ed18f66155a3bac7750db13b3e31b8ecd8dc21f5a71ec18d1c7a02f2765c1bd038e0572764c113050d3b1e02582049d8b13a41024ec39d5a0c02760c107026d3afe33d83009d7b05d422b4ebb8a660e4275cc4f306893ade0b584670daf184c21d455b81ca062a098c1310dae1df22aac55b0c9a155275ac1d11d671a041804eb18c6e194c2ab4eaf8ada167a756c6c10e5d3aae08982be9d53027c1c84ea78d7e02fa752c4d10a1d3a8e3d685589d4305a40c647b38e621eca74fc6d50e5d3a7602480709d3705ac3098e99876a10e274bc5330ab13a563ab86b89cf7031403a4e778a72088a734c4e91cc9394e05f86c30ab138f635f86dc9c6b1a8439d4e33838e058a373c73d0dcd38c637d86e89c57041c0994049808e01240e54e198d461b9a70ace150319382e0db878e9c0702f42ab86c38d861eca6fcc01500d937c604f80be9b63037c2be82549b57002c00b80fc84570bdc11549e7862a279a6b4c3091be1303e17a8c0e97eb07bc7344a0f862a38ca3f0cd131ced1f7e0158e348fbb132c6fc47db8996380a3ecc1f11b611f462458e7a8f9f0ddc6b447cb86fa394a3e4c61b1c151f0e1778bf48f7b0ba471e432386120c8a3d7c3091c551e5628c8e308f0b0c2c3ca4783862a3862110c2ef044108660f58218843707ac10d477b83ae283a19ac30b06690cee185833a84e30bb413841f983d207e20fbc1e903ed088e177822286ab0c341aa426d85da09b2125c1ed04950bfe17482fe85fb0ba417e42fb85d20bea18fc309063d1cce0198daa877f0c3c1df433786160cda19cc30b06710cf6185833c87770c3c1dd43c3861e0f0a1dec30f077910ee245843a8723123c1c847318e661cc2391c7330e451c6639987188daf1ccc36b46c38e661b0a0dbc785036d1b7e3c286de8eb71e143ad47258f0a1dea360c7850d811b563c286d480131c9400446b78e4a1ada357c7250d5d1c2639287088d471e0c35146b58f061ad23b2c7830ec91eb63d787ac8dff1ebc37f46f58f5e1bd2386c7c30e191db63e1876c8f6f1f443e747778fa21dda3aac7d10ea91c763e8871c8f1b1f6c3c646a78fb61a9a3bac7db0ee91d5e3ed87568e371f6c38d470f8fb61c3a3d2c7a50f6d1e063d287808e9f1ef43a747718f961dc23c3c7c90f0d1a563e486948ebf1f243af465d8fc219723c8c7dd0cb91e3e3ef865c8f1b1f6432e44a38f1a128a3c5c78b09451e263c484a28f0f1e1c25146e98f22128a373c78f094506de37481b68dc71b9c0db46a78dc606da004c6a700111a8e35180088d3f1a7c004469d8d3a002234cc69900111a5634a800885970bac16542cd85d60b3221cc48b08710ff624683fc8803123420043ff891a0ffa1c9c48f07250d4e186835286af0c341ab4351861a0d421e0c30f078136b61f68dac865b0c441964e6583de3992736c3171cd9393e28c8e4e9c530c547144e93809a37fa6f2c1f11bc938361758e0c8ed30c2c3b4432b86220caa748c4d31b8d3a3e01c8328845b0bdc116432786220c9a1b4c31506d10d8e18a836286c30c541b045a383e2168a141c2f505050a1e17a828685130bd414443c7862e0f1a16bc2f305ad081e0f78206840707bc101420983de0822127c1f1049d094e0f88252879f0c5c1e743c9862e0f22100c1ef0401) (ReplayFast.packedGroup 6 0xe3407687430f12148c23c8a7480bf01ec28a8354801312a425384c3004e003c006800b01962e342b3800916e62cfc02f87670ebe1bec3da808904ba2d8c12a82c919b22d82044cb730ace3ebc3ee8b6d09222dba02fc3c108660d9c8008b68801312a426184a50d5214642b380cb094e130c252830f001202840f6825d00be1b243b287df01de062466b804114aa022435140a1894e02843b0874314aa0ddc6538365072a0e3465280ed89ba010419c40a1878210cc1b39001194d017e3dc80090ace0c3c2c98faf0b22171c02f86c50ebe1b1c27c887304ae295202fc7b90ace16442e485cf0b8e00242c9862d0fba3ebc065830f01de03b40c28123024a0284350805f195a1244655405f8e0e07b4124805f049502861df83c107f210cc2188367171d017e02f84df0946145c64c8491192d017e37c82710e221c5438e86ff059a145c03c84a304361a7c26d80a1044500262b380cb061e2bfc57d8cb104ba017c381824904961c143dc85931f5e164433b86150b8e172436387670d9603bc0768187030a062409286370fa61f5438981b7036a00242e782708e0b032c36487df01de33ec0c484911a011c0e2b380cb0e0e1c0c36487650f6a1f7c2c885c70d8d017e0f6820f191a081c1348249193a1c1c38280790d921a7c02f80ec8a3312944d18211041e14646618ceb191914662b380cb0952129c26184a51122146412a48918952094a28cc20f042222441878c950df21d941df83c107f210cc1a283670a3132561648cd91e8a09cc6494891808229541bb889106ce0d94219838d07823f343c24891997209cc6414519859232dc66e8cd504e60ddc6408c951122137c28c4f458592323463c8cd98a2e087266bc3bf07f20d1466b849119b11b1e2b380cb077e0f041fc8433068a0d9c5c78431024603b436386ab1e8a3f6466e4f4594aa3f641bb8cd4971f33ec8008ce28d532e3c18785670d5227b2675c273040d2ed626f8f448d53097c1298bc7177209a41398bb3176a07a426f820f007e145c3544b8f971e2e8e12e8bb6971f159c065830f1346083c5d98bb7178e081c0f6826904922ed438187090a2e1ed437484f90b212e365e48b8d1a111bb63768698971b003467580cb094e29541bb837f171e2e8c1b383651ff610cc1c68b8d09ba3ff41fd849117393ff67ff833499d700347fe8ceaa0030ddc52a4ceb8196129c67e8a5506ee33ac1b383651ff610cc1c68cdf07f601043c28fff9f9a0ef27feca5506fe1244681435586ee0d526e2c52714e1336e25484a5004e003c0058c2b19b633e46828dc514aa0dfc2488cfe99b710741d98cdb068a0fe46f18ffd1a0e032c2b383bf0ece1b2c076825d04a632ba66dccdb07f610741d98a6d082a04544928ffd82522dc27aac5c31ea93fee25384a5072a0d0c7fcc01506c9374603d851506ee37441aa4fef85e60bc40cf8fee9fef15c421e8e6c9feb38ec2ec46a79d7e1a9c3934ff389a215c42f9859e9fe307447854fef8c8e0b9a71dc7310f8d01f633f85d90f8e1cc417f40438cfe0bfa004c1e900fa010c004459b894e166a064c0c9006603b471d82488a1f12c4254850e9fdb0bcc17a8f9e9fd70bcc17a8f329fd308ec2864fe787be16427f2c2f705e208f23edc5170fb53f8e21a83569577002c557c4a51b8d2aa6554802d00522aea554caaf00622aa27f0c4dd0a013f7e3d086b5048d00f601e8fc387560bdc17883ad04793efe37c86b51f392b662b88e5a807b2b647df803c9c9f03240658adf1f4a2bb2718ce2d0641146628c8e311c9d00f67e1803d1fbb2be42648ae2807b3f0c01e8ad88d2b033434a40ff81fe04ca510c29514413f6e21e83c69fb30104034459b896e166a7ccc1231f313f06005801701f53e3617a82f11f19095e2918786807b0bcc17a82f7007a2b7c7e0801704ae12c41014fc185ea0bdc100403d807a2be2503c0fd05ca1682123c079011d091639e831e807b00f47bf8aac807b3f0417a82f70402080c5718ae715fa00f400a84af09b200b456d824515d20d941c687850d2e1cd47ec87ae848b145c18481ed05e60bd41b7807f063e1cd43c38695048e09145034fd986fa2ada7e1cad905ea0bdc7e184a504053c6e78d85029faf002c1974fd585ea0bc44864fd380562b027e8c00f065d3f3e25783649f873f0c56c4fcd8d421d127e5c4c70b9a1e5a7e4c48f014606da7e3c7430d313f161c680b50a9e0ec27e1c2f505ee0cbc00582009f830bd417b84f300ae08227dfc2f505ee2fe27decf0903153eee09680689f73137419a4fb7809a0d127dac07f0a320d5a7d9c4d51f553ec603d80929f5f17341f785909f5b0df418f4fab87120c9a7d4c4d10be61664258850e9f4f134c1934fa585e60bd406f857d04ad3e8e01b832e9d2300e47484fa185ee0bc47c24e498ad203247d082490e0e1c0c36487b51c9203b27d0c29b053a3a1e0768e870b213e7e2b982509f3b01e40494f9b85ea0bc40a885f705813e662e382c09f2f1374020833a9f2b100c72f4f9389ce0d127c8c56b019a0efa7c7c0d501f53e367c082be9f1713541964f8989a60cb27c3c2f705e203147c2c56304793e0e2b88e6c9f03199417a866f05e2180c300815105793dfe17a82f71efb012c1004f7b8a6a155a7aec4231eb93de617586150f193dde08685b104820a3413787bd0e1e))) (q (q (ReplayFast.packedGroup 6 0x1094082506b82d606da3b7c76f0e5d213e21282ab20d51fe63fc829f109d420e1a5875b0e5d4206271850ca08f00641a14fd1a08e3f4283fc1d105fd41f60e887bd1c7641c2819c4b1096e15325f7c1d50cfe10943de84691fea1ca432887b717dd041607281d508da1ef4395872f0da21b7c81940ff820a16b407f507b850a0a0c08d82049c3301041998e189feb0ac47a785871fe93b362368ecca0f310a4798507783de07c41415033a06604ca83acf790c2a1f3431a5073891a3a6c30987918eee1e42793c46d1ece05a479345479a7e12446a145438a8e150a838c6770b0a1762837cc6507a6313a836c6810546336a6f7c7bf20223b8a69ecd3d1bde349266dc1d519b541ae073858901fd336e0718cdaa0d3105c209811d0685419e18b83130825024614c8090a0cb044c15c8dbaa0c709746554f738c2e05b421c464b8ae2167a2efcc6d1ee62eba2edc5df0c96176a7e8d011067e0d0c7b880171fa241860ca80fca0bf05d40d0505d8c2a416e2c2863488fb11f422b50598b12161c4dd50578ca22fba08cc4190232104a54eca8914ea16244fb4759953a16244fd443b88761d641a54ecd8c6a3b340c550558b1a27d2319c7c10f6e161c31947198c2a1c62829c4910c014146072818e88ff11fc75e40ff81fe1762351c48b0d45413e00e80170165413608f828892e704341fe494fa09a25cc4a7504d81c60394500497381ce25ca351c2ed0d45412e15b8602995f30ac6578d068e9301047cb874900cd18ce31986510bb132be12e8cae8e330bb42d887191ebd4126542842514e1046608c83cca08f002c1a1504588ae11440bc8e5aa0873a7c40043ff8b560ffa820c47908ad40fe06d81caa07b36d45f08bd306de2f5a19ec4e106790c8e1b7832282ef05fc0bb83cca077047c14350398852182281bcdd5201540d66c38c1106e235b2813c0db204d407e3bb87288dab3d4c1e641a58bfe407a0d1c5ff0a210646074818f831e068c0c841398bbe1f1436a81358272069409a50338356062a029c053040d337e15d8074994b097460c4c2199be308412e8ca499d333445e3837119d140c623e8648a05f05fc16b502d80ae0812815c5f7058d406e029901a86730ce45ba502985fe38ec2ee5027859e0952812c58d1ce9408e6268faf18ed408633b85870bb1382e2d681051c15407e2fb84d6a03b305c3a3c25d18f51bbe37787470ed1406e13c8206a0330ddc1c8501788463b0280ac15902821062809c19f1ec137e60068df88f7f10ac79746ad80562d9a138c7bf0f8e1c3c3988271034a0bfa07acdd701e902563568066812316b42ee4001812a00040484e2d805a019c663ce2d0f5d2ef65de8cc706ee2eea5dec37d06de2ef26c4cd711b120dc460a5011809a0d0a26dc4db063d024e00280929c93097c7244717891a1c5a4f3c51b13cd35a62668d689c4f075c7134b8d80622e327bfc0311f592fd67bf8bf4941f0bdc507495981b62562807c4c91d1113e617984f89f930bbc7e4434b81460d2a21dc16d08753bce0eb8ef29d37118474d4e1185de38425dac20f17693dd62158f749d7f074475f4ee383c63b8a3e5c3090f951e560f58794a01b13243d7500b80f2145c10d50099bae03f2803c035029e03ea039c04d00e53cc62e18f30930f13442f98986a00b138c272867284df16b4137500382ea1152800c25f16e93ffe02a83409ffb07040dd81a09fc7146c1b44fd989d60d0a7e8c6710cda047420c8fc580a2072a713c2fb1c4e1f0a7d7c3f107ee31c24acc1c512933bd412a480183aa04ca3ffc7ff10021302452c1d103ae0754452491d929225644f280e31239256607480e512052526475894901ce25627acc3b508c231827a2c24104c9150e2a184c09e33027c29983929e17079c349849a9dd3020c22283669dc3198c33486489d731a0c3004355879212a47e8424b886a092c1aa4ea386060afa6c2c389065135de13982be99d709cc129801719d51d26357874899bb094c16b4cdb9e2604ca66bc52109fd2f9678c8be499ab3c6418f4cb7803a03d2653c3030479325e0a68076992b137c01f820f03ed308e1c48f14971f067c07e4b8d86e20c7a57dc00f1b8d22460a78e7a8fbf1d0439a831e8fbb00c404986b78d6e1cfc18f47b981a6095214bc99b052e26323b8c4d50ecf00e46e34765896e0f3a38ac2c905cd1c4606987078ae60952382c2e500ed1c0e06980fa8443028c11046c7850e0942122c2450f411b163b887368d531a0429981d70d0b1a1417f46a38c2e3d6479b469f8d020bf2342cea30e5918de77386348c5b03541e4460b86060b022e4c04d0681121634384851ec1164e237808d039e19e47708f0a893b127419045918cf6184c774452380ae3ae228cc6890c1113e6342860a89b73c6428044a19ea6396a1aac07b06ea3f8a19ccb6304ba2d3212bc2c919b1092e25083c08013002419341878c3a1142050c58f0a4e13fa004c03700720c6426a832509a6002405083dd07ae0f8c681849119f903be0cb80ee811314541bb805f0112061a0dacd7f092236120cec4911aed061e03d8377011d055e0ab8145039503be0ce81ca814330bc1ea83db184e124461440899f8a14a2004c00d19b600245a68ba7185a129c2618c2f011230847fd9001184502262b3830f09ba21cc52a837706fe308c614836706ca) (ReplayFast.packedGroup 6 0x1fa625384b70fd1208e72881a090271a2c217849a8fd3186c84f40a9875a02a23ecc1ef045902a6885822f01511efe008801900e102a63df8497074a442c24183ab05ba02a4172842f0a2210ac0ee859d102606847fe817502de1f644fa89f712fe1fa4683858513d91f6621583c9085e10743ec824f12b2409c336822709523b24196828b1032144486a8ec321f640a433e86810cf229423ecc59d0a22107465788270516206487d87d90fd2208c614482b9de20a22413c5110b3a32bc0ad803700e2012c140898f104e26ac82c8cc4904f32fc3ec87e910473b0c53986792051204e18882f701e204fc0798dc7095a3a0c74540a98f7e125c215842f2216120c1d581dd05ca204c0d0813f0151204e2ce82dd083a07040ba817102de0f24054838b13ce256440989f513ee27b487a89f0902716742888caf1026206687b89ac90271f643f4859d1d8629cc33c902920491fa627e8ec28fb32a2427e8a86815310740a8814f05ee02a41148e8a8153144417b80a9044a3a2a054c2f70fb2072c05480ad07162d7c18a8ee51056204c3f48827103242bc41147d9838608b23dfd10b05ee120c1d581dd0936121433086630d160e9480880f101e61f6483387bf208e3a0c3b181711dca015c11647d983ba0eac241910b090a126c33086630d160e9480880f32222064c16e87d902c636e40e3822d00a612c472f8aaf1b72167450c90fb1a6234e46a183d51a651f6617b813d057e072c0548225015a1f641444ec3950a29c453c841f1d8544460ee83ab0906442c242849b0cc2198c34583a5202203cc17b81931d3940460d08ffd038605d40b78e5102be0a2c15f859d045a012c0fe8071202200dc1e490fb0fc2344c73a90eb07e631ba887c0510681442e1d6910aa21b075c180510b87564426170823c8e0314e477b87010445441e22f83b51b2944167b480bca207044c0ad51018a4608b2761ca4314f2237c4f990af150d356e6b383dd1ab502e60eb8ec3017143fe2b883c6a08f12d482350fd8a66437a768c5331da143ee5308a7311b229c451e89a321f313f435450f792fe26944d588b9215e265287ac45f0b0a39d2860c04d00e140a6814845f11ba2a044d38a4114fe075c2c282af218140a65238a8711c626b45448a7d03ae0abc27e85ab20513d3e33d86371e9d439628e83608a0b141c2828e1ca083044c16347018eb61c02768c6811da20bf281dca0113ca231c35489fca05b139c2864b8d89922e327bfc4cd1efd22b60e988ac9fb318748204ed98a723b6223fc61d08fd287e2e1903a941713cc816498b9316287c5058a4a943f0a541578a1e94170a745054a19a1ca286414e82af1411286650c829514890e6e1cd8fd8a19f433c87b90f5149543de15782b3123543d61568934a1e7138c269850ca1e31bcc39550ef8a360d82876c4e30a9943ae3f08d1307da0f4c6334e9f9d3e0bea874c04b2191431687490c5185d43a61ef83f71849439e14c898ca1ab43545b744ed89da080a872c99513560a644c44b49932a26ac15888f896832d241068b40931726cc4cb82991315438e6618b7304163232866d0cd16e5437e86f8eb2a1c30bec86fc7b3216943761eb83e91b29436e1f883d9172d43661058c8ea1af2f141078bb2a1ab33fc1078c88985333bc61483e31a05434e1e98cf4a1a3133c68350cf91f626cc15889969907339c1078c82a19b32341078d04990300fc0208c8096e330e462183df18792d7e6458b7116be08345b24c8ba19a08441058c8aa19b31f41078cc0a19713342648d04a19313b410250c7a18e0fdc1f08d36a18f34ac1f18d2296bb431c5a88b5307be2d72863d0c707ee0f845cb50c797160f8c5c150c587c233d273ecc33041e341c73e8c2aa187332460f83e319a5430627e90b09dfb28e415689209c37326c1078c78824f309c0938cbc87430e8470d4d9b87a60fac5cb4d719b36358c6b883d51ab9366e77e83d307d6366a77ecda107be363268cc041007e346206fc57d01bd023e28b80791dfa023a85fc4cd02c942f652a8921084a2972499c0e5126542ee0b58169145903fe14f80fea173075415890a2a16319fc85882fe8ce319c484bcf530791425684a909714e6108453d50b78cda13ac8349092a14f31841ef8c4a8ff3429c15887f8a16b1a042ab50b38c2605ac2338438a15319b48544f458e1a3d126bfc0170301354e0e081c7010a36f26a7c51b072e0d82137c26f03560b2a4efcc0b06ee35fa3e7c9df1a9e1f3c1bf837b1aa542c671d85da83f336c47aa4045808a07e22adc46d0ab5336e2118cda9d7b11ec75e50af8b0e19dc0eb82a50f7a42b671d8d82a0af10ac0af5021a0ae4082456c1d5039a22b206fc0df079942ae23c8648a02b405420d433d808a0cf2793c1cf04823c9a854c39b0f7d35a628b8d68a14f1fe414c87f697ef0db41bd8bf6a14b035c81f50a38d020bfa850c4b50976153284fc59f0c91313e1b88c4e8e33123438c509d985a0974658509b8ae6094a84cc0a700b1425e212842314d942564928927083e24b2849c4eb067d42460f2849a8237029c08d8058a11712948454cdb820e336a847c67f0d022a12846ca3f148a107c51e508b894e1532844c51b06c9421e005800d0165421606d82cf049d40560288342a023404480a4fd18cc619b421587bf093613ac7e841058562)) (q (ReplayFast.packedGroup 6 0xebc8cb82a11041465e4338e0f0ffa0a9c41043af862e33b41d783df10f10ebe65e831719da20ec1818867232e099c410870d23321cac3f8869f075e22128ccc313062e3d5443d80630ffa0ae48568888a32f0f8443c51958d163b6a8c9c6470b41464670083209bd313342948de90f5d331e6638068a31f199c32f860489c3075415690a2808b1384022518b86220c5c6898d6518df31bc1f08d8ea1d710748754849822a462a421c1cd1092226c7908842a30f11e48c34e538cfa027c29984fd1ca5463613d8206a3170c4c18b842b08293b5e18a831710be3b5c43e4e0b83a6382a8c4c22f10cd32b66818cad04b632fa8c3c315062e061a8c2c11508293a860468ea0a0cf16dc833518381d216347664f2d88f63cb28c0c1e3102545fe2db842920cd45f600d801300e145ee6c883e118e145e66c58d6107be367a796c1751e5934b60588d2c9c1b3c1470651778e0e36c406d80f8a2eb16e41418e8520f515e62bc83c69e9707647a54ce9977a33a282fc1d920bd45ce007800d032e06028b8c67308921ed2687c1f51a1d45be4c8826f135945b627785b71f6d0efe1c183bea22b4454669490b8ae21682478c94f11e203a4485516b8d0618228b4cccb19da0f8461351678ae20f328b2c66d0cc61822865d0cb19a2131466751638b2a165c26042c38b6e170c16151619a460f54695515f98a20f9c6254bfd8d6e2ff41ef8c0aa2bb16e4144515b8b6e105a826c033063d409601884db8992137c26d400980120ca23d4c1150b6e10b420b45538c621ea42a94fcf8b8641325f2cbe520193efe7df8cd89f7707848814f5b84823cdc7ad8f2a9bbb00fc6ee4f53888a06026eec20b1f7532567a9902481db03b46ee8c9499af0e5402b47b5a2260f323d2c08107320d8a284c4b1095214222c7c44321c902862b18510800f0fec26e830b0b9a0f542b380a1000e000c19d87450d2e1d0c3d287930f12335c2c743bf9ff60e54197800b001a3f3c1a140a18ace137426583fb0b9a0efc3b0875f0d361ed4050506b86d63c52812c571087a0f321c8c09f03a20ba424790a30d521cbc83583909b9f16e481245dd883e17721c8c72d0f5a1cbc3ad86c10d02075c7ab8533013e13141c880bd0a2a021c2958dcf06ad3ab675680ba9c07073c0468e028c73161c31c41f983f237b28acc4a7096e16828abc3891d1d455631582e6a2a712dc1e64e878ace032c743511f844a08120d3cdd701f603f409f8e8a818300d488f40bb8176069c0604ff1837e07240ae4f478cf605ac2338ff09e53027c7948f189d6b3ad40b48f46a2a3129425885a0a29f387c1a5514d81621b5688986d4a18f16e43044b71a18e2dc254aca9513ea0acc4c04a95854e0aac4d94759952a41543ac514b826a3c4e0ea8f12a1a30c443764249819a09226a4c66d21d20a1a601c4c921a11ade1e983eb1805000635b80008e171c2c6a4506f896a12b4285503f895e129c2844f459e62282c50f4d8d85ee1a3c2a086729aeb0a942c382649ae70bd408b903f0b720a12376c4910f9d07de37681f68a03137c2804d638be63a926aecdd7006a402407d8195028d1ef63de8c6d1ac60f846c647bda0de0fb41eb8d5c8e1f145c29546338cf60a943de872b0c661ca2385cd7507be35ca1e0c567078109be14982410c2a161c137870b04c509be387871b04dd1c7e1208f6701d23d1438f514988be1f4278ec4611e391dd62308eef0eea1f428a3c5b708251dae3bb876aa28b158c304514388f203e2899c17d226545060408364a27f045489ec1d902b944ee31a8ee7008541f614c907c92d712341d2896a8faf1f5c3988300956301d455851399c76175a790c46d1e42156a89bc4d5064d371653a8dc514a944d615d823ca26705e40124ed782fe3b5a310c6210c461302898c48f09162a8265bc00d196d1f7e01887df06a544be344912d8b6e18021a9c48f09160d4a238c48b08e144ae71a8320a253122c2468567077511c6317847086a3123c245851506a13ee6247848d1f710d4e03d8352a24f062423951258916123406583bca2470d4c890c7410efd447e06a8024849315ac1244dbb88820f341e485bb1e5d01ae0358dba86af14541ab40678052019a88ec42d1de11c060518700a23716542cb854289e70bd42dc867280af015c27951199b5e082288bc90500c6230a279c4f30685445660f825d19452a7677a825091472a7482a89ed0b0e29ca44ec93b00c623b244dc89b113a228c2c488489137415444d8587108541562c29054a22715e42ba8672952b2a5c4fc8587152944462748206915707340e788aaa217248446a8063133d15b62b7856d0ce543de2698faaa1eb1a4c0f38431093542b60eb867f215a0bfa84fc2ad1cef1a047b446cd814639da1fec0e5084204cc36683fca0d31b6c39482faa0b316d42d984c09c27075c70950478226078c2dc8d150572057c3888f6ca05316ac21185dca04b0ae47644f6983ae018c709cf69017d0ffe083842307fd0d761ae83a29c231a0c32446fd89fa19f404e8e130dfa3842652c5b703ce0aec08a8f2f1dc6057c01a90c0886f14e4177848b0e561cbc393876d1f921e3421b83fc97472e8c5d34c91994a3242808c5951d713bc62db84189d871294254906902320f3400b8342955f16242c289f694a30cfc849898f89de19ca413d0050a11) (ReplayFast.packedGroup 6 0x1f44409880b10de1fbc44088650ff6207461a87fc901710740f881ef0b720a24080880b110221943fd906d107120460f881ef037606f4415480f855e13f407b47f5905e08cc3fa47ffa1ae2cfa3fec09f1ced1fe60e3822c8fef075c87e47f584621f441d847f3855a3da23e8c0b10a961f623b5c76b0fa11f4e2d887d28fcf12fc25688130b3d1f960e98063025d142e2b1850a8fc712b425f85a08a8b151411647e18cfe384a367c033099e39222f7c20f190d178e2f185ef0ce51a161f983e11a6518de33686630c0112ce2da84f487a329bc5148a6d1eb6284a1dccd130fc243ac63743b7837a0d3e0e181a0869b278451f8a0914823d6c511431b806e01c218bc67b0c6e0bf218ac1c7073a4472189cd9317fe0ddc6bc4311841e3212183c3eb07aa35620dac3e707ca0f446af416d914a0bea07bc6810d09004e009883a804710bc259401b885e1212009c0f719ee004c00d842f1a99004e07b8cf7003610bc248917f02da3cb4009802301f606d400d8311062e21ec3fe887910fa039c1da8c3d188e31842fb83f118cd05b62488307003610bc4078013004603ec8bf81b501ee0c5c43d87fd10f2041c3f380e31eb204cc43e8ed70d9e461c0b686db0ab6223a183c0130036008c21780fb092245fc183831106260c5c1d483ad10f61f8c3fe8879101e21c443680e708d60c545ab8c4b18c2314c1a7834d005a0c6c1dc83b71c310c560da801b06220c5418b8c55188a30ec1ef85f718b91e260628b5e8ef737c4385c6bf0e5a0bea25ec5b10ffd12ce2409194875f14d48a790b4836b06d400d87fd104212cc8c48dd91b9e0eba259c2a110750ebe429828f107506d60da828b097a008c12a870b075e006c2dc84b3231241ea385c70b102a0a4440b470b854e0a6c41946a78ac62d7a25cc77b1dbe1f0a0b6c16d02d221f4796880e89570ba40b586a6836b06d41d7c2ad054620521c7c5b9050d06d616c8866833b162415290ac80df00b4663401b803612e416f885e8037223c00d887908be1f9200dc01b0c261f9200dc70b01ee12f4255859910f222242c28789036a20a40ce838f0cee123c18983170c6a1f343c685ab0b5a006c7aa88528037209407b801b002610c444a83af075a01ba385c7e50c2603dc25e84ab0b3221e444485850f1206d4414819d071e19dc24786350f9a1c2c3c647899662124459c470b909221e425e84ab0b32209444480f700460c4400983170b56225405480fd0f12462a0cec0f706220c4c18b819d0e151e262488e748c2318443078788836b03dc18a81b48fe316b414c85d88fcb12e476b47bb9a422f7230bcd6717da0dd46a844b98c2e12f425585990972226c18883150f2336245fd8d5506ee2fc225cc8890fe212f425586170b3203dc189831709723cb43c88893112e16143dd8f55112a441c1da84911b1d1eee3f9879190f212e41d68313062e1e447aa80a91e5a22243f887bb05c2219a3ddc61505f21fe43dd81d703aa1f923ddc5850cee03dc17f913b0e56117c3e087bb20e112e625c880e8fe722243f8885504de20f23e9c7ff0ed645223c8c0a9075a1fda25cc617111e12e42368878897312e443c45db89220e2a25cc8890b0a185c2ed86770c2a18d43ea86df0fa61f040b480f70f223d043f984b90bb11e4642187f48bb712f425586170b32185444486770b0a18d43e6871b1ece1f4c3e08183059220b417382f92312176c188831716e208fc6ec88f718661e4413582a9102d176e17c918901ee462c1888317051605642ec85db1b062d746ec85ad09ee39f4408482d8306008c00980fc8fe3223c30bd1870c2d1e46416883303ea205230bc87910fa2094414888905d6185c4b988a110da0eac0b684610fe2185c24582eb110a21ec33e85330b561e443e84973875a21b2450c82510da22843fb80a9101d1fde07b801b002610c43fb48a185d621f430b8825105221b41d5816d0fe3122c4448313062e3d5442487fd110a1fc4429867d0a66027c705482990e220941d2886c9007075485147ff876a25ca3ddc313062e16ac2d687ba8fef01bc1d747e7839a074c3f347f3900620a415587f2897312f425584b909660c4c18b85ab0b5a1ffc7aa87f69007227c40182a90fe9227e15382b313e921663768bf2904b03dc18a90d119ed20461898317104a3d5440b47bb913e3d5442c40f797d210743dd80f7232a204244cc68b093520468b0887a81ef1eec20e84bd095612e425990670ffe03dc7b588a081ef419c40884b9096612ac25e87ff0f76008c1888013062e226407b80e51b5a312c1e88c46a2c3222420f88789143228421288989a6f45841f583d31a6d46660e0815e8d8b109c362831ca32719ec70950678ffa108443c4be990f210748339193083a2fa43fe51978a4e35c2753c09f1d4d3ef67de910ca3271094444517d83a205ac0c54fe783a20bea782c6130cf618d2735c5b91ed92fa6189831723092e3e7828f668f7721e4011831100260c5c3dd8b8f21d51eee25e84ab23251c265fe8be88493133c2b482490e121eec7f34d7d8b720a0a6a6c0c51cd50f0e246848b078533de1d780c522fa0eba5f9cd7d17e635341bb8be897e70dbc1be8bf2875f0c44665883b097a008c1888315062e338c67683af10a6094c65582411dae10d467b919722d221e28cbc02300262e3a1d7cb6d1076)))) (q (q (ReplayFast.packedGroup 6 0x3ea5fdc4191de23aba5f7c5b7085a18125f4cbe917de319c1f88c4697df0f641ed8c5097d3429c63a4bbd8b72412a095c36506c6147422a4127824e04ac096c12d02523072095cb6502562d32093c12716d92e8e33b905a96bb07448348842967307647fe815e96631efc3024a2190720d0a503c68b085244b24c7c1231cf51c060fa870092e712c4254850c921f12c42cf48a1806a03f2125c7410ebe092a3b4c3fb0ed23f347c8489b91360a9c1508918913723e415189948ecb1d941b4476987f61da2162c5ff02a20b121e0c357000a0f02443c5171bf521f61578a2090d7383417d486986520c9c0058dfe90c3120c7b5485d8a960bdc8a646358b1a11b431a485b94163cc242cd0410511215e30e903090a319e42938f7a908b16dc302481d8d362ed413488448033006440e484d86ce0e8a425c52721c1211e0e7846f1d4121162818f9900d12106036815c907f13442d0483980aa3f1241bc08d1c2920d605e864d1df61ae20edc1db034102be0578024826f06c409b48298c2a20a2418c1bd008e388214cc2d305cd09c633f8091053216b4138482f83f2015c50f48098cda198c301480781ce0a8c210810720860bea377c0391f1d01163778044900b13a4286476b89d6263a25ec76b0979004e00991628183004c0604621802618823f6c01322651fae0098f028a0b004c28247bf802641623a3c013223515260098d528a87004c2a1450b80263b92260c0130a9112fe0098f16895b004c4874315802638e2136c0131c09088e0098e1c83df004c6df406d802636f2012c0130049008600984c0803f2e8c5e4401980da0064181801f04d20c5415f8223097e008425681ef0022281c60b4223844609b43f182df106a03a4430426d8fc60b7c1728808844707bc2f885e5051607c411187e305ca20141208c7a84470b2401e818305ce18f4339852d044620dc074886884471f440e882fb0e561c9c3898e25044606c4136824110710c5600f826900320c0c15f801f04d20064181828b00da12b40f78011062a142c0708747112620dc420880503a20bec39587131ebe21142168dc71862345a285c31500da008400880fd0a150c5600f801900da0b9418a87470f7d0c56134889303b20c0c145803d0fa212fc0108837108e19ec17e872b0e4e1c4c7128f5f0d9a211441f87a9079a05d418a87628f7f006400f8269112601b42858789833e460200fc01f00321e2415c88508f13007c00c889310721e242f885f7097e12b42d0887d0376191c24d478980da0084008874701f6142a3a3c1ef191e07c40f787468a1707bc60b432f8042004407d401f80320c0c15f850b00320c0c3e8821f047a07bc0368bb3191a20b41d3806d095a007c25d81ef00220d94197886b06ee0df4688450b83de07c4036850b02260a2433080c503be030c44380210022201c848906102b9142e6e9801983de1e2428580188f1307c40f78d7d10a201b40f78c7d0f7e0a3c3f581ef105e1e223dfc0b500330064008807103de226c5af406d83de01b418187ed0fa2087c11e87bf095a007c25d80110756158c1d3832f06ca43345de886a8fdb1fb4403c4ad075200446e3801f09760eb424883650f9e21aa3f6c8070fda07bc0f88113051219840f282f50022126c06280c302ba067c8044807905e079411d87ed00da0c0c3e8821f097e12b416385b90d160ea485083ad09e6201c20e849b0c0218fc2d04807803e12ec1b28011095a0cbc42c886a8feb03e417347ed8fa207d4428406d8fa207d403688310fea1fb445082a1109a0b8411c82d905c6201c42d884b10ba073c33c81690c2a460c42b48a180da1f440fa87f503de226c64588a10fa207d440388310042004407e885701d23072450c7d10fda027417082e5109a464c42e489b8ac6225e25688968feb01b43e881f5046e213441882a103de1e2411b884d0476216c34082fd0e5a1eb43e885350fe901b60f881ef1afa01b4285c23b20de1e22036c1f103de23dc008801900da2d7c2568d7d0a15225e25a850c912b386c5b0489386060af2447c20d19352226018831c910f00f40e54885807a2be41068ae091030714339487d83e207bc8ae43e783ae0bfa183c3e7060d1f7e1b887de90db19fc436486783c6219a23ec61d08f921ee15a8fba80d704440354879885e411a438c5b3202121be009821f0fa23a0a436c2b119b5156e0e6855a90cf42a47e848658cf63fd242fc2ab17dd215633d905c90a715c4250471785da1c5a424c3ef21b9210e0e88eee812319fc048483d974204a4639483b897e008472d83b910e91a763ce869c90671cbc17d482f895a12d47f4482d875a0eac11e482982d2460a412c20b190d142e25a850a902713f42ac4811822a44723fecc2d04b232c23fac4f70ab11fbe33d910c8fb3027c70947d18fea0eb441787f507561f6411787d10fdd1fee0ea82ad01ed1f4605487d110de2204432881d0ff6027c84f47d9905e08bc3fa882f07561f44409868b105e1f443fa83ab0ffa204c25684b50a1a07c40f787d909022044333866d045a20860e182d785ae0b9a408c4bf095a168430047d9893646540de88110fb20af48b247fd8fa2124424c87fd1027207425684b50a1a004400c807103de2d7c1458812902f027c3f0481583ae428a409c86f0fde220443290f9110d202e7e784308ffb) (q (ReplayFast.packedGroup 6 0x3cea480c66d181523ce4fa890113ea25ec14f88f29ab3095481989489a2326248b789aa97d334445f483f51ab13ebe34586870b39348634590c699230b1c15e868b188b16e43004bd79cc63b1a47dca9511f52eae33786650c051eee6488c9e86db34843dd8faf06da2f5a480c2b312012ea64bf82ab11f112ce5d48bab06ee0df462241fd83fa12ca830cd1306c13b9631e85a0889b113436a40dba13615cc06bc0db01ae3b94128505d93ea25fc27e89f2a06340c42d0505b9a260d9a48ac28f1229408e6f886c31ead400e80182e68e8f1d1c31b4da58d06180a6b7d0231b4a35ba484c9e512120ab44c15059924a27b4071895ea0af1684829d0330ad9344e28d8d128f0742243c14fe38ace3f8c279504b8a3614742085047887a0f222bec57d11363f7c4f050439b120af2820c63d141940c631d8a0ca05f13cc6c147e58da21f92808c4f305793fd6153892492030a744804faf9a422f4a6d2d0231f5e0fcc6d24fe98ca63baa7e2c68b20a51e0e3c186729f7b396c1dc4fb58b823b1a790c4af094e143277ecefd133d247e018891e941b199c32f860092270f646c74297852e244c506829b12493a5e4cf8a5d09fa296a5a4c903169135be6b783f51acd399e7208e629b77003c7334bc18cf61f623cacc27005e2f02352c7950d4a3ed20cec41f03391f9e0f187e6895707442554d5186fa36ea38fc58d0e3d0ff60e683fc929f0fbc6a847f18392253a367c67f0fe115ee1fb86ce86b715ec7e2417d82fa0d6a1c3c43d070e129c1b3801d09520f32743c0190041398e0f98e629c93073c7de45538cf2154a0fbc1e903ed37a60e68f208957122c2554dbb8a2e37a26b0c3e31d0d329606285ee800f131c00343fd820e0ff263ac67d1d2d18e633b8638989303746dd482383b2208a216c42d194926be1f289ae87d331241f4915e989335846b283f51891293e00c8e4890fb21f4506829d149d26be1f58c74927b003c74e486d91f6265c4d989af127a21b44c04f4182d23d027efc2ad120915862ae856111013f5e142907703dd357e31382e69497357c52582a51ed226ca525c9970552292a6afc9811ed2278a6acc3dd1ab2357a6d0c36106c612bc66ec015040915f644d897e82ef15f40bb8db093bf277c6d04b358cee44ea55fc281050e07c468b49b99372439c4cd4297852e23f255ecabd06f20dec55f4abd966a0df455e4913855a0a54489417b803a05ec66e4fd194ba289452f826f14213c264a58e759cea259a0c7cf09031d338e5e0837719c539fe33b85870bad39262568e489ceb25544b4826f12a517762d585dc9a2339d46888e7f17d120ee252901a8fc71f8c41d4fcd87a227b22dfc5bf0ce518ce0ea86329f8b0b441284fbb81060d8a7c8cdaf04093e3e0618c4a9ef715b47864f6985420abc4fa45ef96da17bc67c4f599fbe37d2796c67f05f93c5e625902711ed3c4601e8ae104162ab2717ce2f16ed3c0e0f982031cc700f47314d939ffe364a714c613062d364e5058f63067d342e7148d9290b7216c7e7480783aa201a66acd0b041e2dda042c1c1010a07ba629c7ed18a513fe2648cd509fd3bee0fa86cc9daf267c76b89c8923f00cc5d34903913e240c15082a9123d240e48189f49dbb268c76e89249ddf083463f490385660abc48143c5878a03e2772c2f30395320e6418b68986f129461b4edf81061fb41b44edd85660ab45224ed783ea2842757c99f14723bf414a8dcf14213a864bf8995051a2622741cfcf00ae3cc273ec203040212947eb4e779a2e3b526efcddf02b9103620686729c93147c0104e39837e07240ad4e1d899e42fc6844c7587d231d270dc66d0cc61812605c667181538663df86009bf3050c6fc42d385a6111c8b94c0b8a3e345a4a7c0d70e9d189e313902e926f444c72d48f1929e23c449b4c07980e173c6054bbd8d1a2ef270ac68d1d09383641c83449c1700740594e058ada167c25285c49bff36bc1004df38cce0b441444dd982561f3a6dfc5ad20f9191631f86449b7b41141e34dad8cce0b441424ca1809e081a12eccc51942097460e4d93832e1f3a6c4c68309e5016608880589b07398c1034d7984f619ca6acc3f317d134465f483f71ce916fe77c85bf0041316e613906319f9313e2578d109763444c25046458c8a19ca2e6cbdb0b9a2f7a5d5cc4f18b52ea65d48bb106de2eaa6aacd5507e60fd46954d559a4e0fdc6a14d5387e231026a8c3f707ea35821f4c3ed07de0fa46b54d4d8ed60d0a68bc5c10b7a0082689c51d0ce5344625b85c499ef17942f886728d4714cc35144118bd617f43394409881219ca02ac0550821336e09f814b039513d627a8222998f16e43014cb189e2463264dc6670cbe180a645c0d30e9d321e0a981410395050e0a181550395082673182088fd71fac0e5490b89aa242a5f5cbeb048d32163418c7384461922637c06d1be5319e3f684548f1719bc33286048e9f3bd41294621889e159e28e8368889b113444044a38bea3a8a21ac62108ad0f062658515061a10d42b3878b09461d3c35083c098c32ee465f818918390d6e1ad845298bb18142d98252882310447884c5381060d9a628c1bd1db9312e17a81130395311e343847909351106206843f088219cc41c839a987b1a1c240849a987711b45d14c3383c6045482b4c3191ee287c1e54bff803a) (ReplayFast.packedGroup 6 0x93a405d14d057d199617a8665057d0b0640582c0a32706640c980489807300c66984c7199d463657a81891581113620384050899462e13b82d10ce54626179824ea30f01341cd517f94e213f45395179a152081214cc495092603bc0e582990ce5364e7e78d92a2df0e941a050db857614425cecb9d07be2e424bac97521b5458e22e895b14aa118452c445d88ba29bc232895e88bb117423589629abf357c2444e0b9b56402470580fc881b444c206516185ea0af28afc68b1c31457601680331699453e829859ea29b345c42c44359cbe18b425884349a370704167828885ab07cc100803d1a3636aa0f7c76f01f607bc069828884eb09d413b82d51102072a276ca0b040213b402783a2815f02ac057513b846e0b1a899c54902b9216642c82bea25b42441d849798a6a14cc4bc4c439dd2310a88ec19b02b933b667683df19f92ffe214842b058d066e0cd819503951dbe0068bfe887f273446c8a730dfa284a206ce6d087e10343b7511b94c228f453886a911b10b560e582d520e144360f78288a1b725344fc846513fd431e30e85789ccf399c1024d6588520d023b7d1131cbd0c1e3b783fe836b06d4183497588d211ac22e8974969711a423589689227436c5c183db171506d60da891307e22d2a489c1b5122635923d9c7b32145365649289a300c623626b5c7a91bc60afa2dfc6610b7d0c1e8bc83071ad60f4c6ca4d819ace30341b88d80a07305d422945bf8cce19b42df4e778b46094c087815c9ac7168c3f8815c9aaf2dd4683820f191d354e04680ba8f671ecc2aa40d781ae094a5bdcb41133a34b25a5c3db1aad2d1659f82111789091612285289373129425784b10f7239da369cb4b17120dfc5a246a7842233fa00dc6d30d4e158c11c801b1b9e2dea43ec87d13711a9e11c8d0d00371a9c00d83ab1aa6267a609c5d10ba6304a095c1cb126e0204095466f8cde358a510c1e32205009641c81cb144202ac0124ff989ce358a6dfc995135626244d6893b1b7e268a7a6ca3914aa235452e8a57033a27a27a2c0d312913bfe2db90389d4f075c7a646d38da608e42be4ea185e63dbc8304e33867e0d046aac4af1ff11b4e00d8d530756355411d910b1c66235449083a70da6074c7538a529c6708ec46a892103a6006c885841d08523b0452b4d5580360eac11d83a7092208e447d88d5221629745298817147112f625e89909aa7124447d44bd9312269425e89a69a53005c05990a4979b16d45e64c438732072a61cc63d0bc52f761bb870097a716d47194a9586fa2e1a49acb5507ee2e7248acd551872354c6214085838e021247dcbd311f60dec1be8d4091f72f841bc8bdc91e72a5447d8907055224d214fc29f122a23ca00dc01b0ac608cc11c8d291a1a32f400d823303e600f47508e4b1a76078c6258dfe9d43158c00d82331a52047484a4d298d12459472c84f31e05006e2b182391a521a248b28e5909e6006c5bdcb5f1d41006e69486890ac6459430485b71cb213cc3038239046608ec2a78b7b16be431c0b086f107560e9c8c0899512ee22e44d28989133e0ba404e81d7091a043477f893b003611ec8ac8f449dff023477f816b02d2269c3138990a18f158c34486090b6e269447c8421134534a611c85630a9e431c6948e4b1a76078c6258a18a18f2dec5af90c71f2134a611c8b4897a734a4693837f17a5441e88983c69d1b15b474651019946096c6694b6396ea096c5b14be39e622f8a87ec00b06893436686899512fe43e615289aaa153005c85450e787123c2a6edc48b0c2619e429982ed1bb543760e78774a1af13547d58f0aa1a32ea46f047f7917226544d087f71351431e77189ab134a107c4d14f91934623e421289aa97b7398c7c8440f881e128202bc05717b543168528252a18700e4804428d931a266c1468982a17f152c8808d2ca16b167431e8e059c0a19ca02ac055074540960df81c902c538ce33385b3149d34ee0de8e329a4b139c7064d0d9ed2291415489e097bf463c708444d889a072a412c82519792f6e50f833f1ffe13bc1434b418a962d025e6c5b706890a7e14f88f896f734f45bd8d0d1a762f6c692820f20492d06058822c853f262414f89aa84172f7c5a0821104162f32854c015030236ba853cd17050541ee83d8bf899132dbc1058c8880cb00b403250a1899213346a24bdf97be2d0c1078bcaa0fb018c0e98e5297c7014c20c45cd8b9a2f8a7a2c3612079346e0c98dae975315bc31d883e96db2ea4291429b85362db483e4ba99bc62674209841509e2014a08ecf450402282c101811d1a3524b65d4889f125a241284fc2ab135524b644f82a912592ea65d489aaa05b134c816507d91f20a444c44b6d854e0a3c4884825904a2db214dc9d9120a0a6c4bf5071a14a095248ac89f055224520fec5b903f9419e2f8856d20cd400e7b79002935f26bc1f441fd898207f2837ca4509fa290a7fecffd0511302e6058344875f27c44f489e1137a27cc1d789eaa0db4314861506987aa0fbc6124c77a0d236641eb8c76a0d30f541f78c6289eb384477084f49ccb1fb47dd454599da309c1f18cfc862b12bc732854483fb07f418a48ef81d2039c47750678c5233da831c275059e072a79dcf3b19a52f9e1ea8be69e77332c1ea8cc8981739043b5466f8c7a4012332c66f0cca18024bdc2f5214a))) (q (q (ReplayFast.packedGroup 6 0x385a332c0c503be001c08d81c902c63fc417a82f10cca0afc7f79180800f03140034be797fa2f9a035c60722d61682008c76b1049001e0ef80070236388469d806b02c608ec008897309421444089911102c23a447909009001a08c411b83ad075246041b2908118022fdc4128ce914aa3abc69b4c01907e18ec6f04bf799d2267a55dc9a5083e26aa008c3ad03be046c003806b02c6044c1188201046e08ec1d481630226043c00886070d162aec8c0401196be28646068c47235d001e008800717bb134c1d68326800f031411b80110236077c00381c321863942003c1df0186072c1188c4b057e043c08d8019000e39dc84d8763896e12a48af400783be072c0888c4b04020afc08787630022430c08d8123047602d41d683a90d1644dc4348f17000e27644bf89bd13d627a43ff8bdd2199023e19c8caf041e40746ab40079b52316c6578c2107f6469c6ab808f219a001c1884beb8d16081c6588d83094a12c48188fc48ed741a479d43479eea31248c242d38ed60d1214cd17f12ea03a482e41779f9e3d8c1a34011818a08ec1188bf7027a004428890db0bd20ea48c0908101860a62008c23707520eb45fb8dab027a077c118811b05a641940618dd72012072c0068011004e05dc6008beb040a32c486484b1121e397c14c87cf036a295214cc64505312fae1d483ad219608ec05a8beb011e267a600c62123363eec5f68c4720052fae3e784931c8e135c48082891a363562169c3a9075a2fdc09e81df046208ec08d82bf23021a2c0618dd72012072c55d801117da0b4c26b86370a3e457a047c8950ffe433428b8beb011e0b248aa4bf78476077c08d8ecb04623dc41d4815d021e08dc08982bf0d163c5c6b38111068246041d68123016a2aec00c88810a9242042c791a49577191c8298c110911220686583b90feb364c4f647ed87aa2e0a0bbcde302ee216a353c4b1204e3d8a284c5091e19152609e854880cb00fc03246179b022fdc30b411b885e046a138c39704e110de1d182718106424c440411ba362046c0ef80c504e2440c747823b046e08c424884370fda08ec28886a711f61b4c10883788fdb29744e48e971472296c4ad8535055e468221bc11b046e34343f64271a36210dc747823b0a2208dc062811b083a124450c87ed16be23ec0f98a3914ba3a5c1388a108fdb23ec4cf44378476144406182370462031408d841d03be39e47378e390202043c08a83a9092e37fc78b8b5f143226ac4d08995127625dc6df8989134a26a433e81d1228616b48518437134d17f65098295147910462fe85eb074610440418ed0823710bc08d47e786822aec19f411b846e046c0ef8f8f057d046e08d83ad226e05440ac823b04620ea40e284970076124421582370a22051415f859d0fea453c3f3863d2116220413d90991cca1fb437691631d2e33fa08dc3ad0236030c24881570476144457c823b22fe3a5c4ba846b15e925d649d896709fa259208dc2310752046c0e181df038a42943c1c1c50476125c1678d5882370ea408d44bb9802364208dd1b1038a08ec288815102b208c424b8491085625d401d84d703fe1bb40418fbb06ca466c31084bb1c6612bc25b8d1318ce046c2e241ff8a223a5c6b78a54823708ec0e1815903be10ac2488497038a054400a8017023607fc78b827b0f0646aa4bac23b2362070c0ef842b0922125c11b8231038a0ca419380090016003400784a5094e12a478b820506ca25d25a5cb4b22fd3006600837f1b2d347e11d8511016a3a5c6008d1f1b2236648d18d9692eb14440a888590cce39cc8228975195e45fc74b88a31696340a4bac51120ba36446cc89750eb146c61188237105945fe8bf89a2a35f25fc4ca893b13462d744d34e1da13a34220b2ce1d02c9364e88a83391b263082840d08b210146ae37691aa9883349c3428c40a35b020c1b2511983e600f48818e6f223146ae5f48a54a18b17cc28846a78d4e32fa849c44f06cd3f2e3878dcd20153c5e2509033126d243e252890e9da3113c82d4e318c3a41122a4c03b0a9135e61138d789acf42946b34d93808201926b6c2b511ee3b242bb8f1680cb01940168e309acf4314819874e98230b9c1298626981b144450c8b5f1342267c4ca89a9233e3b425f6c4451f751fd62918d93067e12c481347658a4608b45a0909286f31d945f68c1106f230323b2c7651ada0dec6d1476586fe0df46b340dd81ba020c22587648e933dbc3fa43fb9b520ce46578c211f961d241fd8cf4a353469c68284cb1a0d469e26384c51a11469671b8510a34718bc04751a183a203da8cfc9a90a4e26b28cec11302b9466e2258362a31343543ff837f219945862c290ac8e9f46243a74b6b85e24582188c31116d523ae31382771c11229645288eaa32b0f746914d0b87a63092353c6a716dd0f061b58d0a86e70dcc1e049af883a26ba1e2c179078945362b181a29dff1a2c77f4621810618826ecc36b1bb138f60e78e3c87830f6c1e050d38a5e14c43c349d78b7639b221ac4350952397a10dc0791f3a275c10d4d2b9b6634aa842c085050941a61f590d29c8b1ee42d181131e95244e4898e44849f42941274c83806e320a3f2c68105fe1fcc39581b10fc926768348cf507ae30ba18dc04b063513b64ce8d2d09d9362e6348d9f07c6362a21ac62d02ea10d249ed085127a) (ReplayFast.packedGroup 6 0x38ec0484db985e20bdc2b1823d00020bd461a8ae09b6713a483d4d9fa00a1822075c68120fd024e04980ea9b370ddc6fb484989fa26b22a8c55110920fd41ee8d8e929f0fa44a789af07e6367a225c16f0896454c6db489d913a22ba6ccc43d070a353c64d4d9780e20f326c9c2791bfd36463e78a54902719f44094d8b81c6099a6c0ce731d7135be00b800f1bd50e1e1c38faa9adb0204057836499cf339c1bb8bc499173fac64541ed861e07b2554c02d1bb911862308aa89acf02c485f46a783821a9a688c1e11ad90d1e215834698873fbc688442d800210b25dac6871769013e027911e80ab19b402a435d81560d720fec2f503f90cbe83b908483df0cbc0f74b9d870a310a337c6430cdd091626682449373366c5ce44b5896a26e2688d0d11c8d30a602b8f30976b18748554b358c262cd254dc2d91491293601c8dc0949334444bf48a78cfa19e4544473f839a073c0e888a687b70f6c5a946cb98521b2c61783dd19e91b2e1ed83f51849105e20b841509de0d0a2fcc5f90d0219ec54d45f9949219e452645519092362a26dce5922ca147a002c02f063e1cfc36587dd000a03aa07fc03f005a1334806820f09be1cd426d8e2d00de2f946e1855103a603fc5da4223844617e26a8c3831e29350e1b583289a670df42668f589a57153c6a84d27800244ea691c0c5085e01d262bc4291de11d960208fc71f2d1a561bb8c5680cb15c403246918a462d048878764846b1a4411a8e6683db07b434a481d903a34ac6a1481d903a34cc1ef8d26903b36cc1ed8d228e6f1cd439f87371b861abc40e4d578d1e3d8269fc6610cce19b413646eb841e1bac5da4a35800202a41d84a1d952228d450e8f5b151d2e3e5c791689a731bc462e4d37a2a23a12698ceef196909d677a82749a4b145c6fe8df49a3f0ee45394d1b80020f341e38e6d00e23dc21d0c6670cc2398c1d04131820e07342308aa901ca04c2687ce5922ca40ba2dfc5bf0825342e0de81c702bd243e487834299ff012c676c0371bd533ae06290c0999308cc76b40678082019a658c5111a2a01d2652c6f72015020e0418df89937416c00e87b484db19cc2f18f0f04d9282e756881483f3287c50581f898cf006c11e45fd8ae63914381428d8bfa0a322ebc67f0bad0db61b68a5498930c9c19484a521f930462698804881334b45a0854b0812148a606c3831d1d2ff6803814f1b752fc664d86488f473e743d1870e8e133eec0d04055838e0152162c2c50e11103e20781ca97d7396c0da427584ea035a5f3c4a9094a33aa5c7cb8f07da342a5c7ccc907ae307a55ece071ede3cfa554c16b1d312a767d990f7140d225e11d80749103126c34783b090973e8c41147f5a30210bc32386068fc7075421185ab056201f23c5c53310951e26870872f0d821d6c80c80bc87cf420c1f3478389be0dca35bd077050615cc010450b9bc23a32275cb8f1d7d12ee6988d271a660f4c69c448788f63d82231c67304ee2a7206cce5b1cbe03640af440782b239ea038c00f002e01c21d7c96903b6256a1d0c27b04050b1635b8be717e10a764d389a308c224ea104c9ad1346117c4d341df8ce609ec10441db88de118c4b140a789d60e8204ac96712c2108c4764065880e1282003c0950a0500060628065014e08ec0039025218a029c0008064800f029c03281db1f36029c11d81df039201945fe800183b6001c0c180b5033e1dc45718aa91fba2adc55e800080cb029c17a81db05e201940a6814f0f1628645704065814e0194812823b053a0eba032c0a705e2076c17a83af058a2bc409180b51d22019457143af83b6029c17a82f11f1a3e0450c8ae1014d076e0ed80a70392077c062815c83b7029c00381c503b5069e285815e814f031411d81a70a22001c1d780a70f120582053c1df000e08ec0d38897075e029c1fd81a7047625cc288906503be39dc2fa8897014e001c09180b510463dc472890f71a4a12841dc81650fe912165008a030a4e27e2053c007014a029c2858eca875f069c11d829d885e14420d3c0c5053a001c1d781a70f1212142ce429d834e001c1d781df0476030c2438db91c9638843038231046e37fc50c829d05ca228c5af8abb1a7d121e00381df07f704f474543c191f629520d3c007075e03cc0ef80c3034d0ebe00381df097605847b8815d10460ebc2438389070a1f8c2a443af89760f040b09065000e208c0ef815d02222fac7658f7108f6425c3c18fb31f5612a473b888107523ffc24282bb024608ec05a823107f60ebc4c1c9f713e6149c4f443fb811e0fea440cca518b615144c1478383be12ec7b883a91d96001c411847b212e0f04345848502c21f8c3c185e520c200ec899478383be057408790650c6e1d3c0ef8f7102ba3ffc09180b5110112ee21783c183be0f040ae816106063aaa1e0c007078239bc0edc49103b50f060a2800703be030c0e580ef0152001c0ba816f04620b9411d8da9018616740ef842b07521e0c84b83c1064e0ca400484a50986002c68f8cef040a12ec82e917f011e11a44d643c1878207fa3b5c76b19da3cea14ec9a314e6284c14e89a3139a45fc6878a128ccb0a047da8ed48237135c70c4007818a199408d800715e207240ef8123047602d47f88e9115c62ff4032c16500ca0fac580406595c600f40328aac97fb058c5fbc5f5121e)) (q (ReplayFast.packedGroup 6 0xe0c1288019010a20b4145832f05120c6c2d680230aa11a8e46189eb13c21aa44f945ad8d9627b46ca8338865f0a2c171848105ca3b8473984a5075a0dac3158be7045a1aac2a880230d960cba2a8c6cb21f50cbe51e8a6112be23645388a6d124a041c1c84251874a0eac24082e30d0e192430f8ee11ce6215c25484a5075a00645f88251010a20bc197828715d2343487d804f15be078c24c90950aa230fa128c68709022fc41d283ab05c6192430f8ee11ce6215c25283ad0b5a09443658ae90f6a37bc6dd425185c6120434386490c3e0b945f8885707560e942d684a904a23b8473983ad0d962ba43da8d130806007400b8d0f016608945af829d195a25fa2d6c9ed142629cc51e8a6114de29c451485ad0cfe1a8a20dc4810d0e1354324861f1ce6215c19284d30952129417283ad1cda1d4c03b80fd03c6007406783a50706126c3cd8af9083610745fe8f25044a0cbc5af89a3053a12f21a1c3a50685344e1d28ec29a1f2ba436a849902312ece5d98bb899ef34c46674c8d99ee2ecc1be820d9a0a08346464bb3978a08345d94cf799860df45dc4007800e366266dc0071b25326e0038d9e990f001c6434065800e019264ac0071a7d088e003822298cf001c8c9440f800e103a041c007010530e600390b484db001c13645bf800e16fa608c0071a1d302e0038c9a8a17001c2854409800e1022231c00708c50b4e00382d284eb001c13a4c01800e418a5f2c0071929077e00381de8823001c2084bdd800e453a1fdc00707f52f6e0038e049763001c8614bab800e44725cec00718012dae0038d78849f001c1274b07800e462a580c00723491136003844c95fb001c8bc493d800e24f2206c0070819066e003819a95f3001c7054af5800e2e72578c0071e892bb60038c3895d3001c883466f800e19ba095c00702550096003802495cf001c5ed4ae3800e302a570c00720cd24de003893695bf001c8384adb800e42a2563c00720b52b0600390a481df001c0774ab7800e412a250c00709412ab60038d129553001c8304a51800e414a4c4c007205d1b5600386d48c8b001c3224953800e38324a4c00719b5050e00381429263001c6a6491b800e360a483c00719ed1106003844091eb001c6d74839800e20e22f1c0070bc503d600380f491df001c8b847b5800e1ed22f3c0070bcd055e003815691a7001c77c48bf800e357245bc007212d22d60038948904f001c413456d800e15b2456c00714a122960038e9c910b001c8044147800e051a43cc0072009214e0038852901b001c77a44bf800e12fa024c00700911f2600387c89003001c71b47eb800e37823cdc0071bad19ce00386728397001c0e54789844e43a23a6c0071761063e1f9818e8e7f396c375c0072066444a1e2c01d1e1e167c1e283688d67001c6ac801d1a51106e00386ab0836072c6bf83428d57071c80a4699806a1d4a126cd15057216e4345842f10f21814690824d107d14560eb8533013e1e2440a4501a0de2652251c2b1008510ee247809f036d0dce0e781d112360004469430d800e07643f542f783060bdc49888ef120d0bde07180e513f10bd6003905685e70e5471942f1800e100c4294247806e33aa0aac0070002055474e424387d60fb4617400586f6062400241c9800e419c2ce41c58ac630420dfc0071ef5063e1f88c2e82db11e46a740b583060a8c071818f02d9022626f86ea807b116c4cf89a112ee268c4d6897f1312264421d871f134e11ec49d4007800e02d4044803d0486022412381c9038a06fc0ad8fd515c1091e123800684873ecc5d5403d816a02240038243007a2eaa121c00715ea090c123cfc31e29090e12181c5016a022444281c9037e056c7ea8ac7160e0fd44d14243807a001a0e2c0071f863a3a044c007011200f67f68adf1f162bf455b80070ee22ab47e98ac11c9e06fc0e28fb315ea46340d0837f016a2be42628007007a07a417982f512b6254c40689550706090c574807b0a2a3c8a0f6cf131001022655b8b01016a2be4263803d09be022400381e915fa07b457a837f0c5e091c1c18ae9061a14541b98aed1f4a2b7c2b48dfa848f0ca400341ed9b0a001a044cafd03da153c0038039006e009c1d580b5007a2adc5568ac12352393c01f824715b61e6c359874d000e00f40f480790d3202241858ae9077e2b9a123c0b515f200f4107869b0a0102d67d08bdd000d019e39f88ad1149001e5718ab70062001c0628fe50a9e2bf456d837d0121001e5568ab7048e000405a8ae300ce3f7457c82f1000d091e57180671fba2be402d824705e300f410784df007e0bd41788afd06fa2f947cc806e800f00f44428ae305ea0bc400388f515c1091e01e81f305ee0bc46334007807e00b426484df000d09160008f8483db0bd444980011fc9019e57182f505ee0bc455b8f87155a019c788889300022b6c57e8d2b0479024628b824480cf02445718ab703da22d403341ed86fa2bf2033c03d155a00fc03384cf1c59019e018803d05e60bd45568adb160200fc03c824709461c4435886b315c22b7c35581ed1552019c5768af115ce15c47ca40919f0e2b8c48f8ab705ea0bdc17880911e2222d445b854f047a000444948b795b634cc57e40919b72024445ac0b51f41024627b81c9037e0bd4178828b16d600040ae88b7116a10742ff88bf1e5a) (ReplayFast.packedGroup 6 0x8b489a40ab97e61e441bb837d07aa352a036c1d7220901468ac81c8807b27944fc8a0313fe231c2428ea6804b0b840128051028200f4077806d001600046f380a901563d0c11e40ab80020e9c11980b280db07640128001007a065c4524051804a076402881c7008e057c0798dea80a3009401e806d027607640af859f01561724089847b116e0144054800105c20b741278a3504663df46f38363171e0a341448db5082634f2055c1d9004a00f4036813b02be044c0548001074e02ac006847b05c208f45bd831506cd02ae01e806d1bd60092036c01900160054088819b18dd00f6028802501520764000801909363c2c8c088810cc2198c03680ab00160054026804b18de3dd401e8c0f143212ec1e040ab804a02a40ec8001110201b40558b3902770064079813b061902ae0ec8019038e011c05581a680db0764012814d069e00940a681d90152000444091811aae01441728c8702de01b41ca8db71eea129c25b903f0b323ef452a917f06f101b6012814d015246046ab805100da1f3c0ff406d804a050405481d90002126c643816f1e960a2c33086752302355c785805100b60b9438388590f9e07cc74b806d032a08544d98997117626d44d88f2d03ae03dc39586570f8239fa0cac6f50e5a0bf451c406d85ca02a4000897f13c623144fd821521e21fba028c02501523c52012c0a903b20094028806d1d1e44fc728884b094a254a036c1d9004a126c32f80a90002220402883951d7a460478582e51a1a1f3c52f8a3914b21d6452a845f1c5101a668c806880a3009441180251eea02a40ec80011102126c33191811e160b9400c80f101e63a3c2ce80af007a06d402883fb02c501460548e8f2302044c09e887d078100f6079801901e202bc1d181d90c5a112c1ae806d0395009623d8025082a076423d819505ca02a4000841700a21a2c16e834d033e44f4765811115c600f41d383e721d64564570854b22690f9e1948327226e3e9c00684a70c6e213201ec05105ba0d340ec82e5049a067c89e828b082e105423d8195015228d41f383b9064e3e9c00484a50c6e31dc80d87f9062200f21f3d1590abe2b82028c417082a014417c847b08b60b9405481d90002006445185e10226343489e8bab097a03c4079886f015e107c33f89cf14c6236c53b83e714ad178617c88a3143212f420f8a7d11b629dc0eb8b34897b2a044708a8903ae19ec17f8ee71e09105e028847b08b60b9453a8a6d14de184c20b8a7505f234344518316882f014400088d903ae0b9453a82dd049a28a45098f7713d910560ec847b032a116c17280a9033e058489e828b0226105416e8fcd097a105c1dc83271f4e20ec2f744178bea454480d85ee882b067c0ec847b032a014417280a90002228c2ce8d8f00120ee468f8a7514da236485789ec80a311ec1728051082a067c89f913d022628f451f8a47148228243e982dd14450146028841586060d321dac83906810d360cf8160832b18b476588b6804b0764012841480a311ec0288195022a10648c289d7227d06561da828b08f60b9484682dd049a0d32028c47b05ca07640ca908d0d160b74571804d022201445d54195876a35ac23d802510ce000403884930f69009608a801903b244f45d580f101e6065402880af004a105c2588e6c882b045420a84190b76346a1dac47b08b60b942cf908d05ba093451e8a3f1482282451183b51ee61df43918f3713c116b66468cf68b3f11ec00c81d9022a388461980f101e622fc41880af082e39b425885bb1bdd15a62bf8a068aa304540f1839507320d1c0e544db8462273223ec1d512490a2650e89f8850719cc30e8aa884a319e476741df91ea246a0c0c5871a8d04862b18bf680471a1c1288023075614242f090f3010b18f4339402384a202141418dc703be0a241c183ad00323bfc007800d0b2a008c16f82e509021a1c71883a50932060409084c115d9048600c800f0e0e002c843863d039609b409090c91af90a26141808503be006434386090706136c3df41df84a20b7c14180851b8e003c383800b0b2a008c00c848105c61a1c2fb85e509360e941c181b9037611f48b3915b0fce0af40fe82890c7a43240ef428384a2021434382830ada167a209cbd117b22f543b48bca850712041418251010a192c1d290b70cda104c343849b03c60b8c84a8dd309b32d2465e428384a21dc41d283ab010a0064172848105c61a1c64a859f1e1e2f742b68573044e202c1418a19198231844ba441b947a23648568a7284a309440428dc7001e0b9420d807709021a1c42b8ee10f6a1b2a20dc251010a120434381e309361d9c42b8649085615e43654251810a1204343825100460eac3b38dc70c923b84007861f116a14448bf8caf13d90f6e1ed8b3e84a30eb412884f705c60eac1d2857d2235094624086870c920eac17182e50c3e02141d6801918e613643068ee110ae0dac315806700ee371c4f68a3d12be21cc514892514e221dc00782a301c622d461782511d6a32bc84e8569234e221a1edc18916dd0b2e0b482ca865f3f2c44a43259c8630bc1ed8b5684a328f4537886b1451021626a841b064a134c1c18251010a0b8c4498023057d021626984d5064a106c1c1825109020b8c3438ee11ce6215c0428ae917fe344a042c2e3075a120426a8e7308360eac1d284d3064a))))) (q (q (q (ReplayFast.packedGroup 6 0x61c23c81af0679061e012818708a20c8c333842b1ca906a60ff83a5036600940cd805f069e0d44248842b1e02061c0d44351804a078c02f8c47035206be2ce812b8b6e04aa0d4c0e100be15fc32a81af0352193c2468a8f12d63b3454c434f833604a41a68ab883ff0e940cd8129157207fc1a6c37106fa2c821a0c12915720dc41bd8b1e8367123c24581b3074a0d440d9819b02520c641c541b3833604a455c81b306e20dec68e8b1e8367122c52c81b308f601da0d9c48b14b2123452b819b00be01dc75e847f03ba197c24d84290b39066e0cd835503660e9402f848d06820b940ee8faf0b3a126c2148a568683066c1aa81b3072a0e9403b848d1eea295a191c05f0afe195424781af0352193c2468a9f12de3b3455241b38336017c247848d061a06cc19180771eea298a191c05f03363ebc247848d05ca3d842ce842914c50c366d580251f8106ce7d781b30b3a46046b28f6100ed06ce17280772302243a0cdc05f1fee0d041cb83950366017c249856d09220c3458a819b06462cb2186cab902520df4249838500be29541e981ff1626110c23c819b0a162c9a0d9c05f06820e5c2488ff70366310c186434180be3fdc1a0833d0922451c7234341870a2fb42c7849509260c5641c8930861b2ae4094803116522c145978b3b062a0f4c71a830c867b123c2468a628367017c37881b300be3fdc247848d067a298c2488de2867b017c7fb848b091a0e641ca8f5514ee111424a847b189601da0d9c05f0de21c44245848d069e002c00681b31ede0d3419e8a768367017c378857301a6196424781a90366193c72f8f830682170c224836b06b2069c4f58faf11de24c443390791246213c534435582522ae41be837b166d0d3e38882dd0ea50d3602f848f091612341b48aa31e1e10a46f141998332072a1a0c341001a02042fe8752868315cc06986f11cbe170c08f8341072e0e54477849708310d061b28faf15590cf61ca8f5486470e1441f8f0d02da2e72009c5ed107e2ea443c801283372ae409480310335076656b8b3703b22c82190c3dd22490a2623d817503ba0682094c321067a2b2455c812905122c3c0c483230682256a144c12906420cf45648ab9091e122c2488b0d069a0a240d3834f074a0d4623b8a64869f2b244ad80e913d10d3600083a914c2257407289228513122c1a6808d12c60a244af434d8916237414488d882530c8419e8ac902520d32144c3d7161610f41444129891e122c248847b004a2c345328929075204a4558428985122c421a6c33d161e0c8455c848f091607740d0817514ca0e9452c834186fe2c4219ec3210682116c19e81dd034205d402f84d5091e122c53283a5064d0d0602f8fb315ed0cfe2df91470b350cf655c833d07122b0c191818915ed0cf689b805e8647123c1d2895c86432b943b8805e862b15ac06683c2861b132419042db899244ac8924215832a403a09dc13b0e960c8a02fc05f157107fe2458a5880bf07fc02f8aff03930df40d3c48f14aa0e94530405f80be2b9410a83b3034e07fc57f8b0303921e043cf87db15b9085602f8aeb15ca017c0ff8aff16060e0c1df82db091a3e9c78a8009164e085455942db8e8a1a843c091290392069a02fc1ff16062bfc02f8ae4846b0e94550405f86ee017c1c48a5480bf0ddc247805f0ea21e042388af683ff07fc57b823516060b6c186915715c90c3657983ef15850b6e1f58af2851b123c246833c85130ddc1be8b08846b07fc2488af6842b3e5c58941ff96060fc41fa8aff160618bc2658ae503fe303456141ff891e374457541d980f6123c24583752246065a06ec403072a0d0406e8499107107261bf8470834f2bac57b838715dd066e0ca8170832f122c1ba9126832b38047dc417388521a2c4224171899a3eb209dc36f06a1020e0408082825710ac72a8f2f03c61a2c220918081e3000461a40ef925e0ab452340a9996a0df4661403d86aa0f1a012c12b01e202a4012813b0652003419384a706ce34b41d380012211009609583a70002076405480250856125c09d80f3092203bc21782e503420b7417081710b3a41b40b98d4f06ce256481f802505ca10bc2ce812b074e04ec07780a9000245fc657803c82e703bc00081d9015200942158497027603cc172842f0b3a05be83686ed14a904ae17280ef004a12440ec80a9000205bc181842f0b3a10ac24b813b01e61b2c01282e5085e05bc145800108561074451812a82df03bc012849103b2068409d80a90e120004215849701e610bc1728e6f1e2a16748368d9081e722dc574839f07621504079413b804a1244077905e8257106c53640f38ce2413c1e440f1804a1244012842b03b203c40e1839d076903c607781d90342009424b842b05ca05cc0ba80f1067e390445640f1874e03bc0e081d9004a125c21582e502e605d4571804d02b602a40058329116e0bcc217859d03462fa452a917f0c2d03be0c98025092200944a480f301e210ac054801901de0654095813b0c461152095c1d9004a10ac0ca80f301e225240008019015e02a4747813f085e0ec424b853b025605ba0cac001003202a4012842b01e203cc4a480ef1ada114c09d8e8f085e05be3e78f4c827703c40798001003200944a480af01523a3c0a8814f05ca076416d83b1003623d411a40ef9cbe10d425b8d6c8167) (q (ReplayFast.packedGroup 6 0x133c019825f0af632a405085c71ac1032e5dc8c2319863c541c180cb20d63e2c66280c5183a32fc6308cb907ea18bc03d832d095206fc6dd83cd08660d5c8908474837f0cb425480cb018a257c82f8d96819700dc6a18f8b0196031418d8f89198a3c541c48383197632fc6608c7d197207a43c140cb806e30747c58cc5065234d41f1802f07120e0c5f08d2f1a6a350406581be8683330c65c8377177106fe0c481be867f460473d40858bca02142ca8597098100b6018802d167d0c865b2900116990c7618e832111d90cf631d86410ce50cde046806c866b06e48cc40f5929203d2191c6871db50c8607280e912090c5618a8e6117060fb45c8431d81ca039c4a5431596a22d541e98b5285b7398c80d40c18002006408a8e211caa057c0268de701810b4e25083b8851b12845f44277875208ec11890808233451c2b8811884db16e4781424b8abe19ca11ac6670b6e0b4a115cf8b0c0d047608e8b5e8453309c1fb8cfc842b338c67d41f18ba230520dfc24b0d623ec20aac1e31895037606e85730c8e190c31e81f102aa165c11584f3095a150c16f8255037e003c6e3838b225905560aa822a83ff0e2c6c841558ae6191c10a8155010a09dc06e864305be0b8c3888255212207fc038816083ff425426c4155842a05540ff82e50ae6409c32383cb01f20b7c2b98255003a279c1c587cf144a235452b895b13d2296486e8a54842b03746f182df1b61037606e815584da0b7c38340dd8ae60b7c12a82150c8e45dc17181ff05ca08ac321863d03e2055424c8ac10f4a1f3c6dd822909e60214231851f0b8609fc2e080dd16be21b2114c55f073e08a435941558ae60b7c12a800f042a005c00e864722ee0b8c0ff90270c8618f40f88155046a0a3411e840907610a362af823308c6072400d426d818e030c560423586ce353c253826c842b0854115c2df1f3d08561d281ff0c8e0e2c16f81bf8c8e190c2b9825522ee06fa0ffc57305be09540078eec83b3134443c850c8393398c10241bf803a0da47f184a7078906de00c84ac8367087c3e884c08007000c83a41af80063de20d4c0030dc9069e00186e28337000c0db4195800619720c7c0030f1d05c6001878c810b190c042413b8fd606fa01fc03f09be1cda095c22b15cd04a67348dde81ff26bc1f4894f031e31a206ec4d10ada008202fc07115b1000e55c812902560374248805f00062b441f091250d421cec3e58b2e8007017c0cd8171157204a4018848f091612341e980ff077a0eec001849f23220cda07fc129033605c402f83d3157200c4247848d0ec21a843a1873b093a0cd202fc19b02e2017c09d80dd092a0654248812b02522b3c59183ed042a03fc593419b827603740cbc495070a124c1ca8bed0b1e0c520b8c05f0276037424a8195092204ac55c812900622b2c58a817116260fb416d8b18832b0e1421e87a517c905c6094812b15960fb402f80ff89a2122c53780dd092204ec02f848d08f210f443a833f14d9037655c812902560374569837b02e2069a06ec17102522ae40e480dd02e204a42458355166e2cbc0cd819681bb05c455c812909162bdc1bd819501fe0624239877f0f021d7c39d83210f9604ec58d80dd165103fe20e813b025604a402f857f1596335c0d48ac515ae2aac07f8ff915a9065655c812906f604ac02f8195035e2b5456b87cb03661cd20d7cab902520dec018848b031211cc3c0873b063906a624b813b00be0e54026839b1d263594498856d226218742cc4171825205c40d483f307c22cac59281af162e076459983550329076609481a907e605c459583e1164a3fcc02f41a982e204ac0948ab915a62b441bd83d9159e06bc565819503522b520d9c697051a261c56241af81ba04ea0cac12909922ae40188195063d06a602f812b02e22b440c3c66f1f5105c609581a9025104ee095812902e204ec0c381a987da0f945694187957205c41a0818706a61d0439a88890251061e09d841d02e20d0409581291572122c58f8acd030e06240cbc4730f021cec399413b82e20d040958ab90252122c09d8b1f159a06241f984730f021cec3e58b20827705c41a0812b157204a401883530ea21e040cb81a9027607620d4cab902e20d041a987410e6a06a40b8834102520c6402f848b07e60f8459281b316663ea40d782e521fe0e2c215893312d906ce0b88341036506be2b8849709a23ea42f98fd90c3a38c441384050ac1065e095812915722cac56883f3032d05c624881af163a12440b841b3825213248264171957204a41b883530e821cd40188171165d06be0d7847908ee116c0948ab903660dc41a987410e6a2e340ff83ed035107fe55c812906e200c402f857f0cb61954247813b15162a5c2a983a7152506ce0d7847908ee12440948ab9091e061c590837d15160e9c6e241af82522ae40d7834d0366122c54841b3891e122c11a41af89222ae4094848b035e06cc0c3837114b1061e0958129030e2b320d9c48f09160e942418970835f017c247848b0306191c24483a514c906a6095812915722b3456b84cd0fbd066e0958ab915ae062459b418787da2c72095cab900be123c245848d036600040f18025035204ac7c18aa311ce25c43d4842b011a2a3461e859c8257017c0d981e3030e15c472f842b0256311c2ce418780be066c0d981a901c2) (ReplayFast.packedGroup 6 0x2d5c6178b5b047a087c59e825d169d069e170895f03ea249417781f500ee0b8c1818c1d034e280c7fa89ba83f3107478541a7860607d403b8c1d034e25347fa8940834f27b40fa8925060601dc60e8ff5052207d44928a71117a26340e682d9045e264c0fc89cd05d605a44db8535013a041c0d381a90dfe1c743e183ff1ec90bbe07189ec83eb07d4170895e83eb07d41718a7483eb29c411789cd0a6a0b6433c862b049a10b417788cb117a231c46788e903ea0a3c38c42efa302116c2178a71045e273429a82d90cf20aec346851314aa11dc1d282ef0c0e18242bf85a5000628a2177ca71139a14d417786790c5613dc4b98f2121da372c31486730f4e16940b881af0c2628da120c241051e1c5a0cad181074a1222020c307202e01040ca458180ee23c460e4537856626a2263c1d71be10ffe0f9823f1af9065633d82e920520ffc3f185ab098e3f8426e85810f261a6c34b87870c221e1429b81948ba32c1c64545c9914630ba2dfc0250ea516f63778025149916d617280771e4a0c8a2d0c95712d216444b1459fa1aa1ffc1ba8c8286df18ac1b7459b89da014c57a459983c610ac7b8457b9f6e392c4a945758d1a2cc22b8c0251141133e5ff84ce860f075418380428ad700d46194561855e26b22aece691821154e22a8f7c81f703ec7de45498ac612b22a1ce8f226e08c40008fa7064e0ca478a84a5094e12a4005800d001e0ea4102836516be150c2188a1f04a609644bf45438652003c19384a9001244dc0b983f71cb614fe2858491062514f60698f49004a03f229dc615062d11462378836881b219c206425da01637343ed425984ba114412c41318c2604c2128c1cf011a094228fc2af09fa203c17f86572271142e28582e5135a11a44d1450b927611ac4d144f5a26e2ed20aace4b1a76055226ccebf203e3ada267c1e9093512f636984bc8993240488644c1873a0ec21f4c9b907d112f65a38a95174112ee2e989aa886b10d481c44ad80261442251cf391d910f861f0828688e70ab4239449f8c4a147a0e0c1c119b512762da8c9a805f247c01743518d020d421b9c1cd06e5123e0ea84a2891b1574879448b9ce613d20f5c1eb1a4911fe0a0854888eb20346b1430b86161d9221bc1c3086d10460e1841088e707543f2420d841a330a098c421026111c60628cb088c71a0c5f84271955a09c222ac1130cc91136226874c80cb071c032440f8aea103a228c25b04be306a12ccc2f1966096412e43d988a231c462683d918c511466ad83f322f5112e0dd81c715bd110618180d9977203645e4443d93520efc45c893b133e229c70189768837041c0f644179fd2437a20ad11712fd104e11f862685ef256c03b82f68813267c78a8fa716be0ca4193800b094a1016119820485ef0bdc60e43f787ee12441fb84290652003c19384a91cb644dc74783fb8d9629521fbcfa707eb44dc30343f1858e0afc0f1919c846b08d430042518a4e09421f6ccbd07da30721f5c31f0dee33621f4cb850fda2e2a1f0c8f70b7a1ee21e9c46d1c910b4e229845103823cf20e4c63d0c86246c5b581c882531a2c66340d984b62eda064c4291ed502be3338dad15e20a12009c68b1a46158c4b98f21018a01d40388f890032171c8c081e300260324145814d077602bc66f812907a6094c1f080c500ea048c7c484f707620dac1d283e92075032606280190ac625cc79080752302004c0f18d231bce01c48c78e1b0c0a211427985a522da03240e184bf1a15032606280710ac625cc129807503c6036400c8f212302004c0918f8909ee171c45f82d3067e03241d8836b090211dc1f489fd140227744ff8ddb14050fa662d83e78d8a4452064c0c500ea46040f188bf066a01c44b982531cd2006479080131c36116c0128de71f1213dc1d283a306ce450c1f3825d1c3a03241df43e7890a231c500894d13f2155441b87b087c32d0489a43dd818a01c401a8deb18ce03f21e9cfbd077203fc4088bef079a054c22043c9827a05240e5402d805a2d9c0148bba80d7129425885b500d50cfe19f8795085e39ec6d4433f923e00bc6d48f89015e107448f802f045636a2057cda9018a02bc1e4891f005e36a41d88389067d02be1e9891f005e36a47c4802707ba006403880af048e0f846a883a287c33e2c31b43dd818a36a21e9c4071b510f266d4891f005e0f1e1d58f14805f2eec0178c1e878b150429e853f19ba42221e1c2d905c63c221e0c67b0fae3c121dfd19f133d0ef60b48f3487770ae473d40c1822a030420c43af8ae603742d043958aaa1b0c6a9438d80ee307418ec31d20b10dbe2ce9055185d0d76620868523290d660168cb48333064c0cc4357885221821aac1d7013e20d4769403380661ab21a9ce4110f10d4633f867b154d0d3e6008ade869b339c6d1431b8ce60b4445a41db83b60ebc233846514bd076e52c81db150509ae18d826b001233ca18dc403189109ae89b800910d20e3419384a50652002c1a2840319ea130c5df83bf19c21244677862f1ba1062682182c681271ad4364818906fe024a124cadb040d07a67988de30882037c42d885d1d0506fe04e80bf1d2a3bda064ce7b20da032460b8c7f191e15ec63d40c982460324651911504d62772064c1bf185e33d4659856b04d6096406441bf837e306c61280a104d6096c2e38248837f))) (q (q (ReplayFast.packedGroup 6 0x1c8c2ad8f67122e00041268195119a281451381cf05da043404f81a8841728c45408a7b1ece3c7c8a441a18faa1f34392871b059628b42308a2a8183009433f893b018218340d0861d0c3e42ec14e8e4901d225fa0d0c93b135a3afc7738c3a818303044bf80251276075c0f1867f054a16240ce907f16ba01f44d28729134e194421587b7188e18d44d640c1804a24ec0eb81e30cfe171c17c841d1576170c060828b008625fc433872b0b1203a4339870d04ca1a1c7d7823f046a30bc741885b02ce02c41e4419b8516171c17c82c7004a19fc17e872b0b0a0c5c39487b70e1a184c2e382f904ce098c074823f0416189c4b140b7816e06840b3819a846b24ec4ca83d3135908c60e781d712ad08ae04e809f139508a645788d111c6136446e41dfa1e618da06dc35b0c9102ce8c080218042175c21780b3037a077a059c42f0452008487b82b90032078c06b80db0ec5023e046894a804310bc11590f70452006401080b307121a241188e8f011d08c6194800b0469023e00c82290456008405990f7067e28348978fab0986308c34483890246171c19480090016003c4c48937011e25fc1888cf0811f32bc6108339011e1e5a010c5e50be2135419e856d22b2454401041df8002070c7658037114902ce11490f7085e283415c9157045600040f1868b1846394476581df016508ae87b8fb3085e18da114c42f0452181c3b884d5065a0582114c42f09a61d9c0b08f890455088646888b9055a22a2105c95712ce255442a896883cb232447088c3119a09bc471418587ae0f54617416f933a151208ec07f0479046608c8b8b16a20fbc5c24119848624d2083c50d0452332a07cca1f079635f2078c5e50be2353c5568ae081ab12c427486c6818b09c48d640c39efe1ebc5a140a58b9e26aa051cd0117860df466640898b6e046203fc0a5046208dc1d483ad018a000411d80c3124227245298a3914b6028c0ea899f07f63bf427084fd09ee13ec74b872b0e5e1c9c77f83f70da21d6c7128a571d761b341108efb020e07cc044807f1f923354105812f030a1f72061c0d50186029411b8001169202a206ac0f1075a3e9c06180a5046208dc0628001169232f406a811d212903c61d680a50a85030e0528237075a0004345816f01863e9c2fa86030b7230d2061c16f046e03c41d483ad19d2030c34580a50462079411d80570b7235cc83c82c515522ab42488365235a1cfc07c834f1a022f1c1bd8cd0869f000411d8dc50ede3972162cd210b7207647b6416f81860294054868b014a07941d68fa70bea181c404844d001232ea06ac0011f21011676c80450d99029669381e501aa2264052868b046e00040b741939f4e3ecc503416f83d20af2052c23b075208c4693868b014a1bac0f2816e8157339c81a40a583ca0354145823707520eb4000823b014a136c52a8a71124a298451e81d510061e2c3978a750eb6311c1a58a6e814b079469380d511321a2c118823707520eb4000823b01560034052832906ba294415e8647069e0bd46af908b090e0b7402840ab81aa08c411b83a9075a08ec0c984f702423c847d3836507f60b140558d7087f7000411d892107f6267a0c9c1931a4e03540f28899000234745c743fb939228e452d85350ff50d760f28899000234741dc419381aa08dc1d68001226e324206acd270d1608c41d483ad018a08ec24884290bee17fc06a8e8f064e002419484a5094e002c006800f040a0d9439f83fb0b3e142c18940d59a4e10a4345823103ca0ea411d835d01a905be06184a081ab0eb41d482370462124406a85eb0bee1a2c0b78aa91d4217b414482e681ab10a420e868b0516000411d80e100ee064c3b785b501aa376449085f90835035606a873e883728e420d8a5686bb030c1ae45f5875a44da2f9c527082d17be84a8cbc8bdb1a1c5da83a9075a439432445e1a2a2180a2dfc5bf0e05175e01c85be8b37197c16b45799e5a1cac3e086ce8a1b090c60f83ef19a5141e6728d0106ee2f0a282c5631e4113463fe8cc288e32d145dc445792123fd447e82a31335029e33980a708ad0ffe88a824318b50f6e86c8cc486bb1bac250425b9956096c67e40a981522ee20ecc0a10ac617b4268850d03b218f48a842ef8d1e3b6a13bc837106509162eb8e3b008507d60e98f06836b0d7460e40fb83ae074445840338066307a063c2ef01f60b8c0da82c70a0e08f413b82ef05c606d416380fb05ca2fe416f8507047a13a46c4861d018e2bf20dac0fb05c609120d1cbeb036a035407f40fb85de0ffc1188233044e068c580861d05de144415c868304f619145f3847105160b8c26984a909d20b9427b850501f61f3c490899f2216256c52d8a3911aa0f6c23940fb8952129c7fd836717c6003400e80fb03e914161c583a51fc63a0c351800d003a32dc19c80fb1b290ffe17782e3057a0afc2ff85e9044e191419142ef8ac60bba183c25913d90bbe17284d3060e144417782310a0a129c274822707fd14160b98bb51c2246042bc807716e207d2183c2e3094e13a42b180a105de08c4113830707ff1a0c31f8481092a13cc2cd83b0860f46042be42ef89521a0c7628bf922ea005c16f8254852316e45fc425d803214143f541f585ca460431581a71b2a01d403b81f516ea365403a8da7167e0f6c5b78b7316c20dfc26587a283eb) (ReplayFast.packedGroup 6 0x44dc11d88fb097a0de4376889d04220d240468355134108ee17c8efd05ed07ae17c81ed03d508de344914483db10bc02f815483d7044c68681ec83570be403f85b91a1a06ac089823103d607b61d581e300be28840f68a5c8463044c1d581e300be288446a81ed82c6124474788fa83d70e9c2dc867f0356170c0ce41d39152108c46d41cd80fe26ac4708a891ce22f0453441ab85f216e468685c3086216e42e185ee835329846ca87d881df03bc471419d83ae0be468682ff0e5e1b041d58025033a29844af820b14a906760eb82f91a1a0bfc39786c1031608ec0c6418f94c6295c1058960831b075c17c8f4d031e082c0c68a62831f25840ce894a831b06744f5418b92ce29741058a6881df26b417c818b125e03bc03187d9074e29aa0c5c9ad03160a844fb418b8756297c0eb82ff0e5e1b041d3802514d6082c4b4407d8b56107c03e417594be297446a8a5714aa107c8b040bd845602f2064cf2d05f6075c47040a7820a2362045c1d30462009448c404180820c3c7ae4087884238aa000c0011256029c4f9808b14860b84043408b93e60004495808b014e0a8c0648580824b076477f4087824a1602000c001010e0b8c5434087811600040128965031629c2000c08b004a259400088df230229c45218175150e3afc397845114b60e9423b808682eb290c045918108f229fc012896514e226a44f982a116b9049615389a8811705d40458125014e34342c0417593e604944b2808b1486063452d800111be2a140538a7101d20a940ce8c1d16ba29e453f8ee308ee00d46758f748117022c092c025150a24ac29b892b2092029c65e843105ca2a1c542812505c2290a092c1dd14e2161449580a71e5a075403e85790e4e1ca43288a171c4a1edc5d1811f143e11a422f81f314b629fc0ba83a50396299c366822513a1029e5388125019225940538a43046e0b8c16c82bb056e237c4f9831d150e28bc7938a16814f04940648965051629c40e882fb0e5e029c49580012302237c4f9845b16ba20dc53f847714b5029e0928a7113e6029c403842914f1029e1458125019225940e882fb0e561c343458a71003227cc5ae880714fe29e42db818f150e2ed423c861d188e165c04281b90376029c5fd418f92ca29c42c68d8a819329c401282e505c20b744958a87148628bc4f98615100e16347a78a7908b60322092ca85024a2a1c33b8a7113e616241458883031e009417082dd1256290c51780e720920754247885f0c2a21940f690b10c661c9c2d485a70356131438d81eb0599063e0928a8514e227cc2c4828b12ca03a40c78a4305ce3cb45ae872b14fe1c342098264824b2a1453889f30b120a2c172896501d20b8c5218f2d02171cac3868266821307447a384d906ee1642045c18f12c9021e4b28a7f02d6021c49581250efa1b842ad408792ca119c309816b14ce18ac43f88830002093446f8a17039e027c71e80870116062c52184d9078212ac775858b0216042434e8d9a8317000446f81cf05b2062c517412592ca29fc85983b30c26299c538846114f20734309816b0ab61b6c36f87d518762a1421483ad1bc6456c46f8a170202027c17681a8816f038409280b6847b038c1538c1c837f287c14f41b58bb60ec2038c91515b206d202fc071112e0f1c02f8491230208e468688fa80bf01c424883c7112e053c21583ab14aa017c8c082391495017e11d891500be06d205cc1b514a901c61d58f15037e158c11d83a7047a01d401281e30abe01c40e18335045a00d457c407184720eac0df8563047601d40128d0d047a078c0388de70abe006402d84bf1a1608b43fa8eaf0b5a26b44bb88b91276265433d809d011a02e211ec2390d1e012c6088d0c837f0eac78a8563046608ec03a82ef004a379c1d382390d1e016c11e8243053a29740df88d4853b40f42d6836308862f5a0dfc23104e228e451d89c7207a0d240df42718cfe1f843ec809d1395090e4d589a1132a205c45c423d87563c5411d83a70472016c69080a9046b23545298a3913923b5c29c84b8834300e429e418da11e000446f808d1da6027c53389a90002237c8478a8503a20abc021872f0dbe06340d681a0831b000446f8a7108d60632105c08d1e0d06861d2833714b5063e542823711be0b8c5438677039e0b6451789f3105229c20c5c239230218ac1268001045e10b4105818f03160682105c8c91172230c147871e831f05a430a846d031e1b6436f871b0faa082c2c683bd1cae285a105c9f312fe26f433c86dc831f38fc0c689f108ee27a20c5c16905920fe423681830c5610cc74d818b0ef21df4392823f0d7e1b842ad818f039e1dd4740890501c20aec68a81e10d1a0654217823902c20cd4685805b009212b42ae80bf1be24594116809d137d063e0c782371151063e30a82eb0c56000468a88c9032a08e42d888d711be19e4299818e8343184c0b581a10faa1cbc75f8a3f08da27bc2c68e57047229e20d0c46d0dbe156c493800111b6073c71f89ee83170684309818a834328b430a818b834230ec10590bb030618ac0c58a77145a0bac7b387210dbe156c4948001049a065446e8a1514ca073c086843a8317068461d820b217611b411a8a2b1ece13ac3908a3f0dbe1c942ad8439124e000446d8239039e29e40c583e31ea108d685d81830c563a6c3be87770dc2)) (q (ReplayFast.packedGroup 6 0x46020d3c239034d105608984a2818b2ab406243fb8ba22bc2057c65f015d022e0eb808a838306ec0e04065837601921fcc42f057205540098d20807f083c01f40d381a634e2002c3f300090e4628a8390815f19a405743f796c62d92121c2430d6d0f6e058811c849715941254093a1962eec60f8cd10a52024c3d04305860a0c6a1ebc3cb20d90f5648a8e5f10390f4e6f6842b1219096e12d8cbc878f39ec2b58cea877b17346098c06876715bc77241b38bc606cc08e407d80fa0f821d8c42f095a058207cca1f186203e421843ad935a018c0e943a9855213f440986571cfd0dfe3ff81c908e10406113811c80674574019407f80fe04020bac07f02e9032603f80c8836b01fc0da422980fe08a20f2c07f03c908d603f823481f701fc07d401980321d1a1bdc07f08290da600c857486bb01fc65341a780fe069a1aac01909910d3e03f84c08697006421a433f80fe10f208dc01902350cf600c8b30810b0064042433980fe1a8a19bc07f221103ce03f80f2865b01fc6ca40b580fe02d2033c07f00cd088e00c8222810701fc041431180fe2202187c01908fd0c2600c848a85d7006464242cd8032429a165c07f12790ade03f843e854b01fc57c42a3803244ca150c01922bd0a7603f8f4c8523006476f427180fe442a136c07f1ce107f600c81fc84d301fc3fb426580fe379a126c01918a5090e00c8d1684770064420423780fe2062118c07f21f508ae03f88aa844301fc452420b80fe421a0f7c07f118d07b603f88c283d701fc46c41e980fe23420e9c07f11c5073603f88b8835701fc45441a980fe23520cdc07f1181064603f88e0831f01fc462418d80fe0ec20c5c07f11c906262dc81ee825f2014063c1d9018d0496241838c82132d7c0ec83db16e904064d48981130a22cc49c825112f903be0928172817b2ab41b483a5158d029e1488db2812b0c243738f7e810f1a2428c8e59046609b203ecdab096a081203ac2a121f101067518031847201fc01883ab00fa0e9c51d899511a22464031809f011602fc35e86b900820a2c35d86db0eae1b4451c868f0abe01d45238233138e0d2c52088eb1446211c4ab8487083a3b045ff8a3e80eb24641728086808301fc01888d1074e28ec04f808b132a01f448c8063017e1ae471280750ac62d7c0f98040810f255c51e808d08d6414203ec3a7075608e44688a39147608e4045802512ae023478386bb0db6278451e846b0321010e0748a3c80831b3411989c6806301f41d383ab05f201fc020804300ce00c4145808705f61cbc36080a7012a442a053cd5303d5021e17c807f00ce22743bd895c80fb0eac17c807f0082010c0338031115e235403e82c711520a2c17c85b911860bec39786df0abe062427c861d119a23742328f4080fb0eac46a88a9115e1a3c4718ebf08de1cbc08486df11ba01f42dc88c31e8223342af8e0880fb22bc47188a9014e2382021c04100620a2c03f82b90d1e0eac02188af11aa238446181d100fa238c237819b11b101f604388d911b6162403e4043874e0eac34780310572010414581d70086021c0ce867f0475021e0f1842b03d20c8a021c1d703c60e9c1d5868f00620ae4020828b00fe0bec39786c1031619fc0778043010e116c24d841d085642bc0c74087808200c414581d705f61cbc03f83a707560ae4360818b0cfe03bc02187290f6e1cac3e081e30d1e408420e82ef03d208cc0ba818d017a0116046895e8087252c22889e880830094018804100620a2c1d583a705ca010c04385b90089021e03f910b00af294c5e08a5e808b0b94022892f120a24942c684690a760b7448b404583ae0b941d380450c9a19ec4d68a6b13ee29d4031809f01ce37c435e86b90da21d5c0978135010e0e4c080841d14fa0cc47784045874e015c022807f082a1f644f5405780fe06a2022c07f05ca03bc1d384690b1a14ec18b860d05ba36344c8822b0fe5010e17283ab00620a2c03f88d511c6230c46c858d08d214ec16e88cc80830be4163403185f209a403f80310b8e343402b802507560e9c02088b91152235446b81d50086158c0e687271c4a1cac368807f0d9a06ac0f99017143e236a020c07f0cfe0b9407783a707560be42e38d0d03a6384c885867f05f2171c68681d700861c9c712872f0eb61cac3e0876d0da21cc42a78563046607b440d88f9134225dc020804483db384c3f98923035623fa0e9c3a7046608aa02bc2f90062171c686867f00fe015c11883a700be3b8c0ce405780620be42e38d0d00fe019c021872f0d820eac1d3856300ae12440e9910b11aa07ae6f88a5283a701fc03a81d317022df41bf8b4283a71cbc360807f113a025445c88d70356073611988c083571c9c712872f0eb61b3477b820f0692339c6a240958416248c03189a080af0e9c1d5803105f2171c686807f00ce010c39786c1197a30a4119809503a609c405e808d221500c60d582f900fe00c447083ab03da23541108056806307ac012805f03560be41d382e5039a15f41d582370062015c4cf42378756248402bc3ab0d1e158c1628603092244dc47d4031874e015c1d5868f0a9e018c2b182c516f22d0c3018b7f0922137489b84bd16ee00c427f41cd85f234340e641eb83ae0be40f582371a1a0eac1d3823b8e16062a11bc1ab046e158c344860300fe01d41d583a70922) (ReplayFast.packedGroup 6 0x8e41198da107420794139862703822ab43e4868905ce009416341c1846607041b291ad0102072c0f1823306ca07040f28273010246b40e58da10c4e0e8411c83c51ba61a2414181dd05cd07c600d80871a1907961018d550401076e19684bc836f0d240e682390116265411983a712ee268477b875d0e620bea023c04700bd068e1f680ca808f08cc0d18e7b080e05fc023868f1db60e9c1058c8717da00dc67441a384660e9c181805b006208d2023c563008d065673982df1ea5011e194819509ae017c6f580471cf6321c21c83a70d1e3b6c5f6855f03c6012c13281a304ea0d5475141a397a63f120cac05f1bd6011c73d84390d1e3b6c2af81e30472191c13a8d5e82ff009473d4175967e0ddc5b44167975e1a5463641638756029e0f180a6828f39ec5b2412b843e08bc38a8218800b0e941c28cbf070a2d9473d812b2302048c065838321962ee40028c1d112232f478583e5046104ae02f8b64819732d45b283dd0195046e1d2807e8187402c37c873d0185029e089807f02b5023e04782390236071c1c78281050e14442bb822f05c20b8c16c82551ade029a08dc1e7011e25ec6888239045e0b8417182d9023635f43838adf12e604a208dce7b0a22029e5af833e811f08e40f386930236023c13e80a70256409c1678959096215cc3c48227223204a419b81468257079c11c808f04fa09fc349811b039604ac02782250cd20cdc18d82e31ade21ec69b8147925a0e32053c97309d2409c02781ca811f08e4117808f014e1442047c11b03ce08bc0a38e7b05c60b8411c8001011e13441df847102c6256c293896882c704f411e8920827b023429381d2811f04f44f4808f03d9051e089855302b504f6238897e823701fc075c2e100ed028e6738bc5069a0dd46c3407f802a05440f1802501d601fc1918c470f4a046a03fc025002a0c0c17380eb1d1e01540a881e300fe0c441cc83c902fe076c051407f8926116c012801506060b9c0a8813d01d6051c1a480550516078c03f851b07f60b5c3138bed04520e9c045800102c6149c4b48277148d058e0458bc7011a16820a3c1e30cbe147403f8eda82370f2444282df22e503ae7478ce900a9030624f811a80ff3ba457a91410395015600a80c100aa054407080010352297403f82b5133e284437e822f139101fe4f48a5d000200944ad828b03c628e4075872b0e5a1f043d6814700fe116c1918a5f0752267a0a3c95b147203ac395870d13d229740b4816b144a29646238a5f082635d2060c055002a04f40f182bb031a03040b383db0395030601280150576460422d805501c201fe51c895b000206a43408e4880d74604345807e80ab005409e81510d1e0bbc02a806b00ff3bc4206915a80d7005402a83f9004a256c181837314720a2c034ca5714220bec395871319923d7a02ac041002b00541ee830d1d1e00c402a4015804a00442178e8f092200540358069114614441bc8b4b1a0501a62488e8f00d223ea013c491092e1fa43768e731dc20bcc1cc802680d700442488e8f002a23ec217859d00d30b8c6864015802a27a2013c437039500560088a55004a256c21783dd1dc600040d48a5d053a073c33e82d9144a20a41718a5e8023009c012801112b60f740aa818d1dc629540349181032a00540008a5f035227a433c81cf10520b64512406994aa16743ac8a1114be295c52e89e908da107c1498546804f00440f183dd1dc6311c747862d004e0304026c0850c0d009e01380850a11009e3b58a548023078c1ee8d3b031a3b8c012804d0d1610ec0088c47010a22143038e1b001a06dc1d1401183c60f74026868b02aa034c8c0816302220094244801100d60004103862716be07344d6893b04a22642008c04d0d16004425b84a903b20cf2008c1e307ba34ec0128885004e01348c084891dc61a2c21d815501a600842e381630222048c41f8e5f1c36463c4c486270022051c000919700d1004603f8011090a438a034c25b07ee109c00087730a4e1abc8718068828f27dc06c8969011a074a026ce8f03c60f7469d81551dc600940268687188e22140068ce901ff02f46278366809b0f740aa80ff1e16013207fc49303c60f7469d879b02aa063401280ff1c8e33a41cb874f0152051c16c83c3011a07920a3c44113ea260c0f88c0881ff286405440c185c60a7202ac01b04660802026ca1911f5005600a80c10926078c6238d3b02c6392c1d180550cd211647808605009903060f18c47092600942228443072e0e64625814708ea0b5a026ca55147205d40d48a5d14320abc0604015887a078c6238015068a0134252868b14aa30dc193849301fd013600a83450962129421e868b03c6311c1958a55186e124c0d1401583c6002c00a804d061a08ea21ec1e31db610f44568447076910f61d38691023910ee2bd84e709de182221cc15900bd10d62158eda88670cc479440b991f602e220dc08508c505e6042868307723ef47ed8ae902f23f620dbcf2106cd06ce031818e810b0764171863d036e16542cb81b3010909760118326810b06dc042864723020b946908c3507190216042811c836f16542cb81b7086a10cc12e86832082106c483849d0706293a21ac597064e106e21985950b2e06dc12e841b2082241c043801a886716542cb81b715d9106e20d8e7a884712040c6441b8c8e)))) (q (q (q (ReplayFast.packedGroup 6 0x2bc0e78bb501be0b8c0d881d100460c9c02a8329094a002c0068205017a34b41358b6c83a30a1406e8be9065a115c5b241cf850a2ed406f81e302b606c65da868704ca33fc05e8be903fd04d673985b90b820b8c752857f05ca04d46868cc0826b082c05581350126074403a810b05f5068e0d1831f1969068e39c879d19261c3c66141818c420ed20b4c28b07a504ae32490c717d1021e1ff8086808b01140f5406d85ca01b2086c74d0f7903de03f807681db0e9451c40cd9856097c683409d89fa060204dc0cb214230740d18e88813331e44478c9280db23cc17b406b885e0454035859880570864497809d148e00ac03683f9042a286a036c09d148e00ac2b08a888057027452381d3000200ac3548a6b074a00ac04e8a4703a6000440a872f0d821cac3e080ed0d020864497802512d201fc52f8c331aa629f402d816114ea10bc2ee8a888057027452381d30002205439786c10e561c4c3b680ed0d020864497802512d2223407b807f14be30cc60e8515011a354c53e802b1de601b402d81b10132026c05380cd143503de27b80ed013a291c10c892f004a25a40e9800102d22a241fc8eff074a286c53e8a6b021a0e42076c219125e03b4544822913aa07dc05080010516074c0128969039e027452380f70f66195c12284cb000214c42978219125e00944b4888d03a6222c4fb858321a61ba43cc86fb025614ac0468bce83ef03b4544816990920002076c09d148e074c000828b102a1cbc36f8219125e00944b481cf2302116c4fb827714be11dc0b48a74819b3d7c2d88f2b09be083c07681f7019a1002114c09d0447087c023416990862a0a04ec30313ee26b40e98219125e00944b481cf14ea08bc4ea809d05b228cc0b4822315120fe42168a1b048229f2111c0010b8e0aa427e8aaf014216746a34219843227dc15389ac843326b41118a4703a600044fb821908e5088e18183ad131e2d9210cc0e714e9085614a89ac826f075417f872b0da204dc7094211845a011a00ac1c10a1617ca008c0150021082e00a8298840700542114101802a04020f8c015076104be00a812e8003005400041b5802a06d20efc01503bd03ee00a80fa83cb005453841c1802a26a20dbc015069d06ce00a833e835300541df419d802a0d420c7c0151305063600a83388317005419b417b802a40b20bac01505e905b600a8222826b00544ba411d802a3712055c0150a01029600a82688147005474b4093802a4172048c01512e501a600a823080bf00542a64057802a251202ac0150319011e00a811c80830e140b64031802a0d7200dc0851b0100561d580150606005402b801b226e017c67480470466009400a830312b60dcc0348563014600c40168a39003615fc091828b0a9e27a417d80410e52157c4838085112a1edc3068a5f0a2e024433d83170c6a015404940a3802a0c0c51c828b03e606a44e48e270a720e9c52940318ac601a486681f3002a0c0c51c828b00be08cc0d489c91c4e00c429c84ed14a501a64cf805f19d1006e0348047002a0c0c00d841d00be1a3c76d807f07e200846744069808e005418181230036107434780551db6078c2af8da91d960fc401082750b8e27a41ff83e68037005400d804080cb10ac24883290012003c49b831280af00c415e401b8036015c023856300be10a43768329064e0024005800f094a12a472d8065092210148c4406580be14fa02bc01b00be085200dc0150516006c1818a3900ae0ae4012807f03c610bc023895b1ee20dcc0344057802a0c0c51c80570cfe297202bc01b00fe011c2cc83a7002a0c0c51c819d0351006e032895b04e20b9449080150516295402b818b003628e433d914b01ce063a02bc01500ae0c0c51c405780ca256c13882e5074e00541458056810f06cc4c04065924208ac00d8271147200541458a5501ca3a7c09a401b86060056023801b081208e404384910932028c5b28271002a295405c815b00ca2452051cefd085e029c4c54087808e006c11c8409010e09c45b2856303e1021e00a81608037017c1a0805f0146006c2b180aa8037017c05187cf008e05d4108849109ee006c5f980870975028e0ba805f1f4e028c0db821102f6142c0528fb31af630141bb8d9c814b277c30380a4836f3e9c02f8ce71a09028e7d3805f036e124405141b782ea017c108850b0922141a0bac04700be05d20bdc5d307ea26aa0bac17516e5017e1d3805e82c7078c0ad405f8ac600c40bd81c100be011c1198e7d16be06da02fc17b0472011c02f855f0cce058c50c80b31869058e11c868f09e6058c5a441c182f6011c0e0801a825313c4763405f80be08e42b2824b155203142c784490e91017e2b1817b00be070400d8b5f047200940db8b49186a44dc09441c1846600c40f2417b83820c0c0bd8541141e08b428e81bd038e092c330820300fe011c0ae8ab70081080e80882c682f7010418182030572082c0bd821905ce189c55e8689008e078c248855f08e908660bd8085176905ee181820b04060ae4344828b06920d84872836321de3eec55484af094e12dc55b801d010205ec48383c90b6e0b9c1e782eb00420ee453081b7139a1c04509420b804a080e18182c7057a1a242dc8aad06ca1dbc18182c70d120af42dc8aad06ca007455481c10abe13cc1418e090636163c7fe82e68383) (ReplayFast.packedGroup 6 0x5e8c080eb002e00640f381a706061a4c0778005011e0e9400d915922a200742548021045e017a010c4f305b218a200ed15122b23a1c0ba8243044e15b200dc5b9177a141400d84a51c2a0d4c43c82d10599006678591811cf6079c0d383030d2603bc00280170b72023c00c8bbd0a0a006c2528e1509c61a9c55f82cd1c12045c6f2401b8122372400d84d3051900662dc9151003205f47b7801b1ae61c1c1698fd7070600ea00dc1c7009e0a1a00cc853009e03e200bd1810606003e14d82e10719003618a8119011243fa005cb410061001e2488b9e800b001c0028481002d001e0028647003a003c00d8c1d00320014240800d21ee002c248868720da181400384b305c6433a00ec01b0032003c0028481001a43dc0058479092a1a1c333866d027641b457486d502e61e94259806c80370064002800d21ee002c23c8687024241b400d866d05862ba200dc00508f2003487b8019024241b406f84810a92124408c800f0016006c0438920803300641818019001a002c0028481001e295416390f70bd2006e322804109650066007800b000a124460e82e31dba0a5c0428e6a801f002c00d400d80160b9418e800b000a124400e8481003200840119095001a12cc0cb8f310c1500360028479090209740048329094e12a4006800f06ce0f3462a8bad06ee3192011c5df02ce00241c38c5e80430064002849108f212542408687010a281c07980210bbe002462f4021800a021450380190016116c1728021124a069c4f68045147a02d44af4021800a120424a868708f203cc04281851849006600e828b000a080c005849109020b944ad8a55124200840428fc50032281c43885a502f200241fe8a5680430014240800b092242f40518c6a803b002c00d8c1d000a124402682e300162d2200dc2e50639002e00284810036308c00586470c7e124423c84950d0e080c00e855111a633a452a8d1b20d90076002848100361524611800b0c8e124423c84950d0e0b94574906d14aa00740af804d02261fc412c89f5129a07bc04683bc803b0014323801b184611e4343800b15d241b4240849505ca050452a8203184619143238ce915ea0e641af81cb1ade065200dc00500161254248815d0c7e1a1c0b08ecb06060b6c108400b800a010424884950016006c0b0830f02b9006e0058005008219b42488481230e3cbc00d8ce914a9006e00284810c8e11e424a868701e641b2005c00518461244010816105c60fc2002c687000a002c00e8edb1ba604bc00d401d8016001434380532302007402c8055004605442038047007606d411281570fd20afc0fd829080b300743438053086a46040058005074a011c6b3822502ae0afc13d80c480a70014005914d09320c0c02381011ba640ac1128e11140e186429182bd04f207f40e581a50046104402a400b800a1a1c00580851dc2014c24d81bd045a00c2029c00b000a0c0c24c84290bfe014c01183a5010a384426b838b03020c22029c055004f2d04023400b80160014163801d86060012005c00506061a1c76d8005001619245da801d00aa008c1c585670c4202040ab401d8d0e10d40058ee11ce63b6c002814503c61fa42da83a5003a0a7413583a5176a1a1c172843702ae0e6422e8064803b0e94343812b004e2952005c6871db600140ac843503c616d400583a5226e014c01d801c80a744dc0c3839d05e60bc4038401d874a1a1c76d8159086a1fa414e87cf0732055c02c824c801701543438edb030e008c00290cb06d603742bf841d028a056414582e50c560afc4168859043e16941c5882b0692025c056800b219a0cbc1bf400b9356070433e85d90f8a1f1c3ad87311d7626647f3893e800b1a1c315800b003a460476d8053010601a417180a7030e0dac1c58a190172016c00240b9a19600b40d140a7801600740418069074a014c3438edb086a078c1728649176a036c1c585670c42003404080f502560c1a041c8f71d920374739406980d200740f186871db6015403f8053086a460405380b90732020c0a180ff089e2f6c5da40b98f9e295461c812a814f152402a8ee1073e0e5c42980718f9e295405183d880d3007402a807f00a61a1c21a81e32302029c0ad810f00d202e41cb807105c62862038c07106d902e63438435014e460461c4069803a01fc0298687086a192409590c700fe029c8c080b905c621f2029c6871db610d48c080231e2a3a3c89b826b065213d402a80a718a23b8400680ff0745007600e805300d23e9c20d8b49011e0a7a034c705003a1a1c034808502e604ac0d3845680d3007400581bf21ea2d22029c2e500ee014c011868700d202145ef8429025501a61718b490039014e1718457003b0b941c6401785ca03da005c0bd0d0e0b9400e80850c7a398c48d8bf500a6002c00b8eed018e0b8c1d28dab00d2058c486406980d201c41728ee30719031e343891b00163bb45fa8f031cc6021402a84ed0a9615b433985c50aa20a7c5b288fb04e1007617186870c92186c5da8ee11ce602f417280c7074a13b46058367001a007409780fd0652369450c80b8818f1a1c32486190c3e2ed417280550046031c08f843514320f54034411f921a0e32063c68705ca2f7c7428499049102f634380bd0376047c089849b086202142318e851dc2031c0b640bd826a0a1406e86870c92)) (q (ReplayFast.packedGroup 6 0x8e012814b1761002e214800b0d1600141868f93068a2f342f0400b8a460c340058d648033044c15a822f05b201f2009c01b0b3a03346604011860610ac7118c33078e01b4008400d8b3a2e92004c6790a4e0102003c009004a001c02d8001000a07a40158957147a0034345842f0166006451c80130a26271a00cd181000a00ac33c802512ae07a404584771482184c0b591830035004e0f18a3900fe015429385991d96152c086400d800a00ac51e8009004a255c23681e9000229140068a390046006a006c005005628f452285850156000433c81e9001226541d28a3b00e231d419887ab00da1f0451f908d0b561752004c007132a07a40318918800f00340038009000200144ca81e90056218c04586790026255c012848310c20d5c16e83a51cf600d451f8b47144628ec55a86150a6637c479490230d720ccc266852102e216bc04a4013800a00ac009846d1479004e0008007001a0014015867903d2022c51e801323020fe41d28477141228ec52085331e5200641988811147d004e0008007001a28f40c18005005619e40048e7b123203940098477010e290451f861302d6010c2bf8de8808710a418c8119140e26e40488e6c802701dc5ab400d8002003451c80050056149c0f48679000e022c8118a3b09ee28f4234801312ae02346a985130d761b044e387550f6e1ec41c085570692194c6b385690c61004e51c8005000200340158a3d08d2149c0f48679000e022c8118a3b09ee002418c868b004a077473d80130f621f544288557138e194c29680b10c6215fc1ef8a070e9a0fa42488b92802707a4045800500560c6436087250176004c05f400d800228e40038009063200140f4802b0116149c006855512ae1ec401286c10e4a39ec51e80bb017e11a4009c371035a1b5c520847b0979001e52280ab000200144ca80071cf600940f4802b0026255c076800d8a4e0e52003c0010cfa02ac4ca800701c20034009811b000a00ac20e8919120604e42c28a3c801b001c000800d123201fc0218994801b028405580691731001e4ca800702460acc1638b64800f02ac0508b59001a020451e83f3000d003648c80ab01422e640f1800c80870e94009c1e9011629147298a3a801b3dc48464009801a00240de8013091a07141084013800202040098043001a0024024806b0706125434580850c0228342d98dbd064a28f2042c00d001207740dc800509aa0ebc1d982d680d700340408009037600148ad8c5702f6242c503404983ba078c0028a39092a00ac48c89570a4e11bc41e8b9a80130034021868b00260204002889921ee0e247d98055032618dc02380b10e9a00245c88b53172e2e541f7811c801b010c0098081000200140f4802b0116012444c8a3d1712149c51c83a508ee28ec219800c80932d440f181dd1239010e02181dd03c601da021c68b0026020444c9157170a010c1fc82c51232133c51e8421147d010e0008013010222645048043186a0af45b24043800a00ac33c81e90116455c012807f12ae0e9423b8a3d1476290403585331e522e2c00c8331011228fa009c081132a39ec01280490d1602cc1fc80130086325c72c8bf519ed010e73d80b3003639ec0128c1f0086255a024ce7b03c6020405080ab010a33b41238049068e423467c4085815602846674081810239ec0a78407085e032c05080ab199e02847c580cd0035020600089950102021401ac1e9011600140158a3d08be11b45208957074a009451d89191be241f435c8a450eae10a401a8ea8810b020404280ab085e10a451e8919147e2dbc043c005005611dc2418a410262255a042c99509222e1c5cf914d038a32245b240838a66372a040ca390102001401584691479020651c8001000a12445d08527005501c62998f191c3e372a036c42b03c6045420c8f75230a16ec23b8d1a80d7163400d4069884a28f2032c8f9134207d40e6405fa20232d202ec05318a2093a02cc005085e1672029c2590035013600d889f213d011684d8c5c806b0d2401a404188de11443d887d51d6100d6144847b0695008e41b85270faa18e200dc9ed003627840028003004241542ce80930142341a010c0050055007604f85330d02075c174872f0e4e1cb4360875b0f5a37c41c98f5700ba137429285211e36140c307879302e21a5c2d7833a803725fc000801d03da00140eb801b01263da40c787b2803707b40028021006a0dec5058041011a006c01189508037077417c8021006a006c15e837b03da1a2c340890513da133c09b842113dd010600e89e8806b00740028025005627a4011c1ed0b26252a010c01d03da001414a8fdf004a0fe401589db0b26251a00ec01d1ed20ab414a89d907f2241200ec01d00420e9400081ed0d02205439589eb0e261f6402d837b041e01ac1fc89ef1ebe2762010c3a505f2063200ec005033a27d40f681d70002228c28f401b86f6051a00bce5903b2463a007c4530b7a0e2a001c1a70606006c00e82c50006003c18181e70d26342c0f883350c12103c5c740038606079c34980ef002e0074075801108ee18b41d280050056067c162801b08b60b6411782a505aa00d4010858d021207044bc800303b21daa001c1c10cf218242d28003132100863b5857f021225fa00ec491002d006e00b8491002e0c0c86b90f70c0d006617685b120e5) (ReplayFast.packedGroup 6 0x8c0178027003e015c0f982130041009e00080070d020a2c17e872f0d821cac386805b047e35dc13180270b0e017a011c2e7008e00dc67f8221059e015a004c303007600f421485f700161074004802309220a240ee800105ca00ac33c828b076e22dc3658a3d03d624941968136807b002416e80090076008c7b58d1d0d16121c43082e500360a2c01e804b00a203c4080803e80971a2c5038c45020e0f4201ec68b090e21847b58fb3153a311401e83d080770b1c011c0250013002403b8009063a30ac6168005063a00042628b4d00ce0b9c0158da9174e0b2460c85210a4e08747df86f90e7a1ebc60f8007008e0cb4138821f004611b41c183890d4a316201cc59d0b91002600d800901c20a2c01c8007003a1cac38682670afe02cc005800500fe460434582e7070a013a01cc0090072432c016800500fe0b9c2ce88a306d60b246848cd3193e0fac5e440398012052401c8bb10b7e070c019c00b22ae012a004c0630066006c002859903c600ec0329181085e0574151804d021e411c5c7800880cb0b9c164859d1146007c6848cd3193e2f241e5906d1c99018e00280b30b3a228c617820b1a0d00fe674803f14aa039c490403d851200f40b7403fa19636a45a68c17185a30ac5d38c1f007e3dfa00fc01f222a38743dd80631efe18ac39a82e71baa095a031c01f222a38743dd837d1ad10186296855880bf06442638a68801329540f2802b12be00240f5405785ce20ac6f9882080ab116c23b917d14c9013e31b80c0809b46040f183850545012e002859b1db50126171822f05b200c45244021839a0a2c02d8303000e022c064872f0d8237c44d08021004d0106217820a806b35bc0ac83bb2136094c25b84a901220a82010c04b0392167200ec2fb0d3e03ea00ac01500060074002822f036624ec4d588f90606013409281f900690076170801591f2070400381d50082171c0e68021002a3acc39687ad133e0e9440d881f003a2682020c1cd009207744d588f9000e070485c872d0f5a1cbc3ad86c10e561b4439382b103aa1a041748005103626b4020848305ba26441d28065134214cc7548f191be2020c0d7807b00c202dc2e585ab0616040c0994041838223e40038005135a07540d48041133d012649d89ab11f2001c01081051345010e117800c8083142c20b400d801a25da00ec01d010500d600d80e3055632f40058c1c801b011c00189d3001a00d40cd806311fd00d60cd8035004a250a01ac03500020024010400d8002010400d80210b0e00142e384fd1cf602840064041803600842e38035004a0dac0208057139a03a403f836e8083001401a801b0042161c2e385270b3a342201ac047060600d40ec804703c200c4020800b00a6010c62882d9049d010e16c82ca808300d42a48047006200d40b080030032011c0ec816517f225dc871801b0092143c1ac8e2f0b460c7c2208735206e324a01ac03500360104021804705c6274c16c89c113aa09bc4e2404985520a3c4e14043808e25dc34680b31cb23c0c5d98cf7041a3dfc39a8dd520160262020c0470006006c02382e312ee27044e9800113aa0a3c02c809c806b011c018c113006221ec22a8d491ade00d40948304806b0b6420a40318016383c22a82e10d31008e75f872f0e4a1b7c2368613078245f41f18f1c8033076400c80a1006a17a42fd802309a6077c0204019814200d42fd80190046071474884d31f1200c46e481df045a21e4765866b057900d600080191d22008c7c48161006a010c09689190d0206ac04583010e561c4c029823f014203bc1628927122230d479540439d223e24190801a806b02847c48e91038a008c01a85fb09a6077c2f4801b18b6010657d831a806b0584412812711f1006601184d303b20062011c4d31b924534748818700a612c4271802305a2179c050402389ca112c06a4019860602842828368801f13f4136400b8922008c012800f001610c42058019036e066200cc00f0016008c01284310806102c186839b092e00142ce801900e60e2c16e83a505c2335c578817702d20b0401a881d0659008e007830d00ee10ac8b7807e8033003c1358767094a0c341a1400f803201dc00c8e7b0036008c01c8e8f0ece3a4477681a11e920b9425280d1019e120c0ee82e10396013c0208cad16be0e0c007820880830b1c0c482bc8047006c00c818300460104021800102ca0a2c07082e105ca062c003802b043e1a7c395870d04ce39ec016858d00aa076c0244055978618bc5e34049809232743178c98809301e410d87dd0a2e3342021c0191cf60b94020801b0056010c5b28cc50b1a0cb2021c2e10af9010600c801b01c215fc1708007000215f4340810b05f9008e68e8019829e054402087671d2206840598023094a00645af88f700920b8c54d4019838604fc0a8802519420064057800505ad01062178059000a010400c8151114634346624019804a36ac1178019040101060208043014202446e785a28087054409f8043029e05445af82d900931074002842f1dc608da021c3e11e650106000814f02a20094091801b008601245af893b039a011c17190cb0056002402a80590082017a02ac01b00b20fda021c043009310bc050404380b205440a78b5f045e048c00d83f700be300c5a080a501b20df4020cc8100dd00d65b2891310f9))) (q (q (ReplayFast.packedGroup 4 0x439c45080370b3a008200cc0071ade028402d801b001215c401782230031001e050801f001600240f18155000e010c024803b16bd001e00080090036007c0058e4b004a0384003802f0d3e3304661872b098a1c340138261047e00ca00fc00902c210746288005004a01640f18a2100a601740ad80d705b20444258850f040e2d7c6df401d998633143178cbe8033026c6618c93194a2ee2004c01d001202848a680190bf6404c03b401980120074181800703b2453400c84f70516041c00f86f50e5a11f417d401f820e00541968216803b00240ec80a10606006c0128023051600241818007000a0284015867b00360bf439687ad0e5e1b7c8c08025003213dc0168001003a01fc04180e1074a01544ae401d8242006400f85ff020e0a2c00e872d0f5a13dc15c835b03ca200434080608063087c018403b843e0b5201bc21f056d00d610f8f7c801b08b4006402f80ea001a013c007008e01d410f8cc319262ee405480c3196900861eb8052801300840bf800880430c0c0028009003600841dd8e7b01660004003868105160bf439487b7005605340a98d6f080e0b9c011909b0c4e15fc44c845b22ce3c145c78a6e804739ec059814d005e00d400f40218012006c15f8001000e1a0414582fd0e561bcc01580471cf605340a0815300b6) (ReplayFast.packedGroup 2 0x1e004800700160014345842f004a0b1400180171c96058406982d68017001c0048d6f0a920014345842f004a0b140019165002e01145fa822310420032003c0090142001401280070016004c0208038800f001c6b78025000a0004050801b0012006416c80110092010c01880351cea2ecc106813d1fa2)) (q (ReplayFast.packedGroup 1 0x2400d889b028e000466182231772324c014900b0a2e1be439e8f7f196a0014015852704e2086c1c48c610ee20072005c001014200540a3800f1981) (ReplayFast.packedGroup 0 0x240038001125a002a000c003000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25061 : (runProg 6 (evenMask 217) (s25061,get4 s25061 0) p25061).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h18 h36 h84 h86 h88 h90 h94 h100 h104 h106 h112
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u82 := (R u94 (R u88 (R u86 Z1113 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s25061 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4100,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z964 u84 84),(R (R Z5569 u90 90) u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2215,(R Z7024 u70 70),Z2215,Z2215⟩,Z3118⟩,⟨⟨(R u65 Z233 65),(R (R Z4578 u36 36) u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1388,(R (R Z5781 u36 36) u100 100),Z1388,Z1388⟩,⟨(R u112 Z2388 112),(R (R Z7179 u18 18) u82 82),(R u112 Z2388 112),(R u112 Z2388 112)⟩,(R u63 Z3273 63)⟩,⟨⟨Z512,(R Z4966 u90 90),Z512,Z512⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z6230 u18 18) u82 82),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R Z2670 u36 36),(R (R (R Z7288 u18 18) u82 82) u118 118),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3542⟩,⟨⟨Z669,(R (R Z5226 u84 84) u90 90),Z669,Z669⟩,⟨(R Z1948 u40 40),(R Z6827 u118 118),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2966,Z7812,Z2966,Z2966⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4216 u36 36) u84 84) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1153 u24 24),(R Z5636 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2246,(R (R Z7044 u18 18) u82 82),Z2246,Z2246⟩,(R u127 Z3162 127)⟩,⟨⟨(R u15 Z317 15),Z4688,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1405,(R Z5818 u106 106),Z1405,Z1405⟩,⟨(R u49 Z2518 49),(R (R Z7215 u18 18) u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3324⟩,⟨⟨Z562,(R (R Z5012 u36 36) u100 100),Z562,Z562⟩,⟨(R Z1736 u36 36),(R Z6623 u118 118),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2755,Z7644,Z2755,Z2755⟩,Z3595⟩,⟨⟨(R Z719 u70 70),(R (R (R Z5269 u36 36) u84 84) u100 100),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z2015,(R Z6879 u118 118),Z2015,Z2015⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z7848 u118 118),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4394 u90 90) u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1236,(R (R Z5712 u36 36) u100 100),Z1236,Z1236⟩,⟨Z2328,Z7114,Z2328,Z2328⟩,Z3215⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4803 u36 36) u100 100),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1443 u90 90),(R (R Z6102 u18 18) u82 82),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u113 Z2540 113),(R (R Z7235 u18 18) u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3397⟩,⟨⟨Z599,(R (R Z5066 u84 84) u106 106),Z599,Z599⟩,⟨(R Z1813 u100 100),(R Z6715 u70 70),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z2841 127),(R Z7683 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3642⟩,⟨⟨(R u79 Z747 79),(R (R Z5433 u36 36) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2108,(R (R (R Z6912 u18 18) u70 70) u82 82),Z2108,Z2108⟩,(R u127 Z3062 127),Z3860⟩⟩,⟨⟨⟨Z152,(R Z4486 u106 106),Z152,Z152⟩,⟨(R (R Z1309 u18 18) u30 30),(R (R (R Z5761 u36 36) u100 100) u106 106),(R (R Z1309 u18 18) u30 30),(R (R Z1309 u18 18) u30 30)⟩,⟨Z2355,Z7159,Z2355,Z2355⟩,(R u127 Z3249 127)⟩,⟨⟨Z459,(R (R Z4866 u36 36) u100 100),Z459,Z459⟩,⟨(R u94 (R u86 Z1540 86) 94),(R (R Z6186 u18 18) u82 82),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u49 Z2610 49),(R (R Z7266 u18 18) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3458⟩,⟨⟨Z615,(R (R Z5151 u36 36) u100 100),Z615,Z615⟩,⟨Z1918,(R (R (R Z6749 u18 18) u82 82) u85 85),Z1918,Z1918⟩,⟨(R u104 Z2902 104),Z7759,(R u104 Z2902 104),(R u104 Z2902 104)⟩,Z3699⟩,⟨⟨(R u79 Z790 79),(R (R (R Z5532 u36 36) u90 90) u100 100),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2145,(R (R Z6980 u70 70) u118 118),Z2145,Z2145⟩,Z3099,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4142,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z969,(R (R Z5598 u36 36) u100 100),Z969,Z969⟩,⟨Z2223,(R (R Z7029 u70 70) u118 118),Z2223,Z2223⟩,Z3122⟩,⟨⟨Z256,(R (R Z4584 u36 36) u100 100),Z256,Z256⟩,⟨Z1393,(R (R Z5788 u36 36) u100 100),Z1393,Z1393⟩,⟨(R Z2399 u106 106),(R (R Z7184 u18 18) u82 82),(R Z2399 u106 106),(R Z2399 u106 106)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u15 Z524 15),(R (R Z4972 u90 90) u106 106),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6539,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2694 u100 100),(R (R (R Z7292 u18 18) u82 82) u118 118),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3561⟩,⟨⟨Z689,(R (R (R Z5237 u36 36) u84 84) u100 100),Z689,Z689⟩,⟨(R u104 Z1961 104),(R Z6846 u118 118),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2981,(R Z7817 u118 118),Z2981,Z2981⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4248 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1165 88),(R (R (R Z5665 u36 36) u100 100) u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u112 Z2274 112),(R (R Z7049 u18 18) u82 82),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3175⟩,⟨⟨(R u79 Z340 79),(R (R Z4741 u36 36) u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1409,(R Z5954 u70 70),Z1409,Z1409⟩,⟨(R u113 Z2527 113),(R (R Z7221 u18 18) u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3328⟩,⟨⟨Z580,(R (R Z5016 u36 36) u100 100),Z580,Z580⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z6667 u118 118),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R Z2776 u22 22),(R Z7650 u118 118),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3615⟩,⟨⟨(R u15 Z730 15),(R (R (R Z5274 u36 36) u84 84) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u112 (R u104 Z2065 104) 112),(R Z6891 u70 70),(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,(R u63 Z3023 63),Z3827⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4420 u90 90),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1259,Z5722,Z1259,Z1259⟩,⟨Z2338,Z7132,Z2338,Z2338⟩,(R Z3224 u118 118)⟩,⟨⟨(R u1 Z414 1),(R (R Z4828 u36 36) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1447,Z6131,Z1447,Z1447⟩,⟨(R u49 Z2544 49),(R (R Z7251 u18 18) u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3418⟩,⟨⟨Z603,(R Z5104 u90 90),Z603,Z603⟩,⟨Z1871,(R Z6728 u70 70),Z1871,Z1871⟩,⟨(R u127 Z2850 127),Z7736,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3651⟩,⟨⟨(R u79 Z752 79),(R (R Z5464 u36 36) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z2131 u106 106),(R (R (R Z6916 u18 18) u70 70) u82 82),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3073,Z3866⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4526 u106 106),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1341,(R (R Z5766 u36 36) u100 100),Z1341,Z1341⟩,⟨Z2365,Z7163,Z2365,Z2365⟩,(R u127 Z3254 127)⟩,⟨⟨Z478,(R Z4883 u106 106),Z478,Z478⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6202 u18 18) u82 82),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2624 113),(R (R (R Z7270 u18 18) u82 82) u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3465⟩,⟨⟨(R u15 Z621 15),(R (R Z5156 u36 36) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1923,(R (R Z6756 u18 18) u82 82),Z1923,Z1923⟩,⟨(R u49 Z2921 49),(R Z7764 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3716⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5542 u36 36) u90 90) u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2149,(R Z6996 u70 70),Z2149,Z2149⟩,Z3106,(R Z3982 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4168,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z990,(R (R Z5608 u36 36) u100 100),Z990,Z990⟩,⟨Z2235,(R (R Z7034 u70 70) u118 118),Z2235,Z2235⟩,(R u63 Z3126 63)⟩,⟨⟨(R Z271 u22 22),(R Z4593 u106 106),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1397,(R Z5797 u106 106),Z1397,Z1397⟩,⟨(R u112 (R u104 Z2491 104) 112),(R (R (R Z7189 u18 18) u82 82) u85 85),(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u79 Z543 79),(R (R Z4981 u36 36) u100 100),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6563 u118 118),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2698 u84 84) u100 100),Z7354,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,Z3574⟩,⟨⟨(R Z697 u30 30),(R (R (R Z5248 u36 36) u84 84) u100 100),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R Z2001 u40 40),Z6869,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2989,Z7837,Z2989,Z2989⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4370 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z5670 u36 36) u100 100),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R (R Z2292 u100 100) u106 106),Z7058,(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,Z3198⟩,⟨⟨(R u79 Z346 79),Z4765,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1413,Z5991,Z1413,Z1413⟩,⟨(R u113 Z2531 113),(R (R (R Z7225 u18 18) u82 82) u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3372⟩,⟨⟨Z587,(R Z5022 u106 106),Z587,Z587⟩,⟨Z1765,Z6685,Z1765,Z1765⟩,⟨(R u63 Z2811 63),Z7673,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3619⟩,⟨⟨(R u15 Z735 15),(R Z5282 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 (R Z2079 u100 100) 104),(R (R Z6899 u70 70) u118 118),(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,(R u63 Z3037 63),Z3831⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4430 u36 36) u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1283 u90 90),Z5752,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2342 u111 111),Z7136,(R Z2342 u111 111),(R Z2342 u111 111)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u65 Z437 65),(R (R Z4849 u36 36) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 Z1480 94),Z6151,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2569 113),(R (R (R Z7255 u18 18) u82 82) u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3434⟩,⟨⟨Z607,(R Z5114 u90 90),Z607,Z607⟩,⟨Z1892,Z6738,Z1892,Z1892⟩,⟨Z2870,Z7745,Z2870,Z2870⟩,Z3666⟩,⟨⟨(R u15 Z761 15),(R (R Z5470 u36 36) u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2137,(R Z6959 u70 70),Z2137,Z2137⟩,Z3087,Z3875⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4560 u36 36) u100 100),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1366,(R (R (R Z5771 u36 36) u100 100) u106 106),Z1366,Z1366⟩,⟨(R Z2369 u48 48),Z7167,(R Z2369 u48 48),(R Z2369 u48 48)⟩,(R u127 Z3261 127)⟩,⟨⟨Z486,Z4918,Z486,Z486⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6214 u18 18) u82 82),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2635 113),(R (R Z7280 u18 18) u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3506⟩,⟨⟨(R u79 Z646 79),Z5167,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1931,(R (R Z6761 u18 18) u82 82),Z1931,Z1931⟩,⟨(R u113 Z2946 113),(R Z7768 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3726⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5546 u36 36) u90 90) u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2153,(R Z7000 u70 70),Z2153,Z2153⟩,Z3110,(R (R Z4012 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4210 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1045 u22 22),(R (R Z5615 u36 36) u100 100),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2240 u111 111),(R (R (R Z7038 u18 18) u82 82) u85 85),(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R u127 Z3151 127)⟩,⟨⟨(R u15 Z302 15),(R Z4652 u106 106),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1401,Z5806,Z1401,Z1401⟩,⟨(R u112 (R u104 Z2498 104) 112),(R (R (R Z7198 u18 18) u82 82) u85 85),(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,Z3319⟩,⟨⟨(R u79 Z551 79),(R (R Z5002 u36 36) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1712,Z6591,Z1712,Z1712⟩,⟨(R u49 Z2719 49),(R Z7368 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3579⟩,⟨⟨(R u94 Z709 94),(R Z5260 u84 84),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u104 Z2007 104),Z6875,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R Z3012 u106 106),Z7841,(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4382 u36 36) u90 90) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R Z5708 u36 36) u100 100),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2318,Z7108,Z2318,Z2318⟩,(R Z3203 u30 30)⟩,⟨⟨(R Z374 u24 24),(R (R (R Z4774 u36 36) u84 84) u100 100),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1430,(R (R (R Z6035 u18 18) u70 70) u82 82),Z1430,Z1430⟩,⟨(R u113 Z2535 113),(R (R Z7230 u18 18) u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3392⟩,⟨⟨Z591,(R (R Z5059 u84 84) u90 90),Z591,Z591⟩,⟨(R Z1788 u36 36),Z6697,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 Z2826 63),Z7678,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3635⟩,⟨⟨(R u79 Z742 79),(R (R Z5296 u84 84) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2087,(R (R (R Z6905 u18 18) u70 70) u82 82),Z2087,Z2087⟩,(R u127 Z3051 127),Z3848⟩⟩,⟨⟨⟨Z139,Z4452,Z139,Z139⟩,⟨Z1291,(R (R Z5756 u36 36) u100 100),Z1291,Z1291⟩,⟨(R Z2347 u111 111),Z7148,(R Z2347 u111 111),(R Z2347 u111 111)⟩,(R u63 Z3242 63)⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4861 u36 36) u100 100) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 (R u86 Z1528 86) 94),(R (R Z6170 u18 18) u82 82),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨Z2594,(R (R Z7261 u18 18) u82 82),Z2594,Z2594⟩,Z3451⟩,⟨⟨Z611,(R Z5141 u106 106),Z611,Z611⟩,⟨Z1899,Z6745,Z1899,Z1899⟩,⟨(R (R Z2884 u24 24) u40 40),Z7755,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3682⟩,⟨⟨(R u79 Z785 79),(R (R (R Z5511 u36 36) u90 90) u100 100),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2141,(R Z6976 u70 70),Z2141,Z2141⟩,Z3094,Z3880⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z4564 u36 36) u100 100) u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1375,(R (R Z5776 u36 36) u100 100),Z1375,Z1375⟩,⟨(R u112 Z2377 112),(R (R (R Z7173 u18 18) u82 82) u85 85),(R u112 Z2377 112),(R u112 Z2377 112)⟩,(R u63 Z3266 63)⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R (R (R Z4927 u36 36) u84 84) u100 100),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1606,(R (R Z6222 u18 18) u82 82),Z1606,Z1606⟩,⟨Z2656,(R (R Z7284 u18 18) u82 82),Z2656,Z2656⟩,Z3524⟩,⟨⟨(R u79 Z657 79),(R Z5214 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1941,Z6820,Z1941,Z1941⟩,⟨(R u113 Z2955 113),Z7804,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3738⟩,⟨⟨Z941,(R (R Z5552 u90 90) u106 106),Z941,Z941⟩,⟨Z2189,(R (R Z7014 u70 70) u118 118),Z2189,Z2189⟩,Z3114,Z4080⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4116,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z965 u84 84),(R (R Z5571 u90 90) u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2217,(R Z7026 u70 70),Z2217,Z2217⟩,Z3119⟩,⟨⟨(R u65 Z238 65),(R (R Z4579 u36 36) u100 100),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1389,(R (R Z5782 u36 36) u100 100),Z1389,Z1389⟩,⟨(R u112 Z2389 112),(R (R Z7180 u18 18) u82 82),(R u112 Z2389 112),(R u112 Z2389 112)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u15 Z513 15),(R Z4968 u90 90),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R (R Z6231 u18 18) u82 82),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R Z2671 u36 36),(R (R Z7289 u18 18) u82 82),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3553⟩,⟨⟨Z671,(R (R (R Z5228 u84 84) u90 90) u106 106),Z671,Z671⟩,⟨(R u104 Z1951 104),Z6842,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2969,(R Z7813 u118 118),Z2969,Z2969⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4230 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1154 u24 24),(R (R Z5653 u36 36) u100 100),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2252,(R (R Z7045 u18 18) u82 82),Z2252,Z2252⟩,(R u127 Z3164 127)⟩,⟨⟨(R u15 Z320 15),Z4732,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1406,Z5823,Z1406,Z1406⟩,⟨(R u49 Z2524 49),(R (R Z7217 u18 18) u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3325⟩,⟨⟨Z565,(R (R Z5013 u36 36) u100 100),Z565,Z565⟩,⟨Z1737,Z6655,Z1737,Z1737⟩,⟨Z2761,Z7646,Z2761,Z2761⟩,Z3596⟩,⟨⟨(R u15 Z726 15),(R (R (R (R Z5270 u36 36) u84 84) u100 100) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z2029 u111 111),Z6880,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z7849 u118 118),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4396 u90 90) u106 106),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1248,(R (R Z5714 u36 36) u100 100),Z1248,Z1248⟩,⟨Z2329,Z7117,Z2329,Z2329⟩,(R u94 Z3216 94)⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R (R Z4816 u36 36) u90 90) u100 100),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z6103 u18 18) u82 82),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2541,(R (R (R Z7236 u18 18) u82 82) u118 118),Z2541,Z2541⟩,Z3399⟩,⟨⟨Z600,(R (R Z5092 u36 36) u100 100),Z600,Z600⟩,⟨(R Z1814 u100 100),(R Z6719 u70 70),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2846 127),Z7684,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3644⟩,⟨⟨(R u79 Z748 79),Z5441,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2109,(R (R (R Z6913 u18 18) u70 70) u82 82),Z2109,Z2109⟩,(R u127 Z3063 127),Z3861⟩⟩,⟨⟨⟨Z158,(R (R Z4513 u36 36) u100 100),Z158,Z158⟩,⟨(R (R Z1310 u18 18) u30 30),(R (R Z5762 u36 36) u100 100),(R (R Z1310 u18 18) u30 30),(R (R Z1310 u18 18) u30 30)⟩,⟨Z2356,Z7160,Z2356,Z2356⟩,(R u127 Z3250 127)⟩,⟨⟨Z471,(R (R Z4867 u36 36) u100 100),Z471,Z471⟩,⟨(R u94 (R u86 Z1541 86) 94),(R (R Z6194 u18 18) u82 82),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u113 Z2621 113),(R (R Z7267 u18 18) u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3460⟩,⟨⟨Z616,(R (R Z5152 u36 36) u100 100),Z616,Z616⟩,⟨Z1919,(R (R Z6751 u18 18) u82 82),Z1919,Z1919⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z7761 u118 118),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3703⟩,⟨⟨(R u112 (R u79 Z791 79) 112),(R Z5533 u90 90),(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨Z2146,(R Z6981 u70 70),Z2146,Z2146⟩,Z3100,(R (R Z3934 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4150 u36 36) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z978,Z5599,Z978,Z978⟩,⟨Z2224,(R Z7030 u70 70),Z2224,Z2224⟩,Z3123⟩,⟨⟨Z258,(R (R Z4585 u36 36) u100 100),Z258,Z258⟩,⟨Z1394,(R Z5789 u106 106),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7185 u18 18) u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 (R u112 Z3296 112) 127)⟩,⟨⟨(R u15 Z529 15),(R Z4976 u90 90),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6547,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2695 u84 84),Z7333,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3563⟩,⟨⟨(R Z694 u30 30),(R Z5238 u84 84),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R (R Z1975 u70 70) u118 118),Z6847,(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨Z2982,Z7833,Z2982,Z2982⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4250 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1174,(R (R Z5666 u36 36) u100 100),Z1174,Z1174⟩,⟨(R u112 Z2275 112),(R (R Z7050 u18 18) u82 82),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3177⟩,⟨⟨(R u79 Z341 79),Z4742,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1410,Z5959,Z1410,Z1410⟩,⟨(R u113 Z2528 113),(R (R Z7222 u18 18) u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3352⟩,⟨⟨Z581,(R (R Z5018 u36 36) u100 100),Z581,Z581⟩,⟨(R Z1761 u100 100),Z6675,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2778 u22 22),Z7651,(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3616⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5275 u36 36) u84 84) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u112 (R u104 Z2070 104) 112),(R Z6893 u70 70),(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,(R u63 Z3024 63),Z3828⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4422,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1260,Z5723,Z1260,Z1260⟩,⟨Z2339,Z7133,Z2339,Z2339⟩,(R u63 Z3233 63)⟩,⟨⟨(R u1 Z415 1),(R Z4831 u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1470 u30 30),Z6135,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2546 49),(R (R Z7252 u18 18) u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3420⟩,⟨⟨Z604,(R (R (R Z5105 u36 36) u90 90) u100 100),Z604,Z604⟩,⟨Z1873,(R (R Z6729 u70 70) u118 118),Z1873,Z1873⟩,⟨(R u127 Z2852 127),Z7742,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3661⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R Z5465 u36 36) u100 100),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R Z2133 u106 106),(R Z6920 u70 70),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3079,Z3868⟩⟩,⟨⟨⟨Z172,(R (R Z4554 u36 36) u100 100),Z172,Z172⟩,⟨Z1343,(R (R Z5767 u36 36) u100 100),Z1343,Z1343⟩,⟨Z2366,Z7164,Z2366,Z2366⟩,(R u127 Z3256 127)⟩,⟨⟨Z481,Z4910,Z481,Z481⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6203 u18 18) u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2632 113),(R (R Z7271 u18 18) u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3498⟩,⟨⟨(R u15 Z622 15),Z5159,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1924,(R (R Z6758 u18 18) u82 82),Z1924,Z1924⟩,⟨(R u49 Z2932 49),Z7765,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3718⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5543 u36 36) u90 90) u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2150,(R Z6997 u70 70),Z2150,Z2150⟩,Z3107,(R Z3994 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4198 u84 84) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z991 u18 18) u24 24),(R (R (R Z5610 u36 36) u100 100) u106 106),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨(R Z2236 u111 111),(R Z7035 u70 70),(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u63 Z3127 63)⟩,⟨⟨(R Z272 u22 22),(R Z4596 u106 106),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1398,(R Z5799 u106 106),Z1398,Z1398⟩,⟨(R u112 (R u104 Z2494 104) 112),(R (R (R Z7190 u18 18) u82 82) u85 85),(R u112 (R u104 Z2494 104) 112),(R u112 (R u104 Z2494 104) 112)⟩,(R u127 (R u112 Z3300 112) 127)⟩,⟨⟨(R u79 Z544 79),(R Z4984 u106 106),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6579,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2699 u84 84) u100 100),Z7356,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,Z3575⟩,⟨⟨(R u94 Z703 94),(R (R Z5251 u84 84) u106 106),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R Z2002 u40 40),Z6870,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2990,(R Z7838 u118 118),Z2990,Z2990⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4372 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z5671 u36 36) u100 100),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2295,Z7062,Z2295,Z2295⟩,(R Z3199 u30 30)⟩,⟨⟨Z349,(R (R Z4770 u84 84) u90 90),Z349,Z349⟩,⟨Z1414,Z6007,Z1414,Z1414⟩,⟨(R u113 Z2532 113),(R (R Z7226 u18 18) u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3373⟩,⟨⟨Z588,Z5024,Z588,Z588⟩,⟨Z1782,Z6691,Z1782,Z1782⟩,⟨(R u63 Z2814 63),Z7674,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3620⟩,⟨⟨(R u15 Z737 15),(R Z5283 u84 84),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2083,(R (R (R Z6901 u18 18) u70 70) u82 82),Z2083,Z2083⟩,(R u127 Z3045 127),Z3832⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4432 u36 36) u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1285 u90 90),(R (R Z5753 u36 36) u100 100),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2343 u111 111),Z7141,(R Z2343 u111 111),(R Z2343 u111 111)⟩,(R u63 Z3238 63)⟩,⟨⟨(R u65 Z440 65),Z4850,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 Z1483 94),Z6155,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2570 113),(R (R Z7256 u18 18) u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3436⟩,⟨⟨Z608,(R (R Z5117 u36 36) u100 100),Z608,Z608⟩,⟨Z1893,Z6742,Z1893,Z1893⟩,⟨(R Z2881 u24 24),(R Z7746 u118 118),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3668⟩,⟨⟨(R u15 Z763 15),(R (R Z5471 u36 36) u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2138,(R Z6972 u70 70),Z2138,Z2138⟩,Z3091,Z3876⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R (R (R Z4561 u36 36) u100 100) u106 106),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1369,(R (R (R Z5772 u36 36) u100 100) u106 106),Z1369,Z1369⟩,⟨(R Z2370 u48 48),(R Z7168 u118 118),(R Z2370 u48 48),(R Z2370 u48 48)⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨Z496,(R (R Z4923 u84 84) u90 90),Z496,Z496⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6215 u18 18) u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2636 113),(R (R (R Z7281 u18 18) u82 82) u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3510⟩,⟨⟨(R u79 Z647 79),(R Z5175 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1932,(R (R (R Z6762 u18 18) u82 82) u118 118),Z1932,Z1932⟩,⟨(R u113 Z2947 113),Z7782,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3732⟩,⟨⟨Z917,(R (R (R Z5548 u36 36) u90 90) u100 100),Z917,Z917⟩,⟨Z2154,(R Z7011 u70 70),Z2154,Z2154⟩,Z3111,(R Z4056 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4213 u36 36) u84 84) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1046 u22 22),(R (R Z5616 u36 36) u100 100),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2241 u111 111),(R (R Z7040 u18 18) u82 82),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u127 Z3152 127)⟩,⟨⟨(R u15 Z305 15),(R Z4668 u106 106),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1402,Z5815,Z1402,Z1402⟩,⟨(R u112 (R Z2503 u111 111) 112),(R (R (R Z7199 u18 18) u82 82) u85 85),(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,Z3320⟩,⟨⟨(R u79 Z555 79),Z5003,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1729,(R Z6595 u118 118),Z1729,Z1729⟩,⟨(R u113 Z2738 113),Z7387,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3589⟩,⟨⟨Z710,(R (R Z5261 u84 84) u106 106),Z710,Z710⟩,⟨(R u104 Z2009 104),(R Z6876 u118 118),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z3013 u90 90),(R Z7842 u118 118),(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z3811⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(R (R (R Z4384 u36 36) u90 90) u100 100),(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z5709 u36 36) u100 100),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2319,Z7110,Z2319,Z2319⟩,Z3209⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4775 u84 84),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1439,(R Z6062 u70 70),Z1439,Z1439⟩,⟨(R u113 Z2536 113),(R (R Z7232 u18 18) u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3393⟩,⟨⟨Z593,(R (R (R Z5063 u36 36) u84 84) u100 100),Z593,Z593⟩,⟨(R Z1789 u36 36),(R Z6703 u118 118),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2834 127),Z7679,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3637⟩,⟨⟨(R u79 Z743 79),(R (R Z5297 u84 84) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2104,(R (R (R Z6907 u18 18) u70 70) u82 82),Z2104,Z2104⟩,(R u127 Z3056 127),Z3849⟩⟩,⟨⟨⟨Z141,Z4458,Z141,Z141⟩,⟨Z1292,(R (R Z5758 u36 36) u100 100),Z1292,Z1292⟩,⟨Z2348,(R Z7150 u118 118),Z2348,Z2348⟩,(R u63 Z3244 63)⟩,⟨⟨(R u65 Z449 65),(R (R Z4862 u36 36) u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u94 Z1529 94),(R (R (R Z6174 u18 18) u82 82) u85 85),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2595 49),(R (R Z7262 u18 18) u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3452⟩,⟨⟨Z612,(R (R Z5148 u36 36) u100 100),Z612,Z612⟩,⟨Z1906,(R Z6746 u118 118),Z1906,Z1906⟩,⟨(R (R Z2885 u24 24) u40 40),Z7756,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3686⟩,⟨⟨(R u79 Z786 79),(R Z5512 u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2142,(R Z6977 u70 70),Z2142,Z2142⟩,Z3095,Z3881⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4568 u36 36) u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1376,(R (R Z5777 u36 36) u100 100),Z1376,Z1376⟩,⟨(R u112 Z2378 112),(R (R Z7175 u18 18) u82 82),(R u112 Z2378 112),(R u112 Z2378 112)⟩,(R u63 Z3268 63)⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4928 u84 84),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R (R Z6225 u18 18) u82 82) u118 118),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨Z2660,(R (R (R Z7285 u18 18) u82 82) u118 118),Z2660,Z2660⟩,Z3525⟩,⟨⟨(R u79 Z658 79),(R (R Z5222 u84 84) u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1942,Z6824,Z1942,Z1942⟩,⟨(R u113 Z2956 113),Z7808,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3739⟩,⟨⟨Z960,(R Z5558 u90 90),Z960,Z960⟩,⟨Z2191,(R Z7015 u70 70),Z2191,Z2191⟩,Z3115,(R (R Z4082 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4134 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z966 u84 84),(R (R Z5588 u36 36) u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2218,(R Z7027 u70 70),Z2218,Z2218⟩,Z3120⟩,⟨⟨(R (R Z244 u70 70) u85 85),(R (R Z4580 u36 36) u100 100),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1390,(R (R Z5786 u36 36) u100 100),Z1390,Z1390⟩,⟨(R u112 Z2390 112),(R (R Z7182 u18 18) u82 82),(R u112 Z2390 112),(R u112 Z2390 112)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4969 u36 36) u90 90) u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R Z6443 u118 118),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨Z2678,(R (R (R Z7290 u18 18) u82 82) u118 118),Z2678,Z2678⟩,Z3559⟩,⟨⟨Z676,(R (R Z5234 u84 84) u90 90),Z676,Z676⟩,⟨(R u104 Z1952 104),Z6843,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z2977,Z7814,Z2977,Z2977⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4232 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1161 88),(R (R Z5663 u36 36) u100 100),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2258,(R (R Z7047 u18 18) u82 82),Z2258,Z2258⟩,(R u127 Z3165 127)⟩,⟨⟨(R u79 Z328 79),Z4733,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1407,Z5827,Z1407,Z1407⟩,⟨(R u113 Z2525 113),(R (R Z7218 u18 18) u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3326⟩,⟨⟨Z567,(R (R (R Z5014 u36 36) u100 100) u106 106),Z567,Z567⟩,⟨Z1757,Z6659,Z1757,Z1757⟩,⟨Z2764,Z7647,Z2764,Z2764⟩,Z3613⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5271 u36 36) u84 84) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u112 (R u104 Z2058 104) 112),Z6882,(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,⟨Z3018,Z7850,Z3018,Z3018⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4398 u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1251,(R (R Z5715 u36 36) u100 100),Z1251,Z1251⟩,⟨Z2330,Z7129,Z2330,Z2330⟩,(R u94 Z3219 94)⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4817 u90 90),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R Z1445 u84 84),Z6107,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u49 Z2542 49),(R (R Z7237 u18 18) u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3412⟩,⟨⟨Z601,Z5099,Z601,Z601⟩,⟨(R Z1815 u100 100),(R Z6721 u70 70),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2847 127),(R Z7685 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3647⟩,⟨⟨(R u79 Z749 79),(R (R Z5444 u36 36) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2128,(R (R (R Z6914 u18 18) u70 70) u82 82),Z2128,Z2128⟩,Z3068,Z3863⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4514 u36 36) u100 100),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1311 u30 30),(R (R Z5763 u36 36) u100 100),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2357,(R Z7161 u118 118),Z2357,Z2357⟩,(R u127 Z3252 127)⟩,⟨⟨Z472,Z4875,Z472,Z472⟩,⟨(R u94 (R u86 Z1546 86) 94),(R (R Z6195 u18 18) u82 82),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u113 Z2622 113),(R (R Z7268 u18 18) u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3462⟩,⟨⟨Z617,(R (R Z5154 u36 36) u100 100),Z617,Z617⟩,⟨Z1920,(R (R Z6752 u18 18) u82 82),Z1920,Z1920⟩,⟨(R u104 (R u88 Z2905 88) 104),Z7762,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3704⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R (R Z5535 u90 90) u106 106),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z2147,(R Z6993 u70 70),Z2147,Z2147⟩,Z3101,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4151 u36 36) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z979,(R Z5601 u106 106),Z979,Z979⟩,⟨Z2229,(R Z7031 u70 70),Z2229,Z2229⟩,Z3124⟩,⟨⟨Z262,(R (R Z4587 u36 36) u100 100),Z262,Z262⟩,⟨Z1395,Z5791,Z1395,Z1395⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z7186 u18 18) u82 82) u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u15 Z531 15),(R Z4977 u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6551,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2696 u84 84) u100 100),Z7338,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,Z3566⟩,⟨⟨(R Z695 u30 30),(R (R Z5240 u84 84) u106 106),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1977,Z6855,Z1977,Z1977⟩,⟨Z2984,(R Z7835 u118 118),Z2984,Z2984⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4316 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1181 u85 85),(R (R Z5667 u36 36) u100 100),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2278,(R (R (R Z7051 u18 18) u82 82) u118 118),Z2278,Z2278⟩,Z3182⟩,⟨⟨(R u79 Z343 79),Z4757,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1411,(R (R Z5962 u18 18) u82 82),Z1411,Z1411⟩,⟨(R u113 Z2529 113),(R (R Z7223 u18 18) u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3357⟩,⟨⟨Z585,(R (R Z5019 u36 36) u100 100),Z585,Z585⟩,⟨(R (R Z1762 u100 100) u106 106),Z6679,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2806,Z7663,Z2806,Z2806⟩,Z3617⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5276 u36 36) u84 84) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u112 (R u104 Z2071 104) 112),(R Z6895 u70 70),(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,(R u63 Z3025 63),Z3829⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4426,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1274,Z5724,Z1274,Z1274⟩,⟨Z2340,Z7134,Z2340,Z2340⟩,(R u63 Z3234 63)⟩,⟨⟨(R u1 Z426 1),(R (R Z4839 u36 36) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1471 u30 30),Z6139,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2547 49),(R (R Z7253 u18 18) u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3432⟩,⟨⟨Z605,(R (R Z5108 u90 90) u106 106),Z605,Z605⟩,⟨Z1874,(R (R Z6731 u18 18) u82 82),Z1874,Z1874⟩,⟨Z2855,Z7743,Z2855,Z2855⟩,Z3663⟩,⟨⟨(R u15 Z759 15),(R (R (R Z5466 u36 36) u100 100) u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2134 u106 106),(R Z6929 u70 70),(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3085,Z3873⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4556 u36 36) u100 100),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1362,(R (R (R Z5768 u36 36) u100 100) u106 106),Z1362,Z1362⟩,⟨Z2367,(R Z7165 u118 118),Z2367,Z2367⟩,(R u127 Z3257 127)⟩,⟨⟨Z483,(R (R Z4911 u36 36) u100 100),Z483,Z483⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6210 u18 18) u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2633 113),(R (R Z7278 u18 18) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3500⟩,⟨⟨(R u15 Z634 15),Z5160,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1929,(R (R Z6759 u18 18) u82 82),Z1929,Z1929⟩,⟨(R u113 Z2940 113),(R Z7766 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3719⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R (R Z5544 u36 36) u90 90) u100 100) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2151,(R Z6998 u70 70),Z2151,Z2151⟩,Z3108,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4200 u84 84) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z995 u24 24),(R (R Z5612 u36 36) u100 100),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z2237 u111 111),(R (R Z7036 u70 70) u118 118),(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u63 Z3128 63)⟩,⟨⟨(R Z273 u22 22),Z4600,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1399,(R Z5800 u106 106),Z1399,Z1399⟩,⟨(R u112 (R u104 Z2495 104) 112),(R (R (R Z7193 u18 18) u82 82) u85 85),(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,Z3317⟩,⟨⟨(R u79 Z545 79),Z4989,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6583,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2706 49),Z7357,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3577⟩,⟨⟨Z704,(R (R (R Z5258 u36 36) u84 84) u100 100),Z704,Z704⟩,⟨(R u104 Z2004 104),(R Z6872 u118 118),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2992,Z7839,Z2992,Z2992⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4374 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1217 88),(R Z5673 u106 106),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2300,Z7063,Z2300,Z2300⟩,(R Z3200 u30 30)⟩,⟨⟨Z353,(R Z4771 u84 84),Z353,Z353⟩,⟨Z1426,Z6013,Z1426,Z1426⟩,⟨(R u113 Z2533 113),(R (R Z7228 u18 18) u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3378⟩,⟨⟨Z589,Z5027,Z589,Z589⟩,⟨(R Z1786 u36 36),(R Z6694 u118 118),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u63 Z2815 63),(R Z7676 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3632⟩,⟨⟨(R u15 Z738 15),(R Z5284 u84 84),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z2084,(R (R (R (R Z6902 u18 18) u70 70) u82 82) u85 85),Z2084,Z2084⟩,(R u127 Z3049 127),Z3842⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4436,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1286 u90 90),(R (R (R Z5754 u36 36) u100 100) u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2344 u111 111),Z7146,(R Z2344 u111 111),(R Z2344 u111 111)⟩,(R u63 Z3239 63)⟩,⟨⟨(R u65 Z441 65),(R (R Z4859 u36 36) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1492,Z6159,Z1492,Z1492⟩,⟨(R u113 Z2575 113),(R (R Z7257 u18 18) u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3437⟩,⟨⟨Z609,(R (R Z5128 u36 36) u100 100),Z609,Z609⟩,⟨Z1894,Z6743,Z1894,Z1894⟩,⟨(R (R Z2882 u24 24) u40 40),Z7747,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3672⟩,⟨⟨(R u15 Z764 15),(R (R Z5472 u36 36) u100 100),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2139,(R Z6973 u70 70),Z2139,Z2139⟩,Z3092,Z3878⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R (R (R Z4562 u36 36) u100 100) u106 106),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z1370,(R (R (R Z5773 u36 36) u100 100) u106 106),Z1370,Z1370⟩,⟨Z2373,Z7169,Z2373,Z2373⟩,Z3264⟩,⟨⟨(R Z506 u90 90),(R Z4924 u84 84),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6218 u18 18) u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2645,(R (R Z7282 u18 18) u82 82),Z2645,Z2645⟩,Z3512⟩,⟨⟨(R u79 Z648 79),Z5186,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1933,(R (R Z6763 u18 18) u82 82),Z1933,Z1933⟩,⟨(R u113 Z2952 113),Z7790,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3733⟩,⟨⟨Z922,(R (R (R Z5549 u36 36) u90 90) u100 100),Z922,Z922⟩,⟨Z2155,(R Z7012 u70 70),Z2155,Z2155⟩,Z3112,(R Z4068 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4214 u36 36) u84 84) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1048 u22 22),(R Z5618 u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2242,(R (R Z7041 u18 18) u82 82),Z2242,Z2242⟩,(R u127 Z3153 127)⟩,⟨⟨(R u15 Z308 15),(R Z4672 u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1403,Z5816,Z1403,Z1403⟩,⟨(R u49 Z2509 49),(R (R (R (R Z7200 u18 18) u82 82) u85 85) u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3321⟩,⟨⟨(R u79 Z556 79),(R Z5005 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1734 u36 36),Z6611,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2743 113),Z7391,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3591⟩,⟨⟨(R u94 Z713 94),(R Z5266 u84 84),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u104 Z2010 104),Z6877,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z7844 u118 118),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,Z3813⟩⟩,⟨⟨⟨Z88,(R Z4388 u90 90),Z88,Z88⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R (R Z5710 u36 36) u100 100) u106 106),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2326,Z7112,Z2326,Z2326⟩,(R u94 Z3210 94)⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4777 u84 84) u106 106),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z6086 u70 70),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u113 Z2537 113),(R (R Z7233 u18 18) u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3394⟩,⟨⟨Z594,(R Z5064 u84 84),Z594,Z594⟩,⟨Z1791,(R Z6713 u70 70),Z1791,Z1791⟩,⟨(R u127 Z2837 127),(R Z7680 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3639⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5421 u36 36) u90 90) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2105,(R (R (R Z6909 u18 18) u70 70) u82 82),Z2105,Z2105⟩,(R u127 Z3057 127),Z3854⟩⟩,⟨⟨⟨Z146,Z4466,Z146,Z146⟩,⟨Z1298,(R (R Z5759 u36 36) u100 100),Z1298,Z1298⟩,⟨Z2353,Z7151,Z2353,Z2353⟩,(R u63 Z3247 63)⟩,⟨⟨(R u65 Z450 65),(R (R Z4863 u36 36) u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u94 (R u86 Z1534 86) 94),(R (R (R Z6175 u18 18) u82 82) u85 85),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u49 Z2597 49),(R (R (R Z7263 u18 18) u82 82) u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3455⟩,⟨⟨Z613,(R (R Z5149 u36 36) u100 100),Z613,Z613⟩,⟨Z1912,Z6747,Z1912,Z1912⟩,⟨(R u104 Z2891 104),(R Z7757 u118 118),(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3688⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R (R Z5514 u90 90) u106 106),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z2143,(R Z6978 u70 70),Z2143,Z2143⟩,Z3096,Z3882⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4572 u36 36) u100 100),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1381,(R (R Z5778 u36 36) u100 100),Z1381,Z1381⟩,⟨Z2382,(R (R Z7176 u18 18) u82 82),Z2382,Z2382⟩,(R u63 Z3269 63)⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z4930 u84 84) u106 106),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R (R Z6226 u18 18) u82 82) u118 118),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨Z2665,(R (R Z7286 u18 18) u82 82),Z2665,Z2665⟩,Z3536⟩,⟨⟨(R u79 Z659 79),(R (R Z5223 u84 84) u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1943,Z6825,Z1943,Z1943⟩,⟨(R u113 Z2958 113),(R Z7810 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3741⟩,⟨⟨Z961,(R (R Z5559 u90 90) u106 106),Z961,Z961⟩,⟨Z2212,(R Z7022 u70 70),Z2212,Z2212⟩,Z3116,(R (R Z4084 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4138,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z967 u84 84),Z5589,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2219,(R Z7028 u70 70),Z2219,Z2219⟩,Z3121⟩,⟨⟨Z249,(R (R Z4582 u36 36) u100 100),Z249,Z249⟩,⟨Z1392,(R (R Z5787 u36 36) u100 100),Z1392,Z1392⟩,⟨Z2394,(R (R Z7183 u18 18) u82 82),Z2394,Z2394⟩,(R u127 (R u112 Z3293 112) 127)⟩,⟨⟨(R u15 Z519 15),(R Z4970 u90 90),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1659,Z6490,Z1659,Z1659⟩,⟨Z2684,(R (R Z7291 u18 18) u82 82),Z2684,Z2684⟩,Z3560⟩,⟨⟨Z682,(R Z5236 u84 84),Z682,Z682⟩,⟨Z1955,Z6844,Z1955,Z1955⟩,⟨Z2978,(R Z7815 u118 118),Z2978,Z2978⟩,Z3765⟩⟩,⟨⟨⟨Z35,(R Z4246 u84 84),Z35,Z35⟩,⟨(R u88 Z1162 88),(R (R Z5664 u36 36) u100 100),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R Z2268 u36 36) u48 48),(R (R Z7048 u18 18) u82 82),(R (R Z2268 u36 36) u48 48),(R (R Z2268 u36 36) u48 48)⟩,(R u127 Z3166 127)⟩,⟨⟨(R u79 Z331 79),Z4740,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1408,Z5872,Z1408,Z1408⟩,⟨(R u113 Z2526 113),(R (R Z7219 u18 18) u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3327⟩,⟨⟨Z579,(R (R Z5015 u36 36) u100 100),Z579,Z579⟩,⟨(R (R Z1759 u100 100) u106 106),Z6663,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨Z2767,Z7648,Z2767,Z2767⟩,Z3614⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5272 u36 36) u84 84) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u112 (R u104 Z2064 104) 112),(R (R (R Z6884 u18 18) u70 70) u82 82),(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,(R u63 Z3019 63),Z3826⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4418 u90 90),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1254,(R (R Z5716 u36 36) u100 100),Z1254,Z1254⟩,⟨Z2331,Z7131,Z2331,Z2331⟩,(R u94 Z3222 94)⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z4819 u90 90) u106 106),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R (R Z1446 u84 84) u90 90),Z6122,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u49 Z2543 49),(R (R Z7249 u18 18) u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3413⟩,⟨⟨Z602,(R Z5102 u90 90),Z602,Z602⟩,⟨Z1817,(R Z6727 u70 70),Z1817,Z1817⟩,⟨(R u127 Z2849 127),Z7686,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3649⟩,⟨⟨(R u79 Z751 79),(R (R Z5454 u36 36) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2130 u106 106),(R (R (R (R Z6915 u18 18) u70 70) u82 82) u118 118),(R Z2130 u106 106),(R Z2130 u106 106)⟩,Z3071,Z3864⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4516 u36 36) u100 100),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z1314 u18 18) u30 30),(R (R Z5765 u36 36) u100 100),(R (R Z1314 u18 18) u30 30),(R (R Z1314 u18 18) u30 30)⟩,⟨Z2358,Z7162,Z2358,Z2358⟩,(R u127 Z3253 127)⟩,⟨⟨Z475,Z4878,Z475,Z475⟩,⟨(R u94 (R Z1549 u90 90) 94),(R (R Z6198 u18 18) u82 82),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u113 Z2623 113),(R (R Z7269 u18 18) u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3464⟩,⟨⟨Z618,(R (R Z5155 u36 36) u100 100),Z618,Z618⟩,⟨Z1922,(R (R Z6754 u18 18) u82 82),Z1922,Z1922⟩,⟨(R u49 Z2920 49),Z7763,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3706⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R Z5540 u90 90),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z2148,(R Z6995 u70 70),Z2148,Z2148⟩,Z3105,Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4152 u36 36) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z980,Z5606,Z980,Z980⟩,⟨Z2231,(R (R Z7032 u70 70) u118 118),Z2231,Z2231⟩,(R u63 Z3125 63)⟩,⟨⟨(R Z270 u22 22),(R (R Z4588 u36 36) u100 100),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1396,(R Z5796 u106 106),Z1396,Z1396⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7187 u18 18) u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 (R u112 Z3298 112) 127)⟩,⟨⟨(R u79 Z539 79),Z4980,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6555,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2697 u84 84) u100 100),Z7340,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,Z3572⟩,⟨⟨(R Z696 u30 30),(R Z5245 u84 84),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1989,Z6862,Z1989,Z1989⟩,⟨Z2986,Z7836,Z2986,Z2986⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4330 u36 36) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z5669 u36 36) u100 100),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u112 Z2287 112),(R (R Z7052 u18 18) u82 82),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3194⟩,⟨⟨(R u79 Z344 79),(R (R Z4758 u36 36) u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1412,Z5990,Z1412,Z1412⟩,⟨(R u113 Z2530 113),(R (R Z7224 u18 18) u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3359⟩,⟨⟨Z586,(R (R Z5020 u36 36) u100 100),Z586,Z586⟩,⟨(R Z1763 u106 106),(R Z6683 u118 118),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u63 Z2808 63),(R Z7665 u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3618⟩,⟨⟨(R u15 Z734 15),(R Z5279 u84 84),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u112 (R u104 Z2076 104) 112),(R Z6896 u70 70),(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,(R u63 Z3030 63),Z3830⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4428,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1282 u90 90),(R Z5736 u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2341,(R Z7135 u118 118),Z2341,Z2341⟩,(R u63 Z3235 63)⟩,⟨⟨(R u65 Z434 65),(R Z4842 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 Z1479 94),Z6147,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2549 49),(R (R Z7254 u18 18) u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3433⟩,⟨⟨Z606,(R Z5112 u90 90),Z606,Z606⟩,⟨Z1875,(R Z6733 u85 85),Z1875,Z1875⟩,⟨Z2859,Z7744,Z2859,Z2859⟩,Z3665⟩,⟨⟨(R u15 Z760 15),(R (R Z5467 u36 36) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2135,(R (R Z6943 u70 70) u85 85),Z2135,Z2135⟩,Z3086,Z3874⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4558 u36 36) u100 100),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1364,(R (R (R Z5769 u36 36) u100 100) u106 106),Z1364,Z1364⟩,⟨Z2368,Z7166,Z2368,Z2368⟩,(R u127 Z3259 127)⟩,⟨⟨Z484,Z4912,Z484,Z484⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6211 u18 18) u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2634 113),(R (R Z7279 u18 18) u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3505⟩,⟨⟨(R u79 Z645 79),Z5166,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1930,(R (R Z6760 u18 18) u82 82),Z1930,Z1930⟩,⟨(R u113 Z2943 113),Z7767,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3722⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5545 u36 36) u90 90) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2152,(R (R Z6999 u70 70) u118 118),Z2152,Z2152⟩,Z3109,(R (R Z4010 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4204 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z996 u18 18) u24 24),(R (R Z5614 u36 36) u100 100),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R Z2238 u111 111),(R (R Z7037 u18 18) u82 82),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R u63 Z3140 63)⟩,⟨⟨Z300,Z4604,Z300,Z300⟩,⟨Z1400,(R Z5801 u106 106),Z1400,Z1400⟩,⟨(R u112 (R u104 Z2497 104) 112),(R (R (R Z7197 u18 18) u82 82) u85 85),(R u112 (R u104 Z2497 104) 112),(R u112 (R u104 Z2497 104) 112)⟩,Z3318⟩,⟨⟨(R u79 Z550 79),(R (R Z4992 u36 36) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6587,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2707 49),Z7361,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3578⟩,⟨⟨(R u94 Z707 94),(R Z5259 u84 84),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u104 Z2006 104),Z6873,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z3002,(R Z7840 u118 118),Z3002,Z3002⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4378 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5688 u106 106),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2314,Z7067,Z2314,Z2314⟩,(R Z3201 u30 30)⟩,⟨⟨Z354,(R Z4773 u84 84),Z354,Z354⟩,⟨Z1427,(R (R (R Z6034 u18 18) u70 70) u82 82),Z1427,Z1427⟩,⟨(R u113 Z2534 113),(R (R Z7229 u18 18) u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3380⟩,⟨⟨Z590,(R Z5039 u106 106),Z590,Z590⟩,⟨(R Z1787 u36 36),(R Z6695 u118 118),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u63 Z2820 63),Z7677,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3633⟩,⟨⟨(R u15 Z741 15),(R (R Z5292 u84 84) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2086,(R (R (R Z6904 u18 18) u70 70) u82 82),Z2086,Z2086⟩,(R u127 Z3050 127),Z3847⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4442 u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1287,(R (R Z5755 u36 36) u100 100),Z1287,Z1287⟩,⟨(R Z2345 u111 111),Z7147,(R Z2345 u111 111),(R Z2345 u111 111)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u65 Z446 65),(R (R Z4860 u36 36) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1499 u85 85),(R Z6163 u118 118),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R Z7260 u18 18) u82 82),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3439⟩,⟨⟨Z610,(R (R Z5138 u36 36) u100 100),Z610,Z610⟩,⟨Z1896,Z6744,Z1896,Z1896⟩,⟨(R (R Z2883 u24 24) u40 40),Z7754,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3680⟩,⟨⟨(R u15 Z766 15),(R Z5510 u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2140,(R Z6974 u70 70),Z2140,Z2140⟩,Z3093,Z3879⟩⟩,⟨⟨⟨(R (R Z193 u84 84) u100 100),(R (R (R Z4563 u36 36) u100 100) u106 106),(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨Z1371,(R (R Z5774 u36 36) u100 100),Z1371,Z1371⟩,⟨(R u112 Z2376 112),Z7171,(R u112 Z2376 112),(R u112 Z2376 112)⟩,(R u63 Z3265 63)⟩,⟨⟨(R Z507 u106 106),(R Z4926 u84 84),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6219 u18 18) u82 82),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2647,(R (R Z7283 u18 18) u82 82),Z2647,Z2647⟩,Z3517⟩,⟨⟨(R u79 Z656 79),(R (R (R Z5212 u36 36) u84 84) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1934,Z6819,Z1934,Z1934⟩,⟨(R u113 Z2953 113),Z7793,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3735⟩,⟨⟨Z940,(R (R (R Z5550 u36 36) u90 90) u100 100),Z940,Z940⟩,⟨Z2156,(R Z7013 u70 70),Z2156,Z2156⟩,Z3113,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4215 u36 36) u84 84) u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1129,Z5623,Z1129,Z1129⟩,⟨Z2245,(R (R Z7043 u18 18) u82 82),Z2245,Z2245⟩,(R u127 Z3154 127)⟩,⟨⟨(R u15 Z309 15),Z4676,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1404,(R Z5817 u106 106),Z1404,Z1404⟩,⟨(R u49 Z2511 49),(R (R (R Z7201 u18 18) u82 82) u85 85),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3323⟩,⟨⟨(R u79 Z557 79),Z5010,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1735 u36 36),Z6615,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z7476 u85 85),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,Z3593⟩,⟨⟨(R u94 Z716 94),(R (R (R Z5268 u36 36) u84 84) u100 100),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u104 Z2013 104),Z6878,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R (R Z3015 u90 90) u106 106),Z7845,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,Z3814⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4390 u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1235,(R (R Z5711 u36 36) u100 100),Z1235,Z1235⟩,⟨Z2327,Z7113,Z2327,Z2327⟩,(R u94 Z3213 94)⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4782 u84 84),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z6094 u70 70) u118 118),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u113 Z2538 113),(R (R Z7234 u18 18) u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3395⟩,⟨⟨Z595,(R Z5065 u84 84),Z595,Z595⟩,⟨(R Z1812 u100 100),(R (R (R Z6714 u18 18) u70 70) u82 82),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u127 Z2840 127),Z7681,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3641⟩,⟨⟨(R u79 Z745 79),(R Z5423 u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2107,(R (R (R Z6911 u18 18) u70 70) u82 82),Z2107,Z2107⟩,(R u127 Z3061 127),Z3858⟩⟩,⟨⟨⟨Z149,(R (R Z4476 u36 36) u100 100),Z149,Z149⟩,⟨Z1304,(R (R Z5760 u36 36) u100 100),Z1304,Z1304⟩,⟨Z2354,Z7158,Z2354,Z2354⟩,(R u127 Z3248 127)⟩,⟨⟨(R u65 Z452 65),(R (R Z4865 u36 36) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u94 (R u86 Z1535 86) 94),(R (R Z6182 u18 18) u82 82),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u49 Z2598 49),(R (R Z7264 u18 18) u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3456⟩,⟨⟨Z614,(R (R (R Z5150 u36 36) u100 100) u106 106),Z614,Z614⟩,⟨Z1913,(R (R Z6748 u18 18) u82 82),Z1913,Z1913⟩,⟨(R u104 (R u88 Z2895 88) 104),Z7758,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3697⟩,⟨⟨(R u79 Z789 79),(R Z5519 u90 90),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2144,(R Z6979 u70 70),Z2144,Z2144⟩,Z3097,Z3885⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4577 u36 36) u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1382,(R (R Z5780 u36 36) u100 100),Z1382,Z1382⟩,⟨Z2384,(R (R Z7178 u18 18) u82 82),Z2384,Z2384⟩,(R u63 Z3271 63)⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R (R Z4956 u36 36) u100 100),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨(R Z1629 u30 30),(R (R (R Z6227 u18 18) u82 82) u118 118),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R Z2668 u36 36),(R (R Z7287 u18 18) u82 82),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3540⟩,⟨⟨(R u79 Z660 79),(R (R (R (R Z5225 u36 36) u84 84) u90 90) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1944,Z6826,Z1944,Z1944⟩,⟨Z2965,Z7811,Z2965,Z2965⟩,Z3742⟩,⟨⟨Z963,(R (R Z5567 u90 90) u106 106),Z963,Z963⟩,⟨Z2214,(R Z7023 u70 70),Z2214,Z2214⟩,Z3117,Z4098⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25061 ok25061)
