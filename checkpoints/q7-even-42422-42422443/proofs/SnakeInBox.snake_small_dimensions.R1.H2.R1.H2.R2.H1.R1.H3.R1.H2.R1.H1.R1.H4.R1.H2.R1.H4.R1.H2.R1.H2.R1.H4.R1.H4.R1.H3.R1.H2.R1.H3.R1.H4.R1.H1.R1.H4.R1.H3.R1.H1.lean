import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1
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
private def s36737 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539291) (lf 891820483057057830) (lf 57349)) (node (lf 1826959) (lf 105563585773596) (lf 1826959) (lf 1826959)) (node (lf 16040714443) (lf 1004400582834143244) (lf 16040714443) (lf 16040714443)) (node (lf 7986896983) (lf 81367618715656) (lf 7986896983) (lf 7986896983))) (node (node (lf 24740152582155) (lf 878304191582781456) (lf 7305757427780161077298) (lf 24740152582155)) (node (lf 1974447) (lf 16643981356) (lf 1974447) (lf 1974447)) (node (lf 136354006221000) (lf 105015306240038) (lf 136354006221000) (lf 136354006221000)) (node (lf 139105067245789) (lf 990900775847247880) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1220629) (lf 8855121781696298680336) (lf 129749620686904) (lf 1220629)) (node (lf 9224227824150619963546) (lf 113262180548666) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852597349) (lf 6979838008) (lf 7852597349) (lf 7852597349)) (node (lf 3260675) (lf 891789696731381772) (lf 3260675) (lf 3260675))) (node (node (lf 14698111123) (lf 100065759117336) (lf 8707809067571555745862) (lf 14698111123)) (node (lf 98531217821735768159698950) (lf 119861129461846) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449960527) (lf 122610043666506) (lf 7449960527) (lf 7449960527)) (node (lf 3440943) (lf 882786895388934164) (lf 3440943) (lf 3440943)))) (node (node (node (lf 872488965) (lf 3260777) (lf 1062970465587003430) (lf 872488965)) (node (lf 319523) (lf 138548935098396) (lf 319523) (lf 319523)) (node (lf 47834460741651) (lf 118760074739724) (lf 47834460741651) (lf 47834460741651)) (node (lf 66528306077753) (lf 801734195516096520) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1140973579) (lf 13087506460) (lf 9002920932959310135346) (lf 1140973579)) (node (lf 16308920467) (lf 1116988373153251374) (lf 16308920467) (lf 16308920467)) (node (lf 138003542139091) (lf 12818645030) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445872513900345000124) (lf 134154915053576) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1237015) (lf 7084387473004291375120) (lf 9002902924058358759484) (lf 1237015)) (node (lf 12685107357) (lf 927847081992372288) (lf 12685107357) (lf 12685107357)) (node (lf 66528037642343) (lf 118760075132988) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326221) (lf 7305793435686459179020) (lf 3326221) (lf 3326221))) (node (node (lf 85837127663781805736280084) (lf 109961363914776) (lf 1098989367538286666) (lf 85837127663781805736280084)) (node (lf 40136939708425) (lf 122610311200831) (lf 40136939708425) (lf 40136939708425)) (node (lf 70926084186217) (lf 1062964968028889170) (lf 70926084186217) (lf 70926084186217)) (node (lf 3326265) (lf 972885281584218132) (lf 3326265) (lf 3326265)))) (node (node (node (lf 108861718642823) (lf 3539313) (lf 1062942977796014122) (lf 108861718642823)) (node (lf 32438747488267) (lf 900822184887795756) (lf 32438747488267) (lf 32438747488267)) (node (lf 51132995625029) (lf 765693306889125908) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389615675) (lf 118759201587208) (lf 8389615675) (lf 8389615675))) (node (node (lf 1187857) (lf 837769590745808950) (lf 103361072824376) (lf 1187857)) (node (lf 93696104730989123407855638) (lf 8855301946572114755638) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1567320846287716380) (lf 105014769811498) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 2105583) (lf 666609717644263436) (lf 2105583) (lf 2105583))) (node (node (lf 14429905047) (lf 1116971880478834704) (lf 9003074060844199149628) (lf 14429905047)) (node (lf 1581121) (lf 9298276011418640646208) (lf 1581121) (lf 1581121)) (node (lf 7449960523) (lf 1004413780731969604) (lf 7449960523) (lf 7449960523)) (node (lf 3473689) (lf 990910674673303564) (lf 3473689) (lf 3473689))) (node (node (lf 6936696433977169445004) (lf 138548666662936) (lf 134154915053672) (lf 6936696433977169445004)) (node (lf 14698537163) (lf 12818251784) (lf 14698537163) (lf 14698537163)) (node (lf 7718199347) (lf 120953259155548) (lf 7718199347) (lf 7718199347)) (node (lf 3195205) (lf 118757188763668) (lf 3195205) (lf 3195205)))) (node (node (node (lf 5033271307) (lf 3391869) (lf 118758665158698) (lf 5033271307)) (node (lf 59927477723149) (lf 13422362668) (lf 59927477723149) (lf 59927477723149)) (node (lf 119311441748119) (lf 945837291984273428) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727732084845) (lf 891816085010481160) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1812111379) (lf 688195) (lf 118760812396600) (lf 1812111379)) (node (lf 67624059232299) (lf 9298140897932261146678) (lf 67624059232299) (lf 67624059232299)) (node (lf 876645) (lf 1098983324385181746) (lf 876645) (lf 876645)) (node (lf 8658067521) (lf 6567806579146423091212) (lf 8658067521) (lf 8658067521))) (node (node (lf 118757524684948) (lf 9297861658262689251352) (lf 945863680867319876) (lf 118757524684948)) (node (lf 1728707) (lf 1117005965339295822) (lf 1728707) (lf 1728707)) (node (lf 62129722662957) (lf 909835982755938374) (lf 62129722662957) (lf 62129722662957)) (node (lf 3211559) (lf 990873288056291348) (lf 3211559) (lf 3211559))) (node (node (lf 516111) (lf 7084369465202851627036) (lf 516111) (lf 516111)) (node (lf 1810629) (lf 12818645000) (lf 1810629) (lf 1810629)) (node (lf 68727329300565) (lf 765688905285599240) (lf 68727329300565) (lf 68727329300565)) (node (lf 3342667) (lf 103358120001574) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 548869) (lf 3342685) (lf 107759119400998) (lf 548869)) (node (lf 2214830097) (lf 900805693018800156) (lf 2214830097) (lf 2214830097)) (node (lf 16040714383) (lf 860290892316508172) (lf 16040714383) (lf 16040714383)) (node (lf 16712130775) (lf 909808493555515400) (lf 16712130775) (lf 16712130775))) (node (node (lf 24740957921293) (lf 13087408144) (lf 9002857882564526833714) (lf 24740957921293)) (node (lf 131954281660560) (lf 7084369475098456277038) (lf 131954281660560) (lf 131954281660560)) (node (lf 1117012018962432152) (lf 105015977410598) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 141304224719085) (lf 118760812396552) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 46731190509573) (lf 7379400270195359711248) (lf 7453367414664683094076) (lf 46731190509573)) (node (lf 35738222026781) (lf 1135009369000935482) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852564549) (lf 129749620613176) (lf 7852564549) (lf 7852564549)) (node (lf 3326211) (lf 990868890009927692) (lf 3326211) (lf 3326211))) (node (node (lf 8043618171440365453450) (lf 8043618169236979400728) (lf 1062968272603676742) (lf 8043618171440365453450)) (node (lf 127007083520135) (lf 131956025983066) (lf 127007083520135) (lf 127007083520135)) (node (lf 16175194347) (lf 122609103339594) (lf 16175194347) (lf 16175194347)) (node (lf 3162419) (lf 990873288056438804) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4630618117) (lf 3195245) (lf 1099008059235991590) (lf 4630618117)) (node (lf 56628540203047) (lf 819750793317302316) (lf 56628540203047) (lf 56628540203047)) (node (lf 63227757748243) (lf 1004423672578670604) (lf 63227757748243) (lf 63227757748243)) (node (lf 136905775554777) (lf 891806189405683720) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 5301723147) (lf 107214866432044) (lf 118759202029618) (lf 5301723147)) (node (lf 16443220147) (lf 136351119769646) (lf 16443220147) (lf 16443220147)) (node (lf 9224371956933029675210) (lf 134153237332006) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056891) (lf 129749620686856) (lf 1056891) (lf 1056891))) (node (node (lf 5838675991) (lf 9297996761853464100880) (lf 945859282820808764) (lf 5838675991)) (node (lf 16980123837) (lf 12885590080) (lf 16980123837) (lf 16980123837)) (node (lf 66528037642313) (lf 103361072848956) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457297) (lf 8117450174931155845132) (lf 3457297) (lf 3457297))) (node (node (lf 86322065875085) (lf 927825091759816728) (lf 1062968273408983122) (lf 86322065875085)) (node (lf 13490512069) (lf 122604941836296) (lf 13490512069) (lf 13490512069)) (node (lf 1657395039200723052) (lf 120960776134748) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3473723) (lf 9002893894868871446548) (lf 3473723) (lf 3473723)))) (node (node (node (lf 40133315338245) (lf 3309941) (lf 972880885014036522) (lf 40133315338245)) (node (lf 102816082649227) (lf 1116994970222805036) (lf 102816082649227) (lf 102816082649227)) (node (lf 46734814781461) (lf 105013293023252) (lf 46734814781461) (lf 46734814781461)) (node (lf 8255135803) (lf 1098976173398310920) (lf 8255135803) (lf 8255135803))) (node (node (lf 10035172900632860393480) (lf 1080971125167358006) (lf 909834881834975288) (lf 10035172900632860393480)) (node (lf 1107989974220161174) (lf 9150485880549023481910) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14832853149) (lf 97860763189298) (lf 14832853149) (lf 14832853149)) (node (lf 2056431) (lf 801717702841647116) (lf 2056431) (lf 2056431))) (node (node (lf 31337759301641) (lf 136349106503696) (lf 8117459212916736180292) (lf 31337759301641)) (node (lf 11806492703664705601568) (lf 13422461000) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16846266603) (lf 118760409915460) (lf 16846266603) (lf 16846266603)) (node (lf 3391773) (lf 990868890815528972) (lf 3391773) (lf 3391773))) (node (node (lf 8117414155484147122316) (lf 837755296490553372) (lf 9003074078436385194076) (lf 8117414155484147122316)) (node (lf 14698504331) (lf 107758515421192) (lf 14698504331) (lf 14698504331)) (node (lf 16443662515) (lf 1099000919389798492) (lf 16443662515) (lf 16443662515)) (node (lf 3342661) (lf 9003001981259928535060) (lf 3342661) (lf 3342661)))) (node (node (node (lf 5033517067) (lf 3506557) (lf 1062942977796407338) (lf 5033517067)) (node (lf 1351139265865949196) (lf 13825065004) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 118211661586583) (lf 122610043224084) (lf 118211661586583) (lf 118211661586583)) (node (lf 70926889492573) (lf 990895278289027080) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 3422773267) (lf 14631329882) (lf 118761349333048) (lf 3422773267)) (node (lf 94902964506261946789871642) (lf 9150666024534118629430) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 942187) (lf 107764957872184) (lf 942187) (lf 942187)) (node (lf 17249050873) (lf 765688909446594572) (lf 17249050873) (lf 17249050873))) (node (node (lf 1946378259) (lf 900803493190008856) (lf 118760409989188) (lf 1946378259)) (node (lf 11953940559313576148996) (lf 136353267253326) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13429788193594314407980) (lf 118760544133190) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3326247) (lf 765693304271880212) (lf 3326247) (lf 3326247))) (node (node (lf 1319063) (lf 8855256896282189807644) (lf 1319063) (lf 1319063)) (node (lf 1810573) (lf 129749620613128) (lf 1810573) (lf 1810573)) (node (lf 13724918087124272316500) (lf 882782497342062600) (lf 13724918087124272316500) (lf 13724918087124272316500)) (node (lf 3539279) (lf 120952453529638) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195235) (lf 990900775847247910) (lf 77978150488493595035746308)) (node (lf 4362346513) (lf 981870486714220572) (lf 4362346513) (lf 4362346513)) (node (lf 1695889) (lf 1004410478438940684) (lf 1695889) (lf 1695889)) (node (lf 16577781975) (lf 81370839941128) (lf 16577781975) (lf 16577781975))) (node (node (lf 9887652997286160605194) (lf 107212853051420) (lf 972885283597484082) (lf 9887652997286160605194)) (node (lf 11289920815357227327522) (lf 7084387489496965791790) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 51133398278171) (lf 108864469516326) (lf 51133398278171) (lf 51133398278171)) (node (lf 141304224653501) (lf 1098989367538040840) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10182981044251920580612) (lf 79170474704912) (lf 882808888037507132) (lf 10182981044251920580612)) (node (lf 68723570860061) (lf 136351925076026) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047274567) (lf 882810542942093372) (lf 7047274567) (lf 7047274567)) (node (lf 3260681) (lf 7231970430594467725324) (lf 3260681) (lf 3260681))) (node (node (lf 18143888187405) (lf 7379562404179991855128) (lf 1062958370959196230) (lf 18143888187405)) (node (lf 127008023044231) (lf 136355548954736) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040943823) (lf 1099000918181838922) (lf 16040943823) (lf 16040943823)) (node (lf 3309875) (lf 7231970434992514236436) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1543577607) (lf 3211631) (lf 7305712387385840779306) (lf 1543577607)) (node (lf 10847144912193109418018) (lf 864791188308672556) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 133605361377491) (lf 1062926485121916940) (lf 133605361377491) (lf 133605361377491)) (node (lf 1153058410315284696) (lf 990885382684229640) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 9731956871) (lf 1597484) (lf 1098976173398753330) (lf 9731956871)) (node (lf 1548437) (lf 7379535399074901999670) (lf 1548437) (lf 1548437)) (node (lf 9224371956382669815962) (lf 122606955462698) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007727) (lf 666609714423037964) (lf 1007727) (lf 1007727))) (node (node (lf 10268893331) (lf 9150449830861283524624) (lf 118759873118268) (lf 10268893331)) (node (lf 532543) (lf 117660629778496) (lf 532543) (lf 532543)) (node (lf 13282196222757368004680) (lf 1062954528037240892) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3195157) (lf 7748524300655548481548) (lf 3195157) (lf 3195157))) (node (node (lf 88521223348365) (lf 1080947480969510936) (lf 9003002015344788996178) (lf 88521223348365)) (node (lf 118760746303684) (lf 12818104328) (lf 118760746303684) (lf 118760746303684)) (node (lf 1974509) (lf 14496366687) (lf 1974509) (lf 1974509)) (node (lf 3375425) (lf 8707754996888236507156) (lf 3375425) (lf 3375425)))) (node (node (node (lf 79791760533807327459983364) (lf 3408249) (lf 7305793452179133595690) (lf 79791760533807327459983364)) (node (lf 102266259726474) (lf 981890277923356716) (lf 102266259726474) (lf 102266259726474)) (node (lf 64327672045589) (lf 1004406080929234964) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980598971) (lf 111055640920072) (lf 16980598971) (lf 16980598971))) (node (node (lf 1224996691971768328) (lf 12885450816) (lf 107759119401016) (lf 1224996691971768328)) (node (lf 66524279136281) (lf 9150512902146787754038) (lf 66524279136281) (lf 66524279136281)) (node (lf 1826911) (lf 882803389875388466) (lf 1826911) (lf 1826911)) (node (lf 2023647) (lf 891789696731234316) (lf 2023647) (lf 2023647))) (node (node (lf 10330320810210796666888) (lf 9298275985030361579536) (lf 7748542345840383574084) (lf 10330320810210796666888)) (node (lf 1153027620231151776) (lf 117661166649416) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16846250187) (lf 107764958167108) (lf 16846250187) (lf 16846250187)) (node (lf 3522845) (lf 1098955282677825548) (lf 3522845) (lf 3522845))) (node (node (lf 270351) (lf 10469343260) (lf 270351) (lf 270351)) (node (lf 1663173) (lf 122609103093768) (lf 1663173) (lf 1663173)) (node (lf 16846315699) (lf 134153237332072) (lf 16846315699) (lf 16846315699)) (node (lf 3293511) (lf 846770192460890150) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13624254603) (lf 3408255) (lf 882803388063350834) (lf 13624254603)) (node (lf 11142328850567594852366) (lf 136347495596076) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8191327264458147414166) (lf 81370840555540) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68726792364093) (lf 891820483057057800) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10403094675) (lf 16644595832) (lf 1098993765584617528) (lf 10403094675)) (node (lf 103916399583387) (lf 864793388674187322) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925351) (lf 122609103093816) (lf 1925351) (lf 1925351)) (node (lf 17249018049) (lf 7231925394598193938444) (lf 17249018049) (lf 17249018049))) (node (node (lf 3959644179) (lf 6715398552731947221016) (lf 8707854102468317904964) (lf 3959644179)) (node (lf 1630279) (lf 1117012562409111636) (lf 1630279) (lf 1630279)) (node (lf 16980484331) (lf 122608834904134) (lf 16980484331) (lf 16980484331)) (node (lf 3326251) (lf 8117333085738890510356) (lf 3326251) (lf 3326251))) (node (node (lf 1269911) (lf 7379535384781250838556) (lf 1269911) (lf 1269911)) (node (lf 15906611341) (lf 860268902083624972) (lf 15906611341) (lf 15906611341)) (node (lf 16712114419) (lf 118756651139080) (lf 16712114419) (lf 16712114419)) (node (lf 3408215) (lf 882808885621522470) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1204363) (lf 3342691) (lf 1098993765584617510) (lf 1204363)) (node (lf 10805780625) (lf 117658213859356) (lf 10805780625) (lf 10805780625)) (node (lf 131955221397648) (lf 1004413776973873164) (lf 131955221397648) (lf 131955221397648)) (node (lf 2039929) (lf 3758407688) (lf 2039929) (lf 2039929))) (node (node (lf 10537246859) (lf 900827138327379996) (lf 9002893911361545863218) (lf 10537246859)) (node (lf 12282388627) (lf 900815588623450158) (lf 12282388627) (lf 12282388627)) (node (lf 67626072629275) (lf 122609640030246) (lf 67626072629275) (lf 67626072629275)) (node (lf 139104664395965) (lf 1098993765584617480) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10268876947) (lf 7379517363785671557136) (lf 7748524327043827548220) (lf 10268876947)) (node (lf 68723570745373) (lf 109964048269376) (lf 68723570745373) (lf 68723570745373)) (node (lf 6912794663) (lf 1004413780195098684) (lf 6912794663) (lf 6912794663)) (node (lf 3195149) (lf 8117414146134136815628) (lf 3195149) (lf 3195149))) (node (node (lf 51131384569877) (lf 8855301930079440338968) (lf 9002956974950468698186) (lf 51131384569877)) (node (lf 8486466154191170060422) (lf 122605479125012) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040714415) (lf 1004423677276291154) (lf 16040714415) (lf 16040714415)) (node (lf 3522871) (lf 9002857866071852417044) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4764917767) (lf 3441009) (lf 909820588183715882) (lf 4764917767)) (node (lf 32438747504683) (lf 12214255660) (lf 32438747504683) (lf 32438747504683)) (node (lf 981902380672499858) (lf 1099000914021089292) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2056315) (lf 846774590507466760) (lf 2056315) (lf 2056315))) (node (node (lf 11745222791) (lf 900827139535339566) (lf 909830483788398648) (lf 11745222791)) (node (lf 31339772796967) (lf 9297996782744185028662) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718605853) (lf 945860936517435434) (lf 68725718605853) (lf 68725718605853)) (node (lf 909407) (lf 7453151215494289850380) (lf 909407) (lf 909407))) (node (node (lf 12282159251) (lf 9150485859658302554128) (lf 8707854098070271393852) (lf 12282159251)) (node (lf 1581247) (lf 136352327729216) (lf 1581247) (lf 1581247)) (node (lf 7449976939) (lf 1099000917242314812) (lf 7449976939) (lf 7449976939)) (node (lf 3326229) (lf 9002920912068589207564) (lf 3326229) (lf 3326229))) (node (node (lf 103914386137229) (lf 119856968712216) (lf 120960775422044) (lf 103914386137229)) (node (lf 12175256455500754599946) (lf 105015306240008) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7852679251) (lf 129757339123820) (lf 7852679251) (lf 7852679251)) (node (lf 3506497) (lf 8117513229723985657876) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9740205143287027277828) (lf 3539321) (lf 8707746001783609655338) (lf 9740205143287027277828)) (node (lf 1053944579064422538) (lf 1135012667535654956) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 12618104422856248672278) (lf 891794096455729172) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846250171) (lf 6979780616) (lf 16846250171) (lf 16846250171))) (node (node (lf 1187981) (lf 13825065027) (lf 990900775847247928) (lf 1187981)) (node (lf 1405189058262908952) (lf 1116992771199762486) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1827035) (lf 105015306682418) (lf 1827035) (lf 1827035)) (node (lf 9445859000902036996286) (lf 990868890009780236) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 119307817394325) (lf 702645110390882328) (lf 8707773037675025088580) (lf 119307817394325)) (node (lf 680003) (lf 138551887888456) (lf 680003) (lf 680003)) (node (lf 1941613) (lf 1062972120760156228) (lf 1941613) (lf 1941613)) (node (lf 3473695) (lf 846758097832951828) (lf 3473695) (lf 3473695))) (node (node (lf 221199) (lf 7600842270470639566876) (lf 221199) (lf 221199)) (node (lf 14832722117) (lf 14496292872) (lf 14832722117) (lf 14832722117)) (node (lf 68727597867123) (lf 1099008059235991647) (lf 68727597867123) (lf 68727597867123)) (node (lf 3195211) (lf 97860293378086) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13624500363) (lf 3539327) (lf 97863514652722) (lf 13624500363)) (node (lf 16040452239) (lf 1135024762163740716) (lf 16040452239) (lf 16040452239)) (node (lf 136903762043081) (lf 1062972117538930708) (lf 136903762043081) (lf 136903762043081)) (node (lf 114852675792889672121417788) (lf 107759119400968) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12013756563) (lf 6715299469142098378768) (lf 134154915053624) (lf 12013756563)) (node (lf 138001260044443) (lf 9298023806540972556346) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925315) (lf 14497079352) (lf 1925315) (lf 1925315)) (node (lf 3187075) (lf 8707664920497642422284) (lf 3187075) (lf 3187075))) (node (node (lf 10537361547) (lf 9150368770466037219352) (lf 9003074065242245660740) (lf 10537361547)) (node (lf 98531217821735768226848834) (lf 16912449620) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7584211051) (lf 945866978798223434) (lf 7584211051) (lf 7584211051)) (node (lf 3457325) (lf 8117369114535909539860) (lf 3457325) (lf 3457325))) (node (node (lf 1237135) (lf 9150422815860589019164) (lf 1237135) (lf 1237135)) (node (lf 43435743043599) (lf 76972189597708) (lf 43435743043599) (lf 43435743043599)) (node (lf 2023543) (lf 1098955282677071880) (lf 2023543) (lf 2023543)) (node (lf 3359067) (lf 990895278289027110) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 90117) (lf 3178845) (lf 909834881834975270) (lf 90117)) (node (lf 8191210140627507527822) (lf 8855301932278463594524) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 13893197967) (lf 76970042261516) (lf 13893197967) (lf 13893197967)) (node (lf 7986667575) (lf 846758097832804360) (lf 7986667575) (lf 7986667575))) (node (node (lf 24740957888523) (lf 900827137522073616) (lf 972880885550907442) (lf 24740957888523)) (node (lf 1581201) (lf 16912449580) (lf 1581201) (lf 1581201)) (node (lf 119311374549144) (lf 122607492284454) (lf 119311374549144) (lf 119311374549144)) (node (lf 139105067180253) (lf 1062958370958917640) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 46730922074131) (lf 9150269686876188377104) (lf 134148204068920) (lf 46730922074131)) (node (lf 9224227823600260169882) (lf 9298086856935755857978) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047258181) (lf 12818645048) (lf 7047258181) (lf 7047258181)) (node (lf 3285391) (lf 909804095509299212) (lf 3285391) (lf 3285391))) (node (node (lf 12550627467) (lf 8855256894083166552088) (lf 9002956972751445442630) (lf 12550627467)) (node (lf 127007486189767) (lf 131955757547606) (lf 127007486189767) (lf 127007486189767)) (node (lf 7449960495) (lf 990902975072010314) (lf 7449960495) (lf 7449960495)) (node (lf 3457327) (lf 909808493555810324) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1409359877) (lf 3309929) (lf 1098999263142838310) (lf 1409359877)) (node (lf 352291) (lf 9150666010240467468316) (lf 352291) (lf 352291)) (node (lf 63228026200147) (lf 118756651819020) (lf 63228026200147) (lf 63228026200147)) (node (lf 13872528070710259515496) (lf 93462246801416) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1140973575) (lf 107214061027372) (lf 945853785262669874) (lf 1140973575)) (node (lf 133603213598867) (lf 117659421818926) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510733439131) (lf 14966128678) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445872513899808129212) (lf 120953259130888) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1677910035) (lf 7379535378184181071888) (lf 909830485801779260) (lf 1677910035)) (node (lf 16980091067) (lf 113262583201856) (lf 16980091067) (lf 16980091067)) (node (lf 62129454243913) (lf 118759873044540) (lf 62129454243913) (lf 62129454243913)) (node (lf 3375377) (lf 7453367388276404027404) (lf 3375377) (lf 3375377))) (node (node (lf 85837127663781805736280076) (lf 8855337958876459368472) (lf 9003074068540780544074) (lf 85837127663781805736280076)) (node (lf 57729259986953) (lf 14966128703) (lf 57729259986953) (lf 57729259986953)) (node (lf 13577380161132323242088) (lf 1062972121699680338) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3359035) (lf 8117450179329202356244) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13745036271623) (lf 3178869) (lf 1098971775351849002) (lf 13745036271623)) (node (lf 58827831894059) (lf 102260219002924) (lf 58827831894059) (lf 58827831894059)) (node (lf 64327672045651) (lf 1004396185324437524) (lf 64327672045651) (lf 64327672045651)) (node (lf 8255332443) (lf 990889780730806280) (lf 8255332443) (lf 8255332443))) (node (node (lf 9346855575561) (lf 878304194132918326) (lf 1062952873400696888) (lf 9346855575561)) (node (lf 93696104730989123407757334) (lf 9298023804341949300790) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12839492372788973043740) (lf 122606955855914) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2105567) (lf 8707529812508821061644) (lf 2105567) (lf 2105567))) (node (node (lf 7896026202252887867526) (lf 117657408552976) (lf 7453376426261984362564) (lf 7896026202252887867526)) (node (lf 11806208975238779568160) (lf 8043708267617806041160) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 8255266891) (lf 945863686705791044) (lf 8255266891) (lf 8255266891)) (node (lf 3490073) (lf 118756651892748) (lf 3490073) (lf 3490073))) (node (node (lf 8117288054694580748428) (lf 9150666008041444212760) (lf 1099008065946943596) (lf 8117288054694580748428)) (node (lf 15772278987) (lf 105015977410568) (lf 15772278987) (lf 15772278987)) (node (lf 16577896691) (lf 122610311299164) (lf 16577896691) (lf 16577896691)) (node (lf 3227973) (lf 1062968269248233492) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2885804043) (lf 3416479) (lf 1062968270724628522) (lf 2885804043)) (node (lf 1351112876580225036) (lf 1117002666804314156) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 135804250415303) (lf 1004418175557320724) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727732019293) (lf 909830483788398600) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 3422724115) (lf 1597524) (lf 990902974870536248) (lf 3422724115)) (node (lf 32439015923739) (lf 131953610063926) (lf 32439015923739) (lf 32439015923739)) (node (lf 942181) (lf 1099000916571226162) (lf 942181) (lf 942181)) (node (lf 8658034801) (lf 765688906225369100) (lf 8658034801) (lf 8658034801))) (node (node (lf 118757994471574) (lf 819738698689380376) (lf 8707809066472044118084) (lf 118757994471574)) (node (lf 1613893) (lf 117661569302606) (lf 1613893) (lf 1613893)) (node (lf 68727060930605) (lf 1004413780866187334) (lf 68727060930605) (lf 68727060930605)) (node (lf 3227943) (lf 81370840088596) (lf 3227943) (lf 3227943))) (node (node (lf 778255) (lf 7379517370382741323804) (lf 778255) (lf 778255)) (node (lf 1941701) (lf 6980100104) (lf 1941701) (lf 1941701)) (node (lf 112434676557187077582389332) (lf 801717702841434120) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3359055) (lf 107756703383590) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 90119) (lf 3318163) (lf 1062957271447273510) (lf 90119)) (node (lf 4362346525) (lf 109961632350236) (lf 4362346525) (lf 4362346525)) (node (lf 8781650092016033906830) (lf 846753702135431180) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130743) (lf 945837291111350280) (lf 16712130743) (lf 16712130743))) (node (node (lf 24740957888517) (lf 83568521142296) (lf 7305793456577180106802) (lf 24740957888517)) (node (lf 1466419) (lf 819750795330633774) (lf 1466419) (lf 1466419)) (node (lf 136354006106264) (lf 107764957872166) (lf 136354006106264) (lf 136354006106264)) (node (lf 141304224719069) (lf 990902974870536200) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10182728842672787832836) (lf 85771570872336) (lf 7748515319844572790844) (lf 10182728842672787832836)) (node (lf 68723839311931) (lf 117660227125306) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892455) (lf 129757338239032) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 76972793724940) (lf 3350935) (lf 3350935))) (node (node (lf 1286173) (lf 102264782405656) (lf 1098997069622706246) (lf 1286173)) (node (lf 127008023109831) (lf 136354072559706) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194343) (lf 1062960569982378058) (lf 16175194343) (lf 16175194343)) (node (lf 3195187) (lf 81370840236052) (lf 3195187) (lf 3195187)))) (node (node (node (lf 4630683653) (lf 3244397) (lf 801734195918815274) (lf 4630683653)) (node (lf 56628003266567) (lf 11677319212) (lf 56628003266567) (lf 56628003266567)) (node (lf 102158438020456222141603906) (lf 105012756545548) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 141303956283609) (lf 909820588183601160) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 5301723143) (lf 109964249595948) (lf 8707854092572713254962) (lf 5301723143)) (node (lf 1466517) (lf 138550143057966) (lf 1466517) (lf 1466517)) (node (lf 8191345281055680184474) (lf 134155384815654) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056879) (lf 134148204068872) (lf 1056879) (lf 1056879))) (node (node (lf 3691175955) (lf 7379562399781945344016) (lf 8707809062073997606972) (lf 3691175955)) (node (lf 16980091037) (lf 1080969471202066496) (lf 16980091037) (lf 16980091037)) (node (lf 108807751488355205487820872) (lf 105015977771068) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3490065) (lf 882782499758440460) (lf 3490065) (lf 3490065))) (node (node (lf 121506572230805) (lf 113259898847256) (lf 1098997070428012626) (lf 121506572230805)) (node (lf 119310502125765) (lf 105013292728328) (lf 119310502125765) (lf 119310502125765)) (node (lf 1657395039200723048) (lf 120960775348316) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3506491) (lf 7453376399873705295892) (lf 3506491) (lf 3506491)))) (node (node (node (lf 40133852209157) (lf 3342709) (lf 8117414162626811232298) (lf 40133852209157)) (node (lf 129205167055019) (lf 900825483422728236) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327135158293) (lf 122605479067668) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980599027) (lf 103358120001544) (lf 16980599027) (lf 16980599027))) (node (node (lf 1224988445433233416) (lf 1135014320695902262) (lf 945863679390810168) (lf 1224988445433233416)) (node (lf 135252682399894) (lf 9298059833138968330294) (lf 135252682399894) (lf 135252682399894)) (node (lf 139103053766813) (lf 122607492333618) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056415) (lf 76969572352012) (lf 2056415) (lf 2056415))) (node (node (lf 18143619751945) (lf 138548129792016) (lf 891820485338775620) (lf 18143619751945)) (node (lf 11806492703664705568800) (lf 1080973869248577608) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15906726091) (lf 122610043617348) (lf 15906726091) (lf 15906726091)) (node (lf 3440925) (lf 8707854071681992327180) (lf 3440925) (lf 3440925))) (node (node (lf 8117414157133615890572) (lf 864776894657429532) (lf 1099008059235991656) (lf 8117414157133615890572)) (node (lf 15772246155) (lf 122608700391432) (lf 15772246155) (lf 15772246155)) (node (lf 16577880275) (lf 129755190755432) (lf 16577880275) (lf 16577880275)) (node (lf 3162439) (lf 1062930883168501780) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9597722763) (lf 3539325) (lf 1098971775352242218) (lf 9597722763)) (node (lf 1433647) (lf 1135020364117164076) (lf 1433647) (lf 1433647)) (node (lf 135804116164759) (lf 990873288258060308) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727329366109) (lf 103361072824328) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5570256915) (lf 16107044899) (lf 990907372917112888) (lf 5570256915)) (node (lf 94905178124558541550665754) (lf 9298276005921082507318) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 876579) (lf 107758515421240) (lf 876579) (lf 876579)) (node (lf 17249050865) (lf 9002776796880513089548) (lf 17249050865) (lf 17249050865))) (node (node (lf 1946378251) (lf 10200907800) (lf 1062968272469459012) (lf 1946378251)) (node (lf 97926681115941660810297348) (lf 138552290541646) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13429788191944845590572) (lf 122610043633734) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3162411) (lf 6936741465019331723284) (lf 3162411) (lf 3162411))) (node (node (lf 1319055) (lf 9150404801462079504412) (lf 1319055) (lf 1319055)) (node (lf 1941645) (lf 129757338238984) (lf 1941645) (lf 1941645)) (node (lf 13724936101522781798484) (lf 891789696731021320) (lf 13724936101522781798484) (lf 13724936101522781798484)) (node (lf 3162451) (lf 6979780646) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1138823) (lf 3228003) (lf 1062958370958917670) (lf 1138823)) (node (lf 10805813401) (lf 10469670940) (lf 10805813401) (lf 10805813401)) (node (lf 1974473) (lf 891789698409218060) (lf 1974473) (lf 1974473)) (node (lf 16577781943) (lf 1062930883167813640) (lf 16577781943) (lf 16577781943))) (node (node (lf 9887652997285959254020) (lf 878297595318222876) (lf 8117450195821876772914) (lf 9887652997285959254020)) (node (lf 11289920813158002606098) (lf 102266258800686) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 67626206978123) (lf 108858027065382) (lf 67626206978123) (lf 67626206978123)) (node (lf 141304224522429) (lf 118761349333000) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10182981046450943836164) (lf 9664036880) (lf 8707746011679214305340) (lf 10182981046450943836164)) (node (lf 35738221912093) (lf 138550948364346) (lf 35738221912093) (lf 35738221912093)) (node (lf 7047274535) (lf 882808887433527356) (lf 7047274535) (lf 7047274535)) (node (lf 3293449) (lf 7305757406889440149516) (lf 3293449) (lf 3293449))) (node (node (lf 51129505521677) (lf 7600923333064909127704) (lf 1098987168515031110) (lf 51129505521677)) (node (lf 8486466157489772093634) (lf 138554572243056) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040943791) (lf 118761350226002) (lf 16040943791) (lf 16040943791)) (node (lf 3326259) (lf 972880883537641492) (lf 3326259) (lf 3326259)))) (node (node (node (lf 2617319431) (lf 3285391) (lf 9002812842170206535722) (lf 2617319431)) (node (lf 10847144907794593103878) (lf 900819985864507436) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120410953375891) (lf 1062972117002059788) (lf 120410953375891) (lf 120410953375891)) (node (lf 136905708437720) (lf 93465468026888) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 13892722831) (lf 136347495268387) (lf 9003074055346641010738) (lf 13892722831)) (node (lf 2007229) (lf 837769591886659638) (lf 2007229) (lf 2007229)) (node (lf 1810525) (lf 882810541734133802) (lf 1810525) (lf 1810525)) (node (lf 1007711) (lf 6936642381429482881036) (lf 1007711) (lf 1007711))) (node (node (lf 10268893319) (lf 9298023783451228373008) (lf 1062968271932588092) (lf 10268893319)) (node (lf 516155) (lf 119859653066816) (lf 516155) (lf 516155)) (node (lf 13282196226605860044872) (lf 1062952873400983612) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3227925) (lf 891789699013197836) (lf 3227925) (lf 3227925))) (node (node (lf 121506840682645) (lf 1116976278525345816) (lf 1062964968028962898) (lf 121506840682645)) (node (lf 1663051) (lf 6375653384) (lf 1663051) (lf 1663051)) (node (lf 2105585) (lf 14967046248) (lf 2105585) (lf 2105585)) (node (lf 3408193) (lf 9002902902068126203924) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9740205138888510980100) (lf 3424633) (lf 972885283060613162) (lf 9740205138888510980100)) (node (lf 128655344124075) (lf 12885426220) (lf 128655344124075) (lf 128655344124075)) (node (lf 64327135043605) (lf 882810540257738772) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315739) (lf 115454224302088) (lf 16846315739) (lf 16846315739))) (node (node (lf 9731956877) (lf 13087801408) (lf 1062957271447273528) (lf 9731956877)) (node (lf 66524816023577) (lf 981884780365381686) (lf 66524816023577) (lf 66524816023577)) (node (lf 778331) (lf 1004413779524010034) (lf 778331) (lf 778331)) (node (lf 2023615) (lf 909804095509151756) (lf 2023615) (lf 2023615))) (node (node (lf 10330428900450345598996) (lf 702645107706527768) (lf 972888583340376132) (lf 10330428900450345598996)) (node (lf 565315) (lf 119860189937736) (lf 565315) (lf 565315)) (node (lf 16846250155) (lf 107759119622212) (lf 16846250155) (lf 16846250155)) (node (lf 3359007) (lf 9003074034455920082956) (lf 3359007) (lf 3359007))) (node (node (lf 516129) (lf 1080949679992438812) (lf 516129) (lf 516129)) (node (lf 1810635) (lf 115455096930312) (lf 1810635) (lf 1810635)) (node (lf 16309182643) (lf 134148204068959) (lf 16309182643) (lf 16309182643)) (node (lf 3342663) (lf 882798990016725030) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11476787339) (lf 3441023) (lf 909824986230226994) (lf 11476787339)) (node (lf 11142328850567594819598) (lf 138546787287084) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9076798002144061571222) (lf 122605479460884) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114852675792889672658419804) (lf 945863679390810120) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14161191059) (lf 16912449603) (lf 120960775323704) (lf 14161191059)) (node (lf 138001394393259) (lf 105565599039546) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990887) (lf 115461539381304) (lf 1990887) (lf 1990887)) (node (lf 17248952513) (lf 7305712370893166362636) (lf 17248952513) (lf 17248952513))) (node (node (lf 3959644171) (lf 6862972505321892069400) (lf 9003002007648207601732) (lf 3959644171)) (node (lf 47834058006599) (lf 1135026961187029076) (lf 47834058006599) (lf 47834058006599)) (node (lf 16980517101) (lf 1062958370959122502) (lf 16980517101) (lf 16980517101)) (node (lf 3375405) (lf 765693307493105684) (lf 3375405) (lf 3375405))) (node (node (lf 1269903) (lf 837755298235498524) (lf 1269903) (lf 1269903)) (node (lf 1062970471896088716) (lf 666609717040283660) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16980549875) (lf 990868890009567240) (lf 16980549875) (lf 16980549875)) (node (lf 3424599) (lf 891816085010481190) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597579) (lf 3178857) (lf 120960775323686) (lf 1597579)) (node (lf 12953329817) (lf 119857237147676) (lf 12953329817) (lf 12953329817)) (node (lf 1728595) (lf 945860934504169484) (lf 1728595) (lf 1728595)) (node (lf 66528440393833) (lf 103358119854088) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10537279629) (lf 107212853379100) (lf 891810589734125618) (lf 10537279629)) (node (lf 16308953267) (lf 109962840309806) (lf 16308953267) (lf 16308953267)) (node (lf 104576584825608357357961242) (lf 14497079334) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139104127525053) (lf 120960775323656) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10537312403) (lf 819734302656217104) (lf 972886383780216892) (lf 10537312403)) (node (lf 12953559227) (lf 8855337980866691924032) (lf 12953559227) (lf 12953559227)) (node (lf 16040911047) (lf 945860937725395004) (lf 16040911047) (lf 16040911047)) (node (lf 3244301) (lf 846753702739410956) (lf 3244301) (lf 3244301))) (node (node (lf 51131384569869) (lf 9150449835259330035736) (lf 118760812642378) (lf 51131384569869)) (node (lf 8486466157489704943750) (lf 122609103093823) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8855513644349823500462) (lf 115461539561554) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3178809) (lf 7305793440084505690132) (lf 3178809) (lf 3178809)))) (node (node (node (lf 4765048839) (lf 3457393) (lf 118758664765482) (lf 4765048839)) (node (lf 25841543503883) (lf 1116992771199516716) (lf 25841543503883) (lf 25841543503883)) (node (lf 1089988771729391762) (lf 105013292875796) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8389615731) (lf 882803388063301640) (lf 8389615731) (lf 8389615731))) (node (node (lf 13892706439) (lf 927848737299611694) (lf 945859281344233528) (lf 13892706439)) (node (lf 65424767508519) (lf 7379562420672666271798) (lf 65424767508519) (lf 65424767508519)) (node (lf 68725718556701) (lf 1004418177033715754) (lf 68725718556701) (lf 68725718556701)) (node (lf 115457138689183988937637950) (lf 7748299120674179547148) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14429642899) (lf 9298059812248247402512) (lf 9003002003250161090620) (lf 14429642899)) (node (lf 1564859) (lf 138551351017536) (lf 1564859) (lf 1564859)) (node (lf 8255283307) (lf 891820484734795844) (lf 8255283307) (lf 8255283307)) (node (lf 3375385) (lf 8117513225325939146764) (lf 3375385) (lf 3375385))) (node (node (lf 121506572181645) (lf 9298140881439586730008) (lf 1062970472834891868) (lf 121506572181645)) (node (lf 12175328513094792527882) (lf 97862910623752) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7852679219) (lf 134154915668084) (lf 7852679219) (lf 7852679219)) (node (lf 3522881) (lf 945837292588253204) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1138699) (lf 3187075) (lf 891806191687614506) (lf 1138699)) (node (lf 33538124898317) (lf 109956800512044) (lf 33538124898317) (lf 33538124898317)) (node (lf 12618104422856248573974) (lf 909808494965243924) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846119099) (lf 129749620293640) (lf 16846119099) (lf 16846119099))) (node (node (lf 1319057) (lf 13826023502) (lf 108858631045176) (lf 1319057)) (node (lf 1405189058732695576) (lf 1135007169977679926) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1827031) (lf 122607492726834) (lf 1827031) (lf 1827031)) (node (lf 2105473) (lf 76972793577484) (lf 2105473) (lf 2105473))) (node (node (lf 87971199107220) (lf 85772107743256) (lf 9002920942854914785348) (lf 87971199107220)) (node (lf 1614019) (lf 9150666034429723279432) (lf 1614019) (lf 1614019)) (node (lf 68727060930667) (lf 1098986074036666436) (lf 68727060930667) (lf 68727060930667)) (node (lf 3490079) (lf 882786895388786708) (lf 3490079) (lf 3490079))) (node (node (lf 778267) (lf 95667980976156) (lf 778267) (lf 778267)) (node (lf 15906611403) (lf 14967046152) (lf 15906611403) (lf 15906611403)) (node (lf 68727329415253) (lf 1099008066416705644) (lf 68727329415253) (lf 68727329415253)) (node (lf 3244363) (lf 882803388063301670) (lf 3244363) (lf 3244363)))) (node (node (node (lf 7453250302387237781643) (lf 107212047745040) (lf 1062947375842525234) (lf 7453250302387237781643)) (node (lf 1071961176664260750) (lf 14630469676) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 119311441666201) (lf 1098983322371915796) (lf 119311441666201) (lf 119311441666201)) (node (lf 114852565098911132447113276) (lf 1062957271447273480) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14161240211) (lf 7084234350616960499728) (lf 120953259130936) (lf 14161240211)) (node (lf 7010609527555859234970) (lf 900822185693216826) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990851) (lf 14496292920) (lf 1990851) (lf 1990851)) (node (lf 3195139) (lf 9002812825677532119052) (lf 3195139) (lf 3195139))) (node (node (lf 12550643867) (lf 6863008534118911098904) (lf 7748542346939895201862) (lf 12550643867)) (node (lf 98530627489893313900199942) (lf 1117024657037197396) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584211047) (lf 1004418179181199434) (lf 7584211047) (lf 7584211047)) (node (lf 3506477) (lf 801722104512135188) (lf 3506477) (lf 3506477))) (node (node (lf 1564823) (lf 9297996768450533867548) (lf 1564823) (lf 1564823)) (node (lf 12322920488879339945998) (lf 122604942049292) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8121147507) (lf 81366410756104) (lf 8121147507) (lf 8121147507)) (node (lf 3391835) (lf 103361072824358) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 155653) (lf 3244381) (lf 945863679390810150) (lf 155653)) (node (lf 1318945) (lf 9150449837458353291292) (lf 1318945) (lf 1318945)) (node (lf 16040714439) (lf 105012756152332) (lf 16040714439) (lf 16040714439)) (node (lf 16712130803) (lf 882786895388639240) (lf 16712130803) (lf 16712130803))) (node (node (lf 15944059559941) (lf 9663963152) (lf 8117414167024857743410) (lf 15944059559941)) (node (lf 1974465) (lf 1135043453861691436) (lf 1974465) (lf 1974465)) (node (lf 136354006220952) (lf 12818251814) (lf 136354006220952) (lf 136354006220952)) (node (lf 139105067180221) (lf 1098987168514752520) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 46731190509587) (lf 9297843639466133225488) (lf 1099008059235991608) (lf 46731190509587)) (node (lf 1548349) (lf 12482936890) (lf 1548349) (lf 1548349)) (node (lf 7852630117) (lf 14966128696) (lf 7852630117) (lf 7852630117)) (node (lf 3293443) (lf 945832893065134092) (lf 3293443) (lf 3293443))) (node (node (lf 14698111115) (lf 9297978751853001097240) (lf 990910678565617734) (lf 14698111115)) (node (lf 127008023060679) (lf 136353804124246) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449731119) (lf 1004423676739420234) (lf 7449731119) (lf 7449731119)) (node (lf 3506479) (lf 945837291111645204) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4630585349) (lf 3342697) (lf 129749620686886) (lf 4630585349)) (node (lf 417827) (lf 9298239962830412316700) (lf 417827) (lf 417827)) (node (lf 63228026216531) (lf 122610043158540) (lf 63228026216531) (lf 63228026216531)) (node (lf 13872528070710259515448) (lf 846770192460890120) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 3154255887) (lf 100060054863916) (lf 9002956961756329164850) (lf 3154255887)) (node (lf 1089973376620322962) (lf 119858445107246) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 138003407855819) (lf 129755190755366) (lf 138003407855819) (lf 138003407855819)) (node (lf 9335178535360133824700) (lf 1062970465587003400) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1677910023) (lf 102264245534736) (lf 8707773033276978577468) (lf 1677910023)) (node (lf 139100906021021) (lf 9150512907644345892928) (lf 139100906021021) (lf 139100906021021)) (node (lf 66527500755017) (lf 990895278490615868) (lf 66527500755017) (lf 66527500755017)) (node (lf 3408145) (lf 7748515293456293724172) (lf 3408145) (lf 3408145))) (node (node (lf 85837127663780156267462668) (lf 9150485864056349065240) (lf 990910679370924114) (lf 85837127663780156267462668)) (node (lf 57729259970569) (lf 105012755791880) (lf 57729259970569) (lf 57729259970569)) (node (lf 13577380161132323242088) (lf 1098993770618060882) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3391803) (lf 882786897804951572) (lf 3391803) (lf 3391803)))) (node (node (node (lf 40133315338247) (lf 3195253) (lf 7231970447087142141994) (lf 40133315338247)) (node (lf 90068884478223274941366282) (lf 12482723884) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51132995624981) (lf 1004400583371014164) (lf 51132995624981) (lf 51132995624981)) (node (lf 8255266907) (lf 97863514603528) (lf 8255266907) (lf 8255266907))) (node (node (lf 18143082815497) (lf 900827140072210486) (lf 1098981670956531768) (lf 18143082815497)) (node (lf 104465887019158) (lf 109963377180726) (lf 104465887019158) (lf 104465887019158)) (node (lf 1567320846287667228) (lf 1062942977796333610) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 2105535) (lf 9002677717688710758412) (lf 2105535) (lf 2105535))) (node (node (lf 1253401) (lf 119856431841296) (lf 7748524331441874059332) (lf 1253401)) (node (lf 11806492703664705601592) (lf 113263120072776) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7181262891) (lf 945863680263340100) (lf 7181262891) (lf 7181262891)) (node (lf 3522841) (lf 1062968268711362572) (lf 3522841) (lf 3522841))) (node (node (lf 8117414157133615939732) (lf 9298275989428408090648) (lf 1062970465587101788) (lf 8117414157133615939732)) (node (lf 13893197963) (lf 103360468844552) (lf 13893197963) (lf 13893197963)) (node (lf 16846332147) (lf 1062970465587028060) (lf 16846332147) (lf 16846332147)) (node (lf 3260741) (lf 1098997066267262996) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2885902347) (lf 3441021) (lf 1098997067743658026) (lf 2885902347)) (node (lf 1351139265865949226) (lf 1135017065582231596) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 119311441649815) (lf 118760074805268) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727732019261) (lf 945859281344233480) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 5570207763) (lf 981902379597906006) (lf 1062960569982206008) (lf 5570207763)) (node (lf 67623924949035) (lf 136351656640566) (lf 67623924949035) (lf 67623924949035)) (node (lf 876647) (lf 105015977410616) (lf 876647) (lf 876647)) (node (lf 8658034753) (lf 7231889365801174908940) (lf 8658034753) (lf 8658034753))) (node (node (lf 118757994471572) (lf 837753097467297816) (lf 9002956971651933814852) (lf 118757994471572)) (node (lf 11953940565910847266882) (lf 119860592590926) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 13429788193594314408036) (lf 945864779774967878) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3260711) (lf 1062930883167961108) (lf 3260711) (lf 3260711))) (node (node (lf 86441664369572614215221262) (lf 819740899725983772) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1613965) (lf 14966128648) (lf 1613965) (lf 1613965)) (node (lf 13724936103172250681444) (lf 76969572139016) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3440975) (lf 108856349229094) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 155655) (lf 3514795) (lf 1098986069003108390) (lf 155655)) (node (lf 2214797329) (lf 9298059818845317169180) (lf 2214797329) (lf 2214797329)) (node (lf 1695945) (lf 882810539720867852) (lf 1695945) (lf 1695945)) (node (lf 16577880279) (lf 118757188075528) (lf 16577880279) (lf 16577880279))) (node (node (lf 9887580933094851559428) (lf 10200834072) (lf 7453367409167124955186) (lf 9887580933094851559428)) (node (lf 63225878437907) (lf 100067235512366) (lf 63225878437907) (lf 63225878437907)) (node (lf 1794139) (lf 107758515421222) (lf 1794139) (lf 1794139)) (node (lf 141304224719037) (lf 111057654333448) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 83418980732527781374738436) (lf 9297861653864642740240) (lf 972885284268572732) (lf 83418980732527781374738436)) (node (lf 33539064438813) (lf 119859250413626) (lf 33539064438813) (lf 33539064438813)) (node (lf 7449944167) (lf 134153237332024) (lf 7449944167) (lf 7449944167)) (node (lf 3178761) (lf 1062926485121597452) (lf 3178761) (lf 3178761))) (node (node (lf 15944730714125) (lf 9150422813661565763608) (lf 990900776652734534) (lf 15944730714125)) (node (lf 118211393151111) (lf 138553095848026) (lf 118211393151111) (lf 118211393151111)) (node (lf 16175194319) (lf 1062972121162809418) (lf 16175194319) (lf 16175194319)) (node (lf 3227955) (lf 1062930883168108564) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1105927) (lf 3309933) (lf 6936777505910978658346) (lf 1105927)) (node (lf 56628540137479) (lf 1135002771930857516) (lf 56628540137479) (lf 56628540137479)) (node (lf 102158438002440724053245970) (lf 76972794044428) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1153058410315284696) (lf 945849385739436040) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 5301985295) (lf 360483) (lf 9003001997752602951730) (lf 5301985295)) (node (lf 2007219) (lf 9298239972726016966702) (lf 2007219) (lf 2007219)) (node (lf 9224371956933029675162) (lf 93462716678186) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056863) (lf 1099008059235991560) (lf 1056863) (lf 1056863))) (node (node (lf 5838659603) (lf 864770298930003984) (lf 9002956967253887303740) (lf 5838659603)) (node (lf 1135012671898730652) (lf 1116998268757901376) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 13282196226605860044900) (lf 103361073111100) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522833) (lf 8707745985290935238668) (lf 3522833) (lf 3522833))) (node (node (lf 103914386186381) (lf 9150512885654113337368) (lf 990907373722501202) (lf 103914386186381)) (node (lf 14564270279) (lf 81370235961352) (lf 14564270279) (lf 14564270279)) (node (lf 1657395039200706664) (lf 122610312216668) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3522875) (lf 8117459186528457113620) (lf 3522875) (lf 3522875)))) (node (node (node (lf 40133852274697) (lf 3252619) (lf 846770195413827626) (lf 40133852274697)) (node (lf 129204361715851) (lf 105558753935404) (lf 129204361715851) (lf 129204361715851)) (node (lf 64327672045637) (lf 860290892853379092) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980599019) (lf 107756703383560) (lf 16980599019) (lf 16980599019))) (node (node (lf 1224996691971784716) (lf 900827140340645946) (lf 118760409694264) (lf 1224996691971784716)) (node (lf 35737953558553) (lf 927841584434233398) (lf 35737953558553) (lf 35737953558553)) (node (lf 16980353181) (lf 860290894866645042) (lf 16980353181) (lf 16980353181)) (node (lf 2056383) (lf 846753699786440716) (lf 2056383) (lf 2056383))) (node (node (lf 31337759285257) (lf 9150666003643397701648) (lf 8707755023276515573828) (lf 31337759285257)) (node (lf 12953559201) (lf 1117002666804412488) (lf 12953559201) (lf 12953559201)) (node (lf 15906726059) (lf 990899676537126980) (lf 15906726059) (lf 15906726059)) (node (lf 3473693) (lf 9003001976861882023948) (lf 3473693) (lf 3473693))) (node (node (lf 270363) (lf 900805692213264412) (lf 270363) (lf 270363)) (node (lf 129207314800843) (lf 122608834625544) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577880243) (lf 129749620686943) (lf 16577880243) (lf 16577880243)) (node (lf 3211591) (lf 1098959680724336660) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10403029131) (lf 3359103) (lf 9003074050948594499626) (lf 10403029131)) (node (lf 61026049810471) (lf 688172) (lf 61026049810471) (lf 61026049810471)) (node (lf 135804116066455) (lf 1004423673115541524) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329366077) (lf 1062952873400696840) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5570453523) (lf 16107044931) (lf 115455700910136) (lf 5570453523)) (node (lf 94905178124558541550600218) (lf 7379562422871689527354) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942115) (lf 122608700391480) (lf 942115) (lf 942115)) (node (lf 17249050817) (lf 801717703244398604) (lf 17249050817) (lf 17249050817))) (node (node (lf 3959660571) (lf 1116976278525018136) (lf 1098997069488488516) (lf 3959660571)) (node (lf 11953940565910645915652) (lf 14362001492) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13429788193594314358828) (lf 990900776048754758) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3244331) (lf 7231889370199221420052) (lf 3244331) (lf 3244331))) (node (node (lf 1564833) (lf 9297978754052024352796) (lf 1564833) (lf 1564833)) (node (lf 15906611397) (lf 134153237331976) (lf 15906611397) (lf 15906611397)) (node (lf 13724936103172250566740) (lf 909804095508938760) (lf 13724936103172250566740) (lf 13724936103172250566740)) (node (lf 3227987) (lf 129749620293670) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1204359) (lf 3260771) (lf 945866977925742630) (lf 1204359)) (node (lf 10805813393) (lf 1116978477548601372) (lf 10805813393) (lf 10805813393)) (node (lf 1646737) (lf 1004411577950584844) (lf 1646737) (lf 1646737)) (node (lf 16577650871) (lf 1098959680723648520) (lf 16577650871) (lf 16577650871))) (node (node (lf 9887652997286160605188) (lf 878301993364799516) (lf 882803390479368242) (lf 9887652997286160605188)) (node (lf 11289920815357025861650) (lf 105564793733166) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 51133398212635) (lf 122608834625574) (lf 51133398212635) (lf 51133398212635)) (node (lf 139104664527069) (lf 990907372917112840) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10182981046451145187332) (lf 95667175669776) (lf 9002893916859104002108) (lf 10182981046451145187332)) (node (lf 68723839311917) (lf 9298276008120105762874) (lf 68723839311917) (lf 68723839311917)) (node (lf 7449927719) (lf 1004410481660166204) (lf 7449927719) (lf 7449927719)) (node (lf 3326217) (lf 7748479264659274694668) (lf 3326217) (lf 3326217))) (node (node (lf 33537050976269) (lf 8043645190834743672856) (lf 9003074066341757288518) (lf 33537050976269)) (node (lf 7896134315035445444742) (lf 138555109113976) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040911055) (lf 122610043732050) (lf 16040911055) (lf 16040911055)) (node (lf 3359031) (lf 846758100785922068) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4764803079) (lf 3375473) (lf 846770192461004842) (lf 4764803079)) (node (lf 10847144912192639614982) (lf 100061195714604) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 133605092909203) (lf 1098983321835044876) (lf 133605092909203) (lf 133605092909203)) (node (lf 140754200477912) (lf 1062942977795899400) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 11745222795) (lf 878301994572759086) (lf 882808885621522488) (lf 11745222795)) (node (lf 2007189) (lf 102266795671606) (lf 2007189) (lf 2007189)) (node (lf 68725718605909) (lf 1004410480452206634) (lf 68725718605909) (lf 68725718605909)) (node (lf 974959) (lf 7231790286609372577804) (lf 974959) (lf 974959))) (node (node (lf 12282175639) (lf 900799095949033488) (lf 1098997068951617596) (lf 12282175639)) (node (lf 516151) (lf 9298140903429819285568) (lf 516151) (lf 516151)) (node (lf 13282196226605860028488) (lf 1062972120223285308) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3277077) (lf 9002902897670079692812) (lf 3277077) (lf 3277077))) (node (node (lf 103914654638221) (lf 1134990677303263256) (lf 1098993765584797778) (lf 103914654638221)) (node (lf 58829979639883) (lf 14965587976) (lf 58829979639883) (lf 58829979639883)) (node (lf 1990771) (lf 129756869156972) (lf 1990771) (lf 1990771)) (node (lf 3440961) (lf 909808495569223700) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9740205143286557491204) (lf 3449251) (lf 8117450191423830261802) (lf 9740205143286557491204)) (node (lf 128654538793098) (lf 1080969471201902636) (lf 128654538793098) (lf 128654538793098)) (node (lf 1761367) (lf 882786897200971796) (lf 1761367) (lf 1761367)) (node (lf 16846315707) (lf 14495973384) (lf 16846315707) (lf 16846315707))) (node (node (lf 1187983) (lf 13423370312) (lf 1098986069003108408) (lf 1187983)) (node (lf 1405158271937331224) (lf 12214501430) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 778327) (lf 118760075051058) (lf 778327) (lf 778327)) (node (lf 1958111) (lf 945832893064986636) (lf 1958111) (lf 1958111))) (node (node (lf 10330428900450345598984) (lf 6715317487938654404632) (lf 8117477227315245695044) (lf 10330428900450345598984)) (node (lf 581699) (lf 131954818023496) (lf 581699) (lf 581699)) (node (lf 15772246187) (lf 122608700686404) (lf 15772246187) (lf 15772246187)) (node (lf 3408159) (lf 765693303332323348) (lf 3408159) (lf 3408159))) (node (node (lf 778273) (lf 1116978477548273692) (lf 778273) (lf 778273)) (node (lf 1941707) (lf 122609640030216) (lf 1941707) (lf 1941707)) (node (lf 9224480056519836713138) (lf 134155384815720) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3424585) (lf 891806189405683750) (lf 3424585) (lf 3424585)))) (node (node (node (lf 11476885643) (lf 3473791) (lf 118759201636402) (lf 11476885643)) (node (lf 11745452175) (lf 14362001452) (lf 11745452175) (lf 11745452175)) (node (lf 9076798002144061472918) (lf 1062954525352886292) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 114852675792889672658419772) (lf 118760409694216) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12013723795) (lf 16913031292) (lf 14496366648) (lf 12013723795)) (node (lf 102816351084699) (lf 8855301948771138011194) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892547) (lf 122609640030264) (lf 1892547) (lf 1892547)) (node (lf 1157563659344281792) (lf 972875385442549772) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 6107389979) (lf 7084333434206809341976) (lf 1062957271447568452) (lf 6107389979)) (node (lf 56630687948871) (lf 16107044948) (lf 56630687948871) (lf 56630687948871)) (node (lf 138554573168874) (lf 1062972120894373958) (lf 138554573168874) (lf 138554573168874)) (node (lf 3391789) (lf 7231925398996240449556) (lf 3391789) (lf 3391789))) (node (node (lf 1564827) (lf 102265050841116) (lf 1564827) (lf 1564827)) (node (lf 1695823) (lf 1004384090159480844) (lf 1695823) (lf 1695823)) (node (lf 16980582645) (lf 76972793364488) (lf 16980582645) (lf 16980582645)) (node (lf 3473751) (lf 945859281344233510) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1597587) (lf 3211625) (lf 129756868476966) (lf 1597587)) (node (lf 12953329809) (lf 131951865233436) (lf 12953329809) (lf 12953329809)) (node (lf 50033618231379) (lf 945832893937762316) (lf 50033618231379) (lf 50033618231379)) (node (lf 70926621122665) (lf 129749620146184) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 85771571798154) (lf 10469269532) (lf 8707755013380910923826) (lf 85771571798154)) (node (lf 12550824083) (lf 113261375242286) (lf 12550824083) (lf 12550824083)) (node (lf 104576584825608357357895706) (lf 14967046182) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445872513900345131228) (lf 14496366600) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10537345173) (lf 100065222246416) (lf 891816087292264508) (lf 10537345173)) (node (lf 106115557187741) (lf 9150485886046581620800) (lf 106115557187741) (lf 106115557187741)) (node (lf 16577781959) (lf 945859282216828988) (lf 16577781959) (lf 16577781959)) (node (lf 3260685) (lf 8707709956493916209164) (lf 3260685) (lf 3260685))) (node (node (lf 85835946946058649289785356) (lf 9298023787849274884120) (lf 9003002010946742485066) (lf 85835946946058649289785356)) (node (lf 1646665) (lf 122609640030271) (lf 1646665) (lf 1646665)) (node (lf 1974385) (lf 122609640210514) (lf 1974385) (lf 1974385)) (node (lf 3211577) (lf 7453367392674450538516) (lf 3211577) (lf 3211577)))) (node (node (node (lf 13355835527) (lf 3482023) (lf 990885382684344362) (lf 13355835527)) (node (lf 58827026571307) (lf 1135007169977434156) (lf 58827026571307) (lf 58827026571307)) (node (lf 1089990970752647314) (lf 122605478920212) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8389615723) (lf 891810587452260360) (lf 8389615723) (lf 8389615723))) (node (node (lf 13892968591) (lf 13087653934) (lf 118759872757816) (lf 13892968591)) (node (lf 30239992635415) (lf 7600923349557583544374) (lf 30239992635415) (lf 30239992635415)) (node (lf 1567320846287716436) (lf 118760074985514) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 2105595) (lf 972858892767887372) (lf 2105595) (lf 2105595))) (node (node (lf 12282159239) (lf 113259361976336) (lf 1062952873401057340) (lf 12282159239)) (node (lf 1564855) (lf 9150666030031676768320) (lf 1564855) (lf 1564855)) (node (lf 7315742795) (lf 909834889686761540) (lf 7315742795) (lf 7315742795)) (node (lf 3408153) (lf 945832894541742092) (lf 3408153) (lf 3408153))) (node (node (lf 121508719730837) (lf 131951596797976) (lf 1098999269853921372) (lf 121508719730837)) (node (lf 12175328519691862294538) (lf 122607492284424) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7986896947) (lf 134154915053663) (lf 7986896947) (lf 7986896947)) (node (lf 3547567) (lf 9002956945263654748180) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1006739467) (lf 3219847) (lf 8117477213021594533930) (lf 1006739467)) (node (lf 59927477723179) (lf 963880277192015916) (lf 59927477723179) (lf 59927477723179)) (node (lf 119311441748167) (lf 1004413777510744084) (lf 119311441748167) (lf 119311441748167)) (node (lf 9298289549712696230074) (lf 134148203675656) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1204243) (lf 1080977173353726030) (lf 1062958370958917688) (lf 1204243)) (node (lf 1531963) (lf 117659958689846) (lf 1531963) (lf 1531963)) (node (lf 1827023) (lf 1062954527366152242) (lf 1827023) (lf 1827023)) (node (lf 8658067577) (lf 1062926485121449996) (lf 8658067577) (lf 8658067577))) (node (node (lf 972865490711134356) (lf 8855139800492854706200) (lf 972892981386952772) (lf 972865490711134356)) (node (lf 1630403) (lf 963883575726997582) (lf 1630403) (lf 1630403)) (node (lf 62129722712109) (lf 1098986069003329604) (lf 62129722712109) (lf 62129722712109)) (node (lf 3522847) (lf 909808493555662868) (lf 3522847) (lf 3522847))) (node (node (lf 188431) (lf 9297942725255005323292) (lf 188431) (lf 188431)) (node (lf 14832722061) (lf 120952655151112) (lf 14832722061) (lf 14832722061)) (node (lf 68727597867109) (lf 666609712007053320) (lf 68727597867109) (lf 68727597867109)) (node (lf 3260747) (lf 1062947375842476070) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1155085) (lf 878297594512916496) (lf 1098976173398360114) (lf 1155085)) (node (lf 1581231) (lf 1117012562409111596) (lf 1581231) (lf 1581231)) (node (lf 136903762043033) (lf 1099000914557960212) (lf 136903762043033) (lf 136903762043033)) (node (lf 114852675792886373586534460) (lf 1098986069003108360) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14161436819) (lf 684626313834856464) (lf 1062970465587003448) (lf 14161436819)) (node (lf 9224227824150620029098) (lf 109963645616186) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 133056612319426) (lf 14967046200) (lf 133056612319426) (lf 133056612319426)) (node (lf 3219847) (lf 846753699786588172) (lf 3219847) (lf 3219847))) (node (node (lf 14698127515) (lf 7379517368183718068248) (lf 972892981521170502) (lf 14698127515)) (node (lf 98531217785703672605851654) (lf 1135039055815114836) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584211023) (lf 118760813355082) (lf 7584211023) (lf 7584211023)) (node (lf 3359023) (lf 9002812830075578630164) (lf 3359023) (lf 3359023))) (node (node (lf 1826967) (lf 7379562406379015110684) (lf 1826967) (lf 1826967)) (node (lf 12322920488879339913230) (lf 765688908842614796) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8121147479) (lf 765693303332175880) (lf 8121147479) (lf 8121147479)) (node (lf 3440987) (lf 1062952873400696870) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 286725) (lf 3277149) (lf 118760409694246) (lf 286725)) (node (lf 2214830105) (lf 9298023790048298139676) (lf 2214830105) (lf 2214830105)) (node (lf 13893165199) (lf 122604942196748) (lf 13893165199) (lf 13893165199)) (node (lf 16712130791) (lf 891794094777597960) (lf 16712130791) (lf 16712130791))) (node (node (lf 24740152582149) (lf 9664225296) (lf 846774593460338738) (lf 24740152582149)) (node (lf 1974417) (lf 6863008546213539004462) (lf 1974417) (lf 1974417)) (node (lf 1117012018962432152) (lf 14965735462) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 139105067049149) (lf 945866977925742600) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 46731190542357) (lf 7084252365015470014480) (lf 7305793462074738245692) (lf 46731190542357)) (node (lf 35738222026797) (lf 1116994970223018042) (lf 35738222026797) (lf 35738222026797)) (node (lf 7315693637) (lf 129755190755384) (lf 7315693637) (lf 7315693637)) (node (lf 3318163) (lf 118756651499532) (lf 3318163) (lf 3318163))) (node (node (lf 14698373275) (lf 7084387477402337886232) (lf 118760544206918) (lf 14698373275)) (node (lf 118210990497927) (lf 138552827412566) (lf 118210990497927) (lf 118210990497927)) (node (lf 110620845065368920025317422) (lf 111057654505546) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3522863) (lf 118757188370452) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1409392645) (lf 3178861) (lf 134148204068902) (lf 1409392645)) (node (lf 30239724199943) (lf 9298275991627431346204) (lf 30239724199943) (lf 30239724199943)) (node (lf 50033618214931) (lf 990868890211549196) (lf 50033618214931) (lf 50033618214931)) (node (lf 13872528070710259417144) (lf 882798990016725000) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5301739535) (lf 107214597963820) (lf 990910677223440434) (lf 5301739535)) (node (lf 1548467) (lf 131953073193006) (lf 1548467) (lf 1548467)) (node (lf 120410684874907) (lf 129757338239014) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445872510601273245884) (lf 1098999263142838280) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 3691192343) (lf 9150422809263519252496) (lf 8117513251714218213436) (lf 3691192343)) (node (lf 12953559197) (lf 9298086860234290741312) (lf 12953559197) (lf 12953559197)) (node (lf 66528037642341) (lf 1004423675799896124) (lf 66528037642341) (lf 66528037642341)) (node (lf 3440913) (lf 972885281047347212) (lf 3440913) (lf 3440913))) (node (node (lf 85837127663781805736230924) (lf 9298059816646293913624) (lf 118761349513298) (lf 85837127663781805736230924)) (node (lf 1477220814650114056) (lf 76972189384712) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1657386792662171752) (lf 1099000918718709842) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3440955) (lf 8707745989688981749780) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13745036271621) (lf 3277173) (lf 7453331375972059414570) (lf 13745036271621)) (node (lf 90068884532266470469812234) (lf 1080966172666970156) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327135158341) (lf 81368088772628) (lf 64327135158341) (lf 64327135158341)) (node (lf 8255266875) (lf 1062947375842476040) (lf 8255266875) (lf 8255266875))) (node (node (lf 10035172900632860393480) (lf 13087719478) (lf 891820483057057848) (lf 10035172900632860393480)) (node (lf 135252682399922) (lf 8855337975369133785142) (lf 135252682399922) (lf 135252682399922)) (node (lf 16980353243) (lf 1099000916034355242) (lf 16980353243) (lf 16980353243)) (node (lf 2056439) (lf 765688905285812236) (lf 2056439) (lf 2056439))) (node (node (lf 13745439023113) (lf 131951059927056) (lf 972886384317087812) (lf 13745439023113)) (node (lf 96718788228421268288241696) (lf 981894675970031688) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040960235) (lf 1004418178778546244) (lf 16040960235) (lf 16040960235)) (node (lf 3375389) (lf 1098997065730392076) (lf 3375389) (lf 3375389))) (node (node (lf 8117414157133615939724) (lf 819740897712635932) (lf 1098999263142936668) (lf 8117414157133615939724)) (node (lf 15772377291) (lf 107764957872136) (lf 15772377291) (lf 15772377291)) (node (lf 16443662547) (lf 1062972122370768988) (lf 16443662547) (lf 16443662547)) (node (lf 3293509) (lf 990873288862040084) (lf 3293509) (lf 3293509)))) (node (node (node (lf 5033385995) (lf 3473789) (lf 990885383489945642) (lf 5033385995)) (node (lf 11068532865973856059404) (lf 113255335444524) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 135804116164807) (lf 118757188689940) (lf 135804116164807) (lf 135804116164807)) (node (lf 70926889558125) (lf 118759872757768) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 5570224147) (lf 14362894422) (lf 1098989367538040888) (lf 5570224147)) (node (lf 67623924949019) (lf 138550679928886) (lf 67623924949019) (lf 67623924949019)) (node (lf 942183) (lf 122608163455032) (lf 942183) (lf 942183)) (node (lf 8657969217) (lf 972870987395973132) (lf 8657969217) (lf 8657969217))) (node (node (lf 1269787) (lf 864774695634173976) (lf 990910678431400004) (lf 1269787)) (node (lf 11953868501719538221060) (lf 131955220676686) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13429734148749317144620) (lf 1004418178912763974) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3309863) (lf 1098959680723795988) (lf 3309863) (lf 3309863))) (node (node (lf 1319067) (lf 100066027552796) (lf 1319067) (lf 1319067)) (node (lf 1941725) (lf 129755190755336) (lf 1941725) (lf 1941725)) (node (lf 13724936103172250681428) (lf 846753699786227720) (lf 13724936103172250681428) (lf 13724936103172250681428)) (node (lf 3490127) (lf 14495973414) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 155659) (lf 3162467) (lf 118760543928358) (lf 155659)) (node (lf 4362346521) (lf 113260167282716) (lf 4362346521) (lf 4362346521)) (node (lf 1974479) (lf 882782499154460684) (lf 1974479) (lf 1974479)) (node (lf 16577880247) (lf 990873288056143880) (lf 16577880247) (lf 16577880247))) (node (node (lf 9887652990688889487364) (lf 13087473688) (lf 7748515314347014651954) (lf 9887652990688889487364)) (node (lf 11289668611578869858322) (lf 9297978763947629002798) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 51133398278219) (lf 122608700391462) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224653533) (lf 1062960569982205960) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10182981046451145187346) (lf 864770297587662864) (lf 8117450201319434911804) (lf 10182981046451145187346)) (node (lf 68723570860077) (lf 131953878499386) (lf 68723570860077) (lf 68723570860077)) (node (lf 7986815079) (lf 134155384815672) (lf 7986815079) (lf 7986815079)) (node (lf 3211529) (lf 1098955282677432332) (lf 3211529) (lf 3211529))) (node (node (lf 51129237069837) (lf 9297996766251510611992) (lf 9003002008747719229510) (lf 51129237069837)) (node (lf 127007486173319) (lf 9298276025712291807322) (lf 127007486173319) (lf 127007486173319)) (node (lf 16175194287) (lf 1098989367538212938) (lf 16175194287) (lf 16175194287)) (node (lf 3277107) (lf 1098959680723943444) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1006706695) (lf 3342701) (lf 7231925411090868355114) (lf 1006706695)) (node (lf 10846928735012479320070) (lf 837769590141796396) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 102158438020455122562727954) (lf 122604942589964) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 140754200477940) (lf 118758664650760) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 9731956875) (lf 548908) (lf 1062947375842918450) (lf 9731956875)) (node (lf 16443138197) (lf 7084387493895012302902) (lf 16443138197) (lf 16443138197)) (node (lf 9224371956933029609626) (lf 105014769418282) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007735) (lf 666609713215078412) (lf 1007735) (lf 1007735))) (node (node (lf 5838921751) (lf 105562780467216) (lf 990910677894529084) (lf 5838921751)) (node (lf 1564735) (lf 1135012667535818816) (lf 1564735) (lf 1564735)) (node (lf 13282160193960349040712) (lf 122608163815484) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3178773) (lf 9002893890470824935436) (lf 3178773) (lf 3178773))) (node (node (lf 121508719730843) (lf 10201235480) (lf 8707854110164899299410) (lf 121508719730843)) (node (lf 14564270277) (lf 122605478772744) (lf 14564270277) (lf 14564270277)) (node (lf 1974511) (lf 14497079400) (lf 1974511) (lf 1974511)) (node (lf 3350935) (lf 891794097059708948) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9739988966106397196292) (lf 3375481) (lf 9002857878166480322602) (lf 9739988966106397196292)) (node (lf 129205167022219) (lf 963875879145439276) (lf 129205167022219) (lf 129205167022219)) (node (lf 51132995510293) (lf 846758100181942292) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980599003) (lf 108856349229064) (lf 16980599003) (lf 16980599003))) (node (node (lf 1224996691971784712) (lf 13087752250) (lf 990899676335603768) (lf 1224996691971784712)) (node (lf 66524816023607) (lf 113261912113206) (lf 66524816023607) (lf 66524816023607)) (node (lf 138553297944732) (lf 882810542271004722) (lf 138553297944732) (lf 138553297944732)) (node (lf 2023663) (lf 882782497342275596) (lf 2023663) (lf 2023663))) (node (node (lf 31338296188937) (lf 9298239956233342550032) (lf 9002902928456405270596) (lf 31338296188937)) (node (lf 17248559293) (lf 1135017065582329928) (lf 17248559293) (lf 17248559293)) (node (lf 16040943787) (lf 1004423676336767044) (lf 16040943787) (lf 16040943787)) (node (lf 3490077) (lf 1062926485121990668) (lf 3490077) (lf 3490077))) (node (node (lf 270359) (lf 85767544471580) (lf 270359) (lf 270359)) (node (lf 8634058124478159274122) (lf 111057050353672) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846315731) (lf 129757338239080) (lf 16846315731) (lf 16846315731)) (node (lf 3227975) (lf 93462246801446) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11476770955) (lf 3383707) (lf 846774590507515954) (lf 11476770955)) (node (lf 61026049777679) (lf 131948912214060) (lf 61026049777679) (lf 61026049777679)) (node (lf 9076798002144061571270) (lf 105013293416468) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727329235005) (lf 1098981670956531720) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10134659219) (lf 16107724912) (lf 1062964968028782648) (lf 10134659219)) (node (lf 103916399648939) (lf 7600923351756606799930) (lf 103916399648939) (lf 103916399648939)) (node (lf 106994141370981130044981282) (lf 111057050353720) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018097) (lf 6936777489418304241676) (lf 17249018097) (lf 17249018097))) (node (node (lf 6107144219) (lf 1134990677302935576) (lf 990899677141106756) (lf 6107144219)) (node (lf 13423386818) (lf 14630469716) (lf 13423386818) (lf 13423386818)) (node (lf 139104396091627) (lf 108858631249990) (lf 139104396091627) (lf 139104396091627)) (node (lf 3309867) (lf 972870987932844052) (lf 3309867) (lf 3309867))) (node (node (lf 1826977) (lf 7084387479601361141788) (lf 1826977) (lf 1826977)) (node (lf 14832672909) (lf 134148203995144) (lf 14832672909) (lf 14832672909)) (node (lf 139104933028083) (lf 945832893064773640) (lf 139104933028083) (lf 139104933028083)) (node (lf 3277139) (lf 134148203675686) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1597575) (lf 3309923) (lf 1062964968028782630) (lf 1597575)) (node (lf 12953329821) (lf 1134992876326518812) (lf 12953329821) (lf 12953329821)) (node (lf 1974417) (lf 909804096918732812) (lf 1974417) (lf 1974417)) (node (lf 9150697582724241866934) (lf 93461307244552) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9731940491) (lf 878304192388087836) (lf 8707746006181656166450) (lf 9731940491)) (node (lf 12550856883) (lf 9298023799943902789678) (lf 12550856883) (lf 12550856883)) (node (lf 67626072694859) (lf 122609103093798) (lf 67626072694859) (lf 67626072694859)) (node (lf 139104664527037) (lf 1062964968028782600) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 86321931657363) (lf 7084369458605781860368) (lf 7453376421863937851452) (lf 86321931657363)) (node (lf 68723839311901) (lf 900825484228100160) (lf 68723839311901) (lf 68723839311901)) (node (lf 7986798631) (lf 909830485197799484) (lf 7986798631) (lf 7986798631)) (node (lf 3178765) (lf 972880883000770572) (lf 3178765) (lf 3178765))) (node (node (lf 51129237020685) (lf 105563317338136) (lf 8117513259410799607882) (lf 51129237020685)) (node (lf 8486430125394151096454) (lf 9298276037806919712880) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911023) (lf 990907373118521426) (lf 16040911023) (lf 16040911023)) (node (lf 3424567) (lf 8707709960891962720276) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2617368583) (lf 3408241) (lf 882798990016839722) (lf 2617368583)) (node (lf 1400875) (lf 963870381587218476) (lf 1400875) (lf 1400875)) (node (lf 1089990970954113218) (lf 1098955282677751820) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 140754200461528) (lf 97860293378056) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 13892706443) (lf 878304193596047406) (lf 891816085010481208) (lf 13892706443)) (node (lf 134153036513428) (lf 9150422830154240180278) (lf 134153036513428) (lf 134153036513428)) (node (lf 51133398294557) (lf 1004411579963850794) (lf 51133398294557) (lf 51133398294557)) (node (lf 974943) (lf 7305577262904345001996) (lf 974943) (lf 974943))) (node (node (lf 14429659287) (lf 109960827043856) (lf 990895279094595644) (lf 14429659287)) (node (lf 516143) (lf 131954281152576) (lf 516143) (lf 516143)) (node (lf 1925227) (lf 1098983325056270396) (lf 1925227) (lf 1925227)) (node (lf 3293461) (lf 909804097522712588) (lf 3293461) (lf 3293461))) (node (node (lf 121508719763613) (lf 117657945423896) (lf 9003074072938827055186) (lf 121508719763613)) (node (lf 12175328519692063694914) (lf 105014769303560) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7986913395) (lf 129756868477023) (lf 7986913395) (lf 7986913395)) (node (lf 3473729) (lf 972892978165727252) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9740205143287027277830) (lf 3506553) (lf 882798992432857130) (lf 9740205143287027277830)) (node (lf 128655344099466) (lf 1116998268757737516) (lf 128655344099466) (lf 128655344099466)) (node (lf 12618104422856248672326) (lf 1004410478975811604) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16846250203) (lf 120952453529608) (lf 16846250203) (lf 16846250203))) (node (node (lf 10805715085) (lf 13825064995) (lf 118760543928376) (lf 10805715085)) (node (lf 1405189058732695606) (lf 1080963973643927606) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 778319) (lf 1004423675128807474) (lf 778319) (lf 778319)) (node (lf 1958079) (lf 118756651352076) (lf 1958079) (lf 1958079))) (node (node (lf 119307280507029) (lf 7084252369413516525592) (lf 909834883848290372) (lf 119307280507029)) (node (lf 614467) (lf 136352864600136) (lf 614467) (lf 614467)) (node (lf 9224444023324234301610) (lf 1062957271447494724) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3440927) (lf 81367618863124) (lf 3440927) (lf 3440927))) (node (node (lf 221207) (lf 1134992876326191132) (lf 221207) (lf 221207)) (node (lf 1663117) (lf 14497079304) (lf 1663117) (lf 1663117)) (node (lf 2007157) (lf 1099008064269221996) (lf 2007157) (lf 2007157)) (node (lf 3162443) (lf 1098971775351734310) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13624369291) (lf 3506559) (lf 990889780730855474) (lf 13624369291)) (node (lf 16040452267) (lf 1117010363385823276) (lf 16040452267) (lf 16040452267)) (node (lf 9076798001593970114710) (lf 1062930883168428052) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672658288700) (lf 990899676335603720) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14161207443) (lf 5756068777307456864272) (lf 129756868476984) (lf 14161207443)) (node (lf 138001260109995) (lf 9150449853951027707962) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990891) (lf 14496030776) (lf 1990891) (lf 1990891)) (node (lf 3162371) (lf 801717706465624076) (lf 3162371) (lf 3162371))) (node (node (lf 10537361555) (lf 95667712540696) (lf 1098986069003403332) (lf 10537361555)) (node (lf 47834057990151) (lf 16643981396) (lf 47834057990151) (lf 47834057990151)) (node (lf 1957999) (lf 1098987168514957382) (lf 1957999) (lf 1957999)) (node (lf 3440941) (lf 7748434233061047418900) (lf 3440941) (lf 3440941))) (node (node (lf 1826971) (lf 8855274910680699322396) (lf 1826971) (lf 1826971)) (node (lf 61028197556295) (lf 105012756004876) (lf 61028197556295) (lf 61028197556295)) (node (lf 138555110105330) (lf 1062926485121237000) (lf 138555110105330) (lf 138555110105330)) (node (lf 3490135) (lf 118759872757798) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 106662426919046) (lf 3228009) (lf 120953259130918) (lf 106662426919046)) (node (lf 864779649611399312) (lf 136349911810076) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 63227757764691) (lf 1004418175020449804) (lf 63227757764691) (lf 63227757764691)) (node (lf 70926621122617) (lf 134148203528200) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 1171471) (lf 10469531676) (lf 909824988243640370) (lf 1171471)) (node (lf 16308986035) (lf 11677630510) (lf 16308986035) (lf 16308986035)) (node (lf 121510733439179) (lf 122610311200806) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445872513900345131196) (lf 129756868476936) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 85772108734610) (lf 9150404794865009737744) (lf 8707755018878469062716) (lf 85772108734610)) (node (lf 139101174472891) (lf 9298059838636526469184) (lf 139101174472891) (lf 139101174472891)) (node (lf 135255904018630) (lf 1004418178241675324) (lf 135255904018630) (lf 135255904018630)) (node (lf 3293453) (lf 9002857861673805905932) (lf 3293453) (lf 3293453))) (node (node (lf 85837127537679366701088780) (lf 900803493995544600) (lf 1062960569982451786) (lf 85837127537679366701088780)) (node (lf 57729259987013) (lf 14497079391) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129856946281) (lf 1062964973599031378) (lf 62129856946281) (lf 62129856946281)) (node (lf 3277113) (lf 7748515297854340235284) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13355901063) (lf 3506545) (lf 93465468141610) (lf 13355901063)) (node (lf 58827831877675) (lf 864793387331960876) (lf 58827831877675) (lf 58827831877675)) (node (lf 8929206034056095482002) (lf 860280997248581652) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389615707) (lf 945853783786012680) (lf 8389615707) (lf 8389615707))) (node (node (lf 7600842263877932630150) (lf 1080971124630487086) (lf 990895278289027128) (lf 7600842263877932630150)) (node (lf 65424633258023) (lf 105565330604086) (lf 65424633258023) (lf 65424633258023)) (node (lf 1567303803656110108) (lf 1004423674591936554) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 2105591) (lf 8117234002149041668108) (lf 2105591) (lf 2105591))) (node (node (lf 14429642887) (lf 9664364560) (lf 1098981670956892220) (lf 14429642887)) (node (lf 1564847) (lf 9298239982621621616704) (lf 1564847) (lf 1564847)) (node (lf 7315742763) (lf 909834883244310596) (lf 7315742763) (lf 7315742763)) (node (lf 3424537) (lf 9002956940865608237068) (lf 3424537) (lf 3424537))) (node (node (lf 121508719730829) (lf 136349643374616) (lf 129756868477032) (lf 121508719730829)) (node (lf 99740291233317385788735498) (lf 4228317192) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8255332403) (lf 134155385634932) (lf 8255332403) (lf 8255332403)) (node (lf 3178821) (lf 990910675210174484) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2885787659) (lf 3375485) (lf 990910676686569514) (lf 2885787659)) (node (lf 59926403964941) (lf 981894675969933356) (lf 59926403964941) (lf 59926403964941)) (node (lf 135804250415315) (lf 945860935041040404) (lf 135804250415315) (lf 135804250415315)) (node (lf 2072701) (lf 882808885621522440) (lf 2072701) (lf 2072701))) (node (node (lf 1543675923) (lf 688163) (lf 1098987168514752568) (lf 1543675923)) (node (lf 33539064487979) (lf 119858981978166) (lf 33539064487979) (lf 33539064487979)) (node (lf 843877) (lf 1062972119552196658) (lf 843877) (lf 843877)) (node (lf 8658067569) (lf 1098955282677284876) (lf 8658067569) (lf 8658067569))) (node (node (lf 972865490711134356) (lf 9150287705672744402968) (lf 8117513256112264724548) (lf 972865490711134356)) (node (lf 1663171) (lf 13825114190) (lf 1663171) (lf 1663171)) (node (lf 68727060930661) (lf 1099000917779185732) (lf 68727060930661) (lf 68727060930661)) (node (lf 3162407) (lf 945837291111497748) (lf 3162407) (lf 3162407))) (node (node (lf 778263) (lf 6863008536317934354460) (lf 778263) (lf 778263)) (node (lf 15906463885) (lf 122610311200776) (lf 15906463885) (lf 15906463885)) (node (lf 68727597867093) (lf 76968364179464) (lf 68727597867093) (lf 68727597867093)) (node (lf 3293515) (lf 1098976173398310950) (lf 3293515) (lf 3293515)))) (node (node (node (lf 15944059559947) (lf 878301992559493136) (lf 7231970451485188653106) (lf 15944059559947)) (node (lf 1433745) (lf 16107044908) (lf 1433745) (lf 1433745)) (node (lf 136903761928345) (lf 105014769303590) (lf 136903761928345) (lf 136903761928345)) (node (lf 139105067245805) (lf 118760543928328) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 7748434236364146507923) (lf 83572547584016) (lf 1098999263142838328) (lf 7748434236364146507923)) (node (lf 9224227824150620029082) (lf 9298059835337991585850) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315726437) (lf 122610311200824) (lf 7315726437) (lf 7315726437)) (node (lf 3227907) (lf 882782497342423052) (lf 3227907) (lf 3227907))) (node (node (lf 12550627475) (lf 7600878297068635340824) (lf 8117513257211776352326) (lf 12550627475)) (node (lf 98531217821732469624815622) (lf 1135043453861691476) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584210991) (lf 118760812568650) (lf 7584210991) (lf 7584210991)) (node (lf 3408175) (lf 846758097833099284) (lf 3408175) (lf 3408175))) (node (node (lf 1564815) (lf 864776895999770652) (lf 1564815) (lf 1564815)) (node (lf 13893198023) (lf 801717705861644300) (lf 13893198023) (lf 13893198023)) (node (lf 8121147447) (lf 801722100888010760) (lf 8121147447) (lf 8121147447)) (node (lf 3490139) (lf 1098981670956531750) (lf 3490139) (lf 3490139)))))))
set_option maxRecDepth 524288 in
private def p36737 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x215442952b5a56a4adc0cc819b1bb94ade70781951be54ad67018de7032e39a2959cfc922e611248d852b18d7e1b1c34e52af86a600ac088925f06d510ee2e9843aa55b292450289f9060e2752955c4db0c220e1423a52a99ece4064224900ca54f3e648968449222910ee07e843aa54b266c4c6830712d94a8e78a8eb308923c42948c35f0aaa13f2524d29114ae0c2452442ff86760bfa950c1e703e2056a09dc43d086e04ec23d84748ee314fc02f84ef048a20643d78770a53f07bc0fe815aa53b4a4c10981f103894a6e079843ca533136c2425297854a007c124818306014a5626c84db086d0a4e1128292a527084c0ad5291861a0c4c57b4b2d942a2c1c1848b2ca51f0d84079843aa51b194417f4e939d361114749528b8dda0d42944c36108754a1e28880350a620154942c8230e27202c3894eb98672086c19483508efb3ae43be45bd814a09ca28bc5170b7a0afc27782350e162062941c215064a133493f430186760c02940c33b0ca20c0293fc17b038d49f62aa807904ad49ee9369274a4f3140c29852778b2e164c27e436786a60d9a93ac22300be091a8c3d18722d20e8c8a3476b84be1daa8c3c3a50742461a939c9490112287a938cf07029a3af2937c3a50a060daa936d2090e2d49ae36386bd0c6949a6014926282bb079c0f8815ca4cf0cec2e285c905f949961118069048d498e283836c8ed7141c29f83530446017c01482470ed60db23e3c80b0f8d49860f381f102c51cde4058736a4bf1f2439cc7af0e71497674a8ea7088e39da92dc4f109e6197292cc57f066e0294138525790c2218c41b52558afe158c2d452538dc20d1a928c5050cda15aa927c1650e5d493691a86e90db11e261ae84dd09b60e6a0b2c85b0f1105860b081e902c9492e07e843e85830cd41605249804a0da402892478e1e1f02922c02506d1490e1ae803d017a0e6a920c4db23ba007c0bb8202a47f1ec491ec86f0ef91d264318748a477086c91cc13702c548de75c87e2a46b193432584fca467076406652318012007a917c1350436058a916c64902ea0baa915c33b0cb2162436c41cb89b20cec32d86d8839307240f381caa43313bc90c856aa453114c0718112a44f146401d837e8e1f217438746378ca21b62319c6370d7e18ca912c6eb0d39488e1e890cca4430f5c783521f8b7641d290ec66b0ad5486e3e587bea433209c42d880ea42f14f42b352158316044a909c21302bd48461b4856b241f1f0c415c84d1055480633685ea8ed748043b547038e06211c2f5520d8c2a050416447d78fae480642d87bea3ff1424015845306d947f622580e5022547d633b80cf10c2218c392473590661cd28f7c09323d71f5c42d871690af1d0c4068856a3cb0cd409385ff0586189c3b4c79510de213a2b6c06f013915a62b684e10ad11d8629e856a8ebf3dfc1598f8e8dfb0acc1538f7c86df196417e400981e203bc1014007814e011c02480a500120dbc1f280250046001c37e83eb1f4d1bf601282b505560fac37e47078f12216c42146fda2f2434c84b900b0c42479237cd1ff0ebd001e01280231f4a001c8fa436fa3de47ac1f1802100463b0c15a8edd0e0e3d4a004c0a50092029c004836e8d4f13742cc840a8d4b1a9435e86a680131da41f280250046002400186f907ae3e7429e83bb0fb21bf43b0920f1eb547a609a815a8df3009415582b1056a002400186f9201a0f5c907920122b51be627f800900061be47f88fe31fb619b431083d70b7647a480146f989fe00240018513241e1d7c3b086f90dfa206c3ec85310c420f5c8fe90c88ed31da41f2802500463e9401291f5856a45da3b4c3e523e91c2e38587688fa3202c3e851f5804a008c7d28007855643440038005000242548fa900886df029402480a706de48428f8d1f10ed53ce635d85ab10da3ae6437883486df00840118009000647ac1b78f39056a0f4475c920d1d5d3ce6004800307a23b7c79c920da41e480629e83bb1da71d8442e87d886df0d6c0108ed3241a0dba769c2ab05621c1c27f800900063b2c7668ec907a2188433685bb1da647a62f2853d23d147ee42d87d68e0f144c907875f0ece1be4383881b0fa248048fd5211808e47be012802123de47aa3e5c6f90f95483e00380010a2608ca906c02100460ebc75e520b8f9647fe42d881aa3df47bc76751eba3d647fa904c85b0ed5481e3e687d8a40b04dc10147a18e161e82901c79b05b11fbe38187eea4030024000851106f9207637e881ca3ff008476d478f8e061e3a3e6c6fd0f9947f629e83baa3f70d6c28085310c423c041d4836ea3df009401080231d6a3bfc8f782b523ca188479751f98fb621343f651f786b60dba8f5c0210046001c002800123d63b0415a8f0b1ea247d615c85bb045e0a4c3b0885d0f1547ce2b587d723e3216c41351ef9d6a0aac77851ed90ba1d828f5cef705563b028f4c84907761f7e38387dea3cf0d6c1d6836ea3cb001c00082b905b2478411751e390b61d7a8f0c75f10b61e6a3c6c78d0edb21343b651df8a2614c2394c83d0e51477609d813f003d476e09e8139003d47660998131003d475e05280ce83c307840ec864105da19e43d1886f10bd0d261988348a3ab0e64206839aa3a707a40f881c6a3a307ac0f981c6a39f113422090f09cff0e7c1d28e7ea39b1b1435e817b05fd) (ReplayFast.packedGroup 6 0x20d492c936701994dde35f86c70d454dd62b593738e4220ba9b8c6e106164c8a9b7c60d0db14db62c283fa8b9b173436c536b8b0a09c29b4c21724fd4d9e12f85a8a6cb16ec40753638fbe1d6a9b0c65906014d7e18c8f1ca6bb02942bf9228a6b705b418481a2a4230c5c90852e9a5d203329acc0a501994d5e0b693558c820bb29a9c54d04a5481626d9204a6a31b849a7c3490cf24d3642387b2a697045c00f534984720bb29a3c7e710314d163f9845aa6870134067530982fa4c22990c57f26414d06044933ca6431b9c990533f8e7e1c9a99ec0a50472033499dd259267348f4391533783f2056a99ac74302a94cce8ed82caa66302b41fe532f8ac648a2996c65b09614cae301812f08b54ca609a82c8a5ef15f497b5327814e0ff41d185aaa64b0294991c34925fa0332151c65502fe0a8c1815321a6024c7e97885a8a63b1d243aa531b8cf21d463a8886aa63305d432482eca62f068c96fd2df01994c5609a82caa62708dc1385233a466068a988d2fd069148463708348818f1cac3a79211018d4c3e0be84aea61b15f41fd530b82de12e424ec63f09394c261e084aea60f0f1403d52ef8c8221bc2bf8239106a48f43d192ef04e10786320867903c2217c91e8270a60b0f04981c1870cb612ba2d6c1070341169e2d686ab0b4d4c0610592ff8dce0d2297ec72b0f714bee1a4826925f31de43db52f7814e0fea97ac83b0b554bce2be837307f94bc63dd88408e871d0c3dc52ef83b20bb2976c16f0c7e107424d521da43a033a974c7e30e454b7e394874ca5871fbc3e252bf8fd64ba2943c63f0935495e92b8678a4df07e40b152638136070a92ac36924a71f1c3ad52498e0a1d6a922c1e5103148a606685a9243b1cb4420521183b2068a8f2c50925bd475605380ce90f31dd413248778cee141433c477184461dc209dc361027521d61a992108a2f088428b487387464a1a438c353249121be36f925490c70b448f248618a0a487242ec4d32585216e19f92be90ab009493745bd866e16f2426c33124a520f61a99262901b0d4c922480b805648a237ec2b10df90a3e112828e86970cc41a54271866e09c2123c223048d09161118244877f0d5c1df47ff8422475a1bcc35506f10dfe1aa837e85870cd41614235844208d2118c221046108ce1108232845f08841174273866e09ca1ddc35707750a56112829485230894148434786620d1a1a2c33106890d0e19883428f7b0d748ea436986a60da21b2c35306c90db61a9836c885b0d64216437b86aa0dea1bec35506f90e061aa838088570d64215449d89a612721fdc4d707f51d5e3de87568f771ef43dd47ad8f7a1eb23ccc7bd0f311e1e3de87868e8b1ef43a2472d8f7a1cb20f2c80d03c91d3e406874e8fcf20343f347af901a1ffa395c80d0e551d0e406874280231ebc00847218f5e1c8238ac7af0e291e4e3d787928e0b202c382471f90161c7a41dc83d10751e0e41e87828ef320f43bc47f390aa1fca3eac8550fa9211e43188608ff7218c3fd47a590c61e923bac8630ee9205643788148e1321bc38447f990de1fe23f1c86f0fc51e8e43787a28f2b21bc3ca48339066211a403c833100d1e7e419879e900b213440247db909a1f6a38dc84d0e35161e42e85868f3b21743ce480f90b6203a37bc85b0ded1fae42d87ea8d7721d435d486d90f21aea418c8710d75206643b86ba902f21cc35d481590da1aea2c3c8310b0d13be40a84ee9027204c2774811902213ba407c80f09dd1d7640c84ee8eb7205c27741e58eb607923acc75903c91d5e3ae81e48ea71d5c0f247098ea60792008c70900211c1638280108e031c0400846ff8dfe004237dc6fb00211bde37b801085d30ccc17442eb86660baa176c33305d9126e269849a88af135422b445989aa116222dc4d508b50ff626b83fc87730d5c1dc43bd86ae0ef21dbc357076d10be1ac842ea5830cec960528b86724a2a946c33b25194a0e04d9282a5370d8494d52658a8a4992925c5d3249547fe1a991fea45b0ccc916522786aa489a1b7c33b06dd09ee19f827a8817137420544a989b212a21e7c35f079d0b1e19e82c685970cf4165443786c210da181c33b06050bf619d82fc85f70cec17d443f86c210fa21cc36108710e661ae839888ef136c23b447589b611d2239c4db08e50b1619e82c485930cf4164439b86ba0e6a1cbc35d072d0e4e1ae8392872b0d741ca443d86c210f2237c4db08dd11c626d847086a30ce41a844b189b212c2256c4d9095912ae26c84aa895f136425752cd88f64b3294ac3612529483619e920ca5d7038c149924f02254ba642185e88e7f215439f52e79d963fb412f8fce8eab1d540f252e580560daa971d25f06d51fde40687f68f2f21543cb52e1a5ba17a296fc5e906d64b763e38848a553038c9574f5f9ebe4aa296dcffd1fa2097c76652d984ea4b5e0398254a5ab1cdc424456f8ade13f2969c6510c960a92968c0b9016a007a1b5c35306d54b3e967844b088e3e82967cfb708a6457221dc36108753d7e9678f5f08a64012967c44b088e3d6a966c13725554b2e1058309259305b40d052c78896457a962c453089645823a8c7bd0ea1067e0d08261033d4b0e0ba8649083a126a960c65105f94afe12582fca57b136c24052bba2d23f0422791b8a573162c2c484fca56f0cf409a82c490a7)) (q (ReplayFast.packedGroup 6 0x1a7c19e86d30056114c60d8d9b0b7203946048bf70c5e3304695825d0cda48045478843150a51a41678a3c9813302454bcc7b24012a3e19e833f06722a5ca138a8e98371b142ac86cd0d3e1b4c310862f192216e460d8d1b17ee19b465c825d1509324622985e918f751bc4244c75855a0aaca398bb128e231ec6d28d0d289e11246e88bed186b0534a3b4a49855a29246eb8c3494930aaca398bb106761b1436983390bae51d46488c751b3e00ac22980e50b72341c1538d310c5e29246e54c918556324460282a703da07d460481c10bae0cec36286d3067230ac3178621255951de1d292ae9493188452485e925aa044aa3ac5d703f60cec36281ed0da60ce415582a718a634446748d510c5e2f1c0ad8621029a4a92a39d4730a0214246a85473a8e2140c1568dd0a8e30ab46ad546f8f8e47faa36c36d241e159aa27c0dd289d51ae019814d009d480622585b9240151a64ba822106760cf419c8a31147e08a4121880ea8cf00cc02a5465888e17a2a31c6210bd15186224836c9baf32446eb545f81b2505a430c53f10c15176030848f0779516e1d19432a8b3014c942852ea8af515c01280211819515e5e38029174951561d791f6a8a714442975207a40e0eea58ec5c725112aee55d82d11639514627b8258a89f039419d833d17620a942e48da4a89b017c0308cb3285234f2a25c02506d6491c02954498fa21d6aa23c0250f921f0438a881d00aa0b4493c544585a20b4c51854438f2e1d4aa20c3a524f150fe6488ba4a87b215c0a9543ba81e1df42de5439906617a2a1bc02510e550d624f8436a553114c9545433806a0152a18c035029a0152a17c05f011d50a619d833f273b155403c8258a70b1fdc40c4ca9a73a14c2652c53f101d328626b80ad03c923ee3e686fa91f323e416788fa993733e46dd86211b5d324619f83390b6203641444c8ba70a0682644c6190915321608e848a86f314441bc4c8180d215141de4c7f80c2024a584c309062e2c2261dc5c70bed2ec619d833d13af03f42e982a492f32cf41688ac092eb275c5fb8c7f190a0cec362833d0da60ce4650897518760ad415582b1195218bc6408c890c424ab416f8ab7023a2bdc16692a492eb275c5fb8c7f190a07ec19d81ed067a0ce4080897512f20ab41598c8119120b7c5d8815b029a25ec4b282cf062a4a942fa898e92f3040465089d717ee31fc64281fb06761b140f686d3067e32a431786211762056c0a6897912da08e44c649758202275c5fb8c7f190a07ec19d81ed067e0ce45d8815b029a261c4ba823912cd2fde19d833f283d275e64281fb0d8a07b4369833913ae0ac41598c3b19522fdc650862f0c422ec40ad814d13352fde6508bf713ae0ac461d8027056632a41538c81190a1404310942908a6326c64591f707562ec4648814d10e5275e5fb8c85067607b40fa833d06723224652942f056a30ec0e08195138e27244e582cf06164ab42fa89d6a85f2fdc6448ca5190a0cec36281ed03ea0cf43698339285e30ec0e08195138e272c167862f255950be6548bf7194a321436286d3194218bc310833b06724ab4a17811d12d93296130825b194950be19e8339285b295c1668a3a994b329463f942b86760cfc9a954298b76038ca1382930f22059439b884302220b4c2f45427859e0b34a12c11125aa17a2a11c05f0125508616f853f24e9507e0378250a83b0e8c288941b806a0dfaa0cc39f0a2249e2a0bc33f06720a22a0ac45d251d504e2e080ed085950462dd85e8a81f15fc2d4540d8666190440a53238dce174610893228b9b17442e6540b8c8219e2a04c6f70e5e0442a03c0ad26d9501604d8215038d500e019802500aa491c1b35401830e196c25653ff815e02c400f52fda5fa0d2a9fec16d0c820baa9fdc31904724d5a9fcc1290bfa116298dc31126354fde8ed801f05320b229fac57d0b5148c60379230a7e712e425b8b78a7e30b4409385ff05854fbe0cc819b1d794fb62b1867ca7d7050423b4a37824e04a451b53e982ee07029f3c0fb01ee080a9f2c17b064207029f1c33b02f6080a9f0c17b06010f1e0be83c7095d4f7e0269380a7bb085c9455307816e4c1a9edc14304054f6617693d506914f5e17693d58f4a1eca9e8c06f27a14f4e9ca8368a7a3153412a53cf8afe0c1c11c82670ee61de491e87b704e2074497f53cda47e09c29bcc32526f14f2e0bd928ca7931ec41a5537b902a4dea919c2090e561d3c91953c7a6fa03329e2c03304694f0e0268154a783154c12b53bf8c7e19e29d4d3a903414ef609c82c4a777029490e886ea77304dc23a479985821e6443641e1847207829dbc36106be12aa9dac23924b24e9c17653b3847249629d8c3c9030a12ba9d7c6df0412158c9a2c08924511f969a287e4a75b1d5c3f453ab8ea2068a9d4c74f0f554e9e3d2877ea63705b4320931b03454e9639f8752a74700cc2899248a7431d4433b539f82de126a9cec81d10214e6e1fe83fb0a224d8c1de5399811e4e5e39087c88edf1c143b753958a624e4e40e87c0a66b4cd41a553918e7e1ed41a5538f8a3a0e629c6c74903454e2e3268256a71308dc18053878692068c9c2c74f0f714d560b69354a70705dc0bc801ea6ab0c449aa5381824e05529bfc17d038d4df63948758a6f720d42d4537982f64a029b3c57f014a1fa43f1872d0f0e) (q (ReplayFast.packedGroup 6 0x26246c4806106ea136c41e87c90e721c8404982611a5e06f463989bb021a367406e84388c3f36cc6aa83e9185e00a44c48d8900c20dd4283853d16da2e8c268865f23fa1a646ea9427107a1efc3e287c323f620cc41583bd28ee15942be8d05295e36742dc84970bc617f430f8f38a95f36cc6aa942706ea141c5b68361296617aaa13c453088e52d463951fd8cbe36cc6aa80291312362403083750a0e14f42ac8b6d0d961b0c697869f04c252642b58d9d104e20b48fd87c7077a107441e4dcf8cd62dca6d9d4551b6528461d491f68e071c0c3e2437586ea30bc1f58dce86eb373c4c48d8903fa1b4426c837507ce370c1f18d5529323674247869b088231cc6828ca305960abc56982b919b51a6e03e81ef03ee136408081970386123c2228a1086eb373c6ea94271b861a6ca498d9d0b720dd426c83ed1aaa00a4284844706da1f1441985eb0cbe52ba34dcdd518e6009ca5e8d9d0d361cd43e291ff296d1a6e07294bb004e136408691fd031634bc34d84cea97b52ec26d84d9087203741f681111aaa1cd43e291fea977114ca5bc3ed1aa9509e6e7942707c652d44c48d89091e37546aa844d09b22dbaa13d29f06e9218612f886094e713dc21f498989b613644c48d9d09ba29cc1e780190871330ea1387c894e726246ce84f7252926264c483d7185d2626a528cc3131231cc1ea8dcf04be52dc6e194bb056a3754335844314e552ee4c48c7307aa52dc36586c3294d52de1ba898918e60f546e794a51986097c29f8359296e06f4a5d865f0d32375428283d90ad6355441684470f8e49a2a5dc4d9099d52dea5b86cb0d8652e615a869ea96f1364a57c11d099d529626c84dd1ae301e42aa83ce931326241ea8dce93132624a5789bb804e03941ac8449294a49a24c4c19707a6370a445c65f099d1096009809c86eb36cc26d8483084a36241ba83ad1ae110961e9898886eb2db44dd8d9d29723554a5b8c2f09b636cc241839d13120dd41f38dce86eb018401483590a0e14f41b487bf0f8e47eca3b83bd06ea1074212888b0eb552e61f08988937726eca5b8c2e9377136494a84f709ba136c21c8019079e36241ab84f3002a1e246b8949318e610ec66d822501ba26244dd865f099e062c013806102161cbc37b803517c952de1f48988a96b524c6ce54b389b6136421285bb1b3a492c66d49bb931226ec63983e11aaa52844d740a9815202ac37b49bb96da1364a498d9d296626ec20e89b4a96752cc2fa94b18d86136c368862f29614d369a68674a92b136c26c9494a5ab136c26c84dd07260e542788013079d265696a85ea93131b0c36889890c5e52ca4c4cdc309b226244ca895b137212e44e0499589b626524c4cdc30d961b0c26d81ef03ee52dc6978351038a0abc17f8989132b17d4a58498989b252d44ca8989061626eaa5bc4d9065626e4a5ac9c1096a26baa59c4db296312146d9536b815a4daaa56ca190112250aa55c57308312db626d84d916da52ac6e194ad17024a7ca498d9d091e11046c494af87a23552a55d4ab295b136c4db54ab87c235545b694a118e6524c6ce84471baa36cc26c83d307d20f9c6c48c2f1b9e14f40148507023a52ac26792bd0cbe1a641ce8d2f04c221d2a55c4d9023a52a62fa84cea94f0ad434e4b6d89b62db2a52d25f02194f3605685852799528e07285b92491528622984491baa52646ce549f8dce15f410892f50695527638d86fea5eb4bd43db5491a9223092a4dc4db09b216d42dc8c1f01e610faa49c4db09b2525aa48d491004a2ea2a48cc2f2922140c603949b06d61f0440e94930c32188461c82b5055a2fd460080e3255e051494c549b8d861b44a4d8bf5293a4a6415a862ea93b526c5fa84db09b20ad408c8c390872111c60f549b88a6112461c8c1f2933171c94a549781e610e2a4ac3612495524e2818bfb0a2614c4a48c3a51751523e32d818706014d3e370863f269d51b6283946ca91b16fc3208294a9170c8c94654898dde18d231bc6eb0c6d493e07185bb0222493c14a5487a72614baa42d3e725111e6601d82328b0708cc11a85830bfe1e62a41c4e9085d47f60ca91fca903193c254547f8cde285aa3ec061011d51ee2458609090551e62898033046551de0309472a8eb14441d1803506f951ce29e83baa40348040ca88490e6e47f293ac53f04be49d2a38c6510d3d51be28993c4a8d314441d18530a89f47b437d54278e7204429f5c61527d547ce030853d23e60eea9c3c6e5068e33cc3124a8b85722a2a9b8d2110e121ec26ebc40f05112ace105938695170cec19e833f15662a2c11c8a349b4b0ae46834d9f81da17042174d9b8a7e15aa698c00f0529346e1d2805499e71eec42c4cb9852a1e4c3ae4c918dca189442c87bb069530fe61f8112806f08840318037002131ee27b85f698eb0cec19e8339155e2ae418b89de98bf038c0158111249e0a4a626c21126e130fe39a87c506d9306e38587c89813139c1494af186222bc25f8c6f70e5d2a5e223836c951f210c2f24a4994920aaca398bb1054e31d45478ce9189233cc54b8ce4951f31d41538a49055a0aaca398bb112ea08845478c0d1a86314c6888bf706b216e49008cb3108614fc40785131aa12a3e4ba822106a62a3c62f8bf1189a16e42238bf70cda30fc2f5853f1086203c2898c6e951f0d4c36285590d9a) (ReplayFast.packedGroup 6 0x15060148021179514ae1f3803889d7369c3108cf48847153412b40ab8d861b44317836901560e7495e40ab9a9636fc54b8d9480a300e462e80510155067e9be80ce81cf0a9c1598c4518fa08949b2405187c2315c01483750a060e7c1b487bf23f60f9c63c947707f2018429e83bd0f8620ac3e487150f9618b45cc84b309a21364073818b02de133c32f876101122ebc01a805106fe081c094931d033d039e62b802906ea140c1cf83690f8220743e487210c5a136c04680c101ce1674209852b0c32120463440e789ba106462b837106ea0ec426d929f031e1212055c03901560f8462b40ab807231740738c3d04420d5c1ba862d0a0600a422b83690f8e0f9c63c853d0eb616d494a8c63084600e462e80e7187a08841ba862d0052140c1b687c706ae1d6c32180ab08af0e945d740ab987a088431680290a060db43e383570eb61efc8fd806107761f0440e852f187a18b45cc84d10b3e16843e0881d0f7e478c29885fb10321f9c1fe80ab015a08ca073c3e118ae0dd45d780290a0630f4110806106ae18b45cc84d100660e94073836918fa1efc3e0949923c647ec37b881d18c608d41de812b01da14c429794470a861b8c2c140e78a0200cc0108061074a0da43df87c123c647ec40e823504660ef41dc85310a5e17fc056857f0a8618749a383fc80730dd42688d8901ce31b462e8b9918fa0d5c03085011aaa315c014844d06da1efc3e487c123c647ec38a8721103a18b401c83bd09d615042a18c3d175e00cc1d281930dee49e402a82350256186c310861d1996054a01cc62d089a1404014836d0f8a20cc3df87cb06ae2e6426d84d109b2123c2498c6306c2492c62282250b76504430d861d101e15041da88190fee191422b8459073e00e41be464589b613745b1462d8a2630f2075c6c30da23752073cb5d1b12039c075949326ae36fc36586c309b23654221848f07c61a746e78db88b0352846df40eba6ae3602073cb5d1b120dd4a498b7106a6140c01480e701d635ec6c884410b720db43df8491101e08941558cd28923144c64b40eb86ea140c1a9949309a201842c08b9d1b4e124422683a510aa03ac3df87c90f82478c8fd8721103a0ef40c98c990a2600cca378233280614c429785ff0afe049c30e84948b0300a4220945d0fae0db2248d49317a9063e30c941881cf2d746c4862d16e20dd4a4984e501ce35ec6d380610a7a15042a18da317aa00a4281844d06da1f0440e87c90e2a1efc3e59493173a134426e83a5031e03042d88419075a359c01a837f0a62015430d861d270a4fe20c7c44d01d600a4281836d0f921c840c983a50f8220745ce84d1011a063ca20944b0c361874018924481d70e94281802f19c5039e2748b5d1b1218b45b8802906ea140c268844106da1efc3e487cb0fd61c845a38b9b1b222f441d28491085e003c00680e701d619142c081931686338e061944a96874eb41fd41938052064c062808c8c8b136426e947519c62d0a248c3a5173600a4281844106da1f0440e87bf23c6139426886450922325c019946f0466500c298944b0a5e17fc2bf81270c3a030c062924499c70eb46b14ccb8e8a21b21bbc42706ee1bda5a3cb5d1b122dc401483750a0611041b687bf0fd634145a38bbd8556338a5a3cd8916ba2dc4220802906ea140c1b687bf0fd6341424784d919962ef41d28b46977b0aac5de4ccb9b122d745b8844100520dd4281836d0f7e1fac3e0881d09ca0e7429883750c4234141558cca96e30dd46a08d5f16e21884676548d8a26323a5b8cd5f2926351c221848f0d861b443178b7093770d5c68280ed137518b63168d4a96e313645b84495892a124c922462d8da23624361862d16ba0dd46df948d2943188467e548d9b7e11345bb4b5d9b122d72a13c3a517bd2d765ae802117bd2d766e4837500fa2d741f98dad26af1b0c36883af1bab18bc95e4b5d96ba0f8c6a74b5da6ae524c6cc85b923de14046c2806106ae111c1b687bf0fd6203c5ae8d9f23f92d76a498d9906ae136c26e8dd5076a2d729abc22523fb0aac66b51ef8a26327a6c4c2b51b11375621386f7193e00cc5ef4dc38b6236ce2a685749b133174636949918c6123c26c8d8916dd367620a91f69b135264631844118ae35566348d2fa53e1eb2682c48f1b3d336e40e852a98e716c42ba4be5a8464e5c41e4ba38c462db642988168c3f00ec28c837c86eb187c1ba8d0517ca053415a8c7293771fbc38047ad89b61eb2400c4db09b210e494a801509e61e223fec6ff0fb651da3d6c3af090500de2dd87390a120d4c40580e30bd617a4103816f291a0a5414984b909360c4409387fd10021e5c3d6875727e200dc9ab49898fe61d4a30fc375028a52c21bac9891b120dd429e8db31aaa187c6e18b6d1b3a123c2208ba3137637542dc842f001e00141de8c2f8fae20f24ddcb6d1b3a187c6e189891b12123c6d98d5508820dd45d18d9f19b626ec1578c72974714f43f687ef0fb61f141de8003107926ee6d98d550c3e370c5b68d9d08820dd401580e513752db630f8dc306ea36cc6aa84db09b20d849258cdb292631cc015844f01c626ee661883c8c3f0dd44c48d891b66355429e8b6d09b20fa461780610052187c267818b137652846399493037a3674697841d04c247bc1de49bb89b2187c267818b1b6635541f48c2f0052)))) (q (q (ReplayFast.packedGroup 6 0x20ec99380ce8b23164427e4bbd8ac61b7c2d44bb5814e15f41fe4baf80de095a5d4c6c10d921a725cec651052e0c8c17f81f105892e6e10b835097330b3c16689be971f082c04480a725be4d6a5b8c5bb05252d761cf92e494fb15343d6462d8e2a50ca0c7c0390c5a2b645b88c8f073e2d74281836b0f82207453e8c9d255e05140c7929896e7123ca41945c96e304046978c9c96bb00ac01c462d96ba18b46478453195518b63168b5d0892323a5aec3e128aa2d74a4c8dad08a236fa5aecdad088a365259ac023286122ce36184db0da24a7c4594ae180320f3a56ccc9500722b644008c9906b22ed40808a11191e21543e0881d193a2b8494f929895c32ed41d283ab0c3249e256cc8011932112464e91e7191d2a5e06c856c94fb03940718a7d1932174c6414a7d89b6136406e80e5087e32623d6c6970ae91e26015836b0f7e0594071829327e24aba316d4991931137638787308757144c64e8513190e137c1d59495176a00e4080929f193213743d6948c89bb03942248c348757144c2888c8714ee18b464a851309be142c26d84d909ba0e4c3c48c83176a0e741d5801501c60534a4692af089210e464c4a77820200e2459c62f090921868f1870c8cd300cc29886f90465186e037825489d70eb4240403989d60fa401c40eb8bc60d9201cc4eb00722fd41ba81fd0d861b4460382cb17f60ad43178c3901d6188460a82b51872524c60f861b15b20ae41558c008c37111c60891e7184903ae1b88c0706ea2fec28982210c3630cc27f9493183e0d6436186d10c5e30e4310949b184a4a640758145073a218429883d91036306429e880e8c3752441f68c108a83088c27f8ca489d71b2c36185410c36529c30d854109d60ad415886691bb637243388d3890c330cc6088ba9182a13fca1b46698cd219ac33782b11a6919a66e3866d0562349a275c61b00720dd436186d1056a18bc2758dc919fe188467f81fd0da20b2c64f8aeb057247f2275c2b10d861b4415a862f06ea19a44309493116629dc2758b9494ef123c1ba8a7707ae364253bc62108862dfa459ccf507ae123c678486183de1b0c1a882b509b22e3c59a949309d62184687844316e521860fe86d109b20b3c1658ae08cd330e43348c068ebb36342478da28c3731b42a08c790c3631f433586cb0d861a7463e83750d861b44625862f0cd318845ca461b8a8231e401c8bf518da1b2c36181ef03ee0ab41598c4505fe071462886a30ce22c4c16f8c4300de09442c1c27f0ad9150601c83eb29220f8c60840e781da170465c403980720f54073449184b6115e0cd809281cf00e41ba861b0b06039ca528c4309fe0f6462b802908ae12441b440e78b0600e4a528c430c3631b40738c7d10421502073c3750c36160c01c94a5188631b42a0949918c60d6429f825f0c5a13fc0148457088249a443a87bf0ce2039c628466389722dba2c1c61b00720f4c2c144918a7e097c02f80290921178e9c992788b070f441ba84ff294a198c2c18cbf196a0d4ca498cbb088249a43e287c11066207433485b90bc519a6a52837510c249e4a0c839d25aa32da2f1c66b0bc5160e1e88375292619a42c1837507a2524c334886109fe22cc3ae82b51b4e17045de486186ea144c15a8caa8ebb00a41a9853f04be088c409880f24321c6c3df9423097649a2334c53f044613fc3348353104247bc6cc84470b72494c93446698a7e097c11184ff1a8e52343348d4e8cc70f441ba84ff294a524c15a8663196a351ca468d4f1abe088c12f853f0cd30d6433585b92431198ea5283b30cd2198c66386211961198e4308663116519a61ce839f074a4b545e646638a7e097c02f802909fe134426c84dd10ea1d741b486690cc617ec3df87c90f864824390882b24ea0914a11942f0ace0ccc25c80a50b3e2d949a3936c91670ad46e4486184be00a4a4988211b32509c2dc875c90430d4c2268861241e49a23aec53f044613fc1a983690f7e1f0c407882b0a42159a30dc37518f2186c2808a768c37186c0108bea8c370dd401c8c790c3629f41b48d5914ee186c1ec875d104220cc6e394931b4616e422188b30bd129f663c861b0f8220743aec75d0a62342c3108a77856a376a459c6211a151d762898ca68c370e7496a8d7507462faa2a0c3d118ad14ae1b693970125124626c875c8157336c3e04051874a203201cc05109220ad45e8803900a214ac30d8a970a7a0184a4983e109222f2c2a0837509fe1364055875d8f921f0c390882b012615ac0c5888a892300e4028852b0c360f842a08a9729260dd4248835700c214f45ae8d47056a0dd4a4684ff0d86136c36884d91abe16e4676862f0c4229dc53e88b3084e1d740088033191d2d761ba861b007201442958a970a7a01842a084ff09b20e9440688750f92197c39080930316133a248c4ff092235041d2880d0f921f0438a881d24f218646c09299028a519c64b4a97856a1b0c368862f0d961b0c26c82b10d3e2d74267461b8a5600e40288a970c352d7608e92991b71186ea49854107c20dd430d8d59056a02ac68587bf23c6329c5f5946f0a2600cc5a3c3a5288d2a5e01c83e104c20dd427f803900a21504a4982b5152e345468f8d3919ce02ac2dc84470c424b8254bc2b100a1191650a8089128115061f085408c3b144c297461b8a0614042c1c2b51abd) (ReplayFast.packedGroup 6 0x287453f89bd154e2d9c2ff812706264cc467983a302a95486a9089f5060e2742a96c6c90d820c8c350952b855a4802a94c6c10d9e549e2fa862e8b4b1b9c2d29525a5e24bfa523c3130612291aa91c23920695486189830914894c865408a1f06262aa45c89321143d547e16982cf1301480696092012519547637385a8aa370d741ad83b0aa33083c105895aaa2f19040b689eaa87718fc0b784b9093527aea1d867892bf27ac166895eaa2b2e64572498d931a0b3455b5513938a0b34575551183e207e403d91d8aa1f00ec11a45ad897616b2a83c6e52a0d4db605380a515394b8607e843c923f04749494917852e4db417f490380764b8247cc90311f20b4c1688916920724c448182cd123d54361c68040aa1707a41655453873e514a4aac957059e2552a84c987059e25eaa83c6dd16755416079811e95d31b9459b40b1816201024ccc02100463af24c1c983059e26624bccae912f133ce3728cf2a01f00d4019900ea30b459c74d83a12309540e898910d074a399aa80c51b072553fe00991db008153f64d082d316ad53ee4cb8207140153e62818d58a9ef17fc56e54f58a0e3562a5dc4f5297546368c683a122dd53ce036806b040553c61f183b0a9df00f41cb54ed8a9e0952a75c075040502e605c8040a77311ec9dc54e988922152a61d1d92986007aa73c69d05661a8aa72c2a70605538e2fe94b2a9c3047494e54df874a37c2a6ec019023d533e16894cea9ab18848de54c185a6535239dd4c10e75536e0098396a9b3153c12954d78e16212aa6ac313020e12dc1a354d38be62ea2a68c529237d533e36e8207020e53362ef93fc95830b441698ac0a9971b24360869f07e21a82a64c321053e3502a63c5f30ba953163f387b8a98704640ad443188621752a60c16f0e11484627984f70b350d1e1039211068d52fe083820f062e12ec42692118f6a1ee439f874f24214ff609385ff27f932de17e8cb705fd48060c182548ea748043a9543d897650f2a5ec3ad08ed52ee27c859a81cf089407354b78a8e15d2a5ac17b06420a5c17f5211a422054aa59d40d0c820c44a58c85f0ced52be26a8c790c7e1fec41853a998ae0c440b693a8a5e702b497945918b2a1642a53c29f05fd528636e85df0c49527614d82c6a9371b0436785f10c5d5246239846f027e0e5aa16d445285952361b085d309f922c645884fca90f0b3c04a532985364ca2a42c64902ea126aa41c17d0879519e0be81c2a8c70c2c32094618bbe19daa2ec4c7095d511e94484b0a88307c423b47e5815a04bc3f2543d8cee50ee3a881a08df3448489f91151ffe1e6437c94188fcb0dcc30187e4a86f0c5c4e85431820e0692a13c17d099212ba265c4cb261d5086a4e8092a7fb50f431253ed85de094a9efc29724194f760978458a75b2a041688a389a7314a469c53a58fa21e623f2c7e507f92ba616982cd15d134d63718d34a7270a5ca45537d852e522c9b6c1f105914d960938c1ea6b7014c37dc70f0df54d5e25784a903024a228c3c5fd08b5214642388509bab461c6ea5347874a3892993c00902854c962948aa8a63b17fc1688626a6134e940a952ef8ce219b487f52ed8cc22052970c51907014b7e0c3817f08794b5621e847290af055442b8624a57b050416552af8742416a94ccea922ea0e848c85059a0d238d41d290588f3314643cc529590c251e2934c7fb0f65492e9f3843c834f05bc9d593be834b06940e681a6a423075c0d052018f2e307a58dc4b1099d2b1e58d8ac7059a268a8fed1e317d547be8808e5b074a434a6c8c06d1b21479e263869ca29b061c1814eb9a48e016273fc0331ab1376e28994790df214ba679c20f068e33cc3134dd59d3a39fc73a4dcf9d0a3aac1cf8e7c9b8f00fc232839899ff008c67f4db99f4a2fd47e64da38bfe049c9224d91835a02723e8c7670fa2489a531ca6305a6292a4b1c2cf12c534e63718d389b1b0bc412b4d8987460e948a64d7ba50a014a6bac6212385359e00c809c9ac74f9c21f40958bfe189a048c095000602426acc02500a63556923880c9a8305ec17f4b6d96da189a69cc5ff1a6b168c3138d2790a620e2687c7c700a1342e5f8811299ff00cca3c8cf190c2014a673c2150381338e2dd80e30529336ea43836899a7306ca3c4ccb98360da2663c113001e024a65dc0e316e1213e4278624996f01d412a4cb582ee03fa073c35901cd26ee11289ba986b140c61a4cb1a93252123b8c25f0ee104ee94a813a90eb141c43a4cab8a02518a261c4410985124602f8490994f00aca30469b89661a6a652c5052401328e2bf943a99431b7c9f64c9d841a4f7a64cc30f25dd325e108932496bb140c5ae4637867618da64ac02906d91d862838760991f0cdc6504c8784ba5082641c21b02b531e625b92ec9867097c6194c63827a0b2a62ec3132601315e18893fc878f13241e34c51864e4f72625c20b24213116264930890b7196442d4c4386a649a242ac35310a930f63768eb89873063c65140518a060142619c05f0a7e091260fc5ff058130660be84ac980f194c6034c15807e0e52608c1f103d2070a603c17d086213242564c018a360e5a5fdc03d04052fd622684531f8d2fae289823291ef083c0a947ed8416084410788f68987123c68284c3100a1fb25e8caa9014a25225e6c57d014e1ee43db872b0fce)) (q (ReplayFast.packedGroup 6 0x152c27e55c1805256bc3eb8368ab7f11746b043bf89ae134c0348545077d56f626a8b0b14ea0c3c5c355a9ab6256a4ada55bb802a047aadcc4d309922d4aad7c4d709a656baadbc44d2b6b134cada52c3888e0dac961842b89a613542dc842aab67134c26a84470b7256cc41e55b58cd612f2ad9d2c3085556c626b84d30a7a0eda1bcc4d709aa0de2ad7c061077156b60cb84beab570ee4ad4d1fb1005569e01a837aab4b4824032824702e21bdaad1c5c10525568629e83bcab3f00840294b478a2600cc3df8b4723c64f123a9c79d0e1e207428985010c420534a35852d05b603042ce83410511037e07080df01c61d4aacec32b0d494abe304862ea0af0e949575051a0a2415c1d18e268193077406453c185e64f02acdc5cf0b961b62306c60d0db2173c23b55998b8a170c36c46738c7e12d433955978422565618a8348ab2708249a2559182364b4267ec2ff01fe196c32a843699f333f467c82028d6b1ad4313558f8c0e181427e4c9d84220b349c88c9cab1b4e440a9558b8de24c7a2b7c6ef0ade18142f7862ea5fb084497e80ceab13182c98a5587825217f4372834b0f6a1cfc3f9885311ee4fe42258624a30f04a48c353c3841a4f0a3a1c74328095616374869cab071ad42d5405988d200fc1cc40578c1211d2000c0590002015aac0c32127c155fe1c995012afb147436c556d815a55b2abdc441089a46d29a5c117067e4b441018179269555e693e827aaaef304448f5575842254f201ec03d072955ce2bf94f882bb05740e1557184220d22ab7c2110dce2f341a4477d8afe09cc3be94f8aadb15fc2d4877d04e553e637194f8a36312d420e91b0aad74bf40664d278a52349aab4d10b22520e947325567aad255acab684472acd55b67dc84532acd55ae226844f08820acc7de5569aad255ac7cf845105664592ab5c443088a0acc7d455699f46457c225956785664acaab2d16f088a4582ab1cc7b0ae9558637285d0aabf171c21b555daa8645daaadc11d02c155662be953caaaf158c9fa5311a6220342aaac0a72645554e32081ccaaa313c42ba4d279a4e16aa0d3c209063202240d353d98a9215d298fc3271735073618382390dce15fc0e6827103a207649ec41cd8efe48f43d287b105da073497f4115a6d6501c3f38784821f1b9c98f8344800b0454002810eaa9f0394071908ea9932e245c984b91439349e6938622a8d7008ca354ca5804e32929fec65127f92ba63718ae8a93b183ca4e536585a24d92998c58526614ca63079328a57b1954a6444cb8c9e132a30ac61525790f1e32b83c6a7970c949e5449589a612525a1c4d716850dde1aa83769973089465c554d8aca483c1b2434382aa1d0c1a1554b86da552625e8805900a1f0aaa3cf15088e3c7aaa2c44b1e49550e8da84491f992b76093812915b94bc69789404aa830a5c96043478dce0d1aa9ac53d0a7e40e21a3c107068d5486a909534aa7b4bc497f553b9bca0e9477f5531889a0db2a5ccdeb073e37d28c9c3a50742464a978d2f12a39272616f89c89487274c52a49cf949a273c1848a42a92311342208e98a7b7096c4e75249807649227c2cf811f1e111c7c2537d8ece51e29bad0290896405a878d37508a611248785375a1aa112c865524b8b7216ec71f5189a312381470584471c2946268c4845308923a628c4ce7d089639ca706c5b90bd525fe2458481026e11da2cdc3092a6111be2cd9537082a11ba2a7c2cf12fd11be263828704fe03642cd953d0cbe030436b86d50d9e52e48fb816101b603542089211249652442378dd52312403c70694ed0a9e094c009801900ea4df49ed500f89fe141c8b44e0da01e37c4706953b1c5d403e4cc900f1e4e4dd482954c780d226ea8e1d1d902c53ae640680251d7146a68b591c3088e46a2807d00f29e946268b59189237e531c74f54919802524400a843ca3cb00ac22991e4aa7b54a4a9e52e18ba64b82a9ed53d0b3652e4a9fc219082a54b2a5cc6c90d820ac4a5c553d882a122aa9dc02726eb14fc12f805f26ea023aa9ad535140154e618488ceaa6754cc4fe8a4b061a2bb2a8cc45d090553eea8c94faaa6f1b2436094e6a85b50b44b352f58dce4bd4980553595e60c345295533aa660c4c1848a40aa67273418389f0aa6305b4559552f89024982a96c15b02c2547e09b8480957b0b4455e4963a85a258c4b653fd86460c02523c2d127f9257ea8f895e8f531ea43c1936a93ef4f9c21c49d3948e274c18389f6aa3f0b4c4aa551584724daaa7cc5290b555246367851b292254025cccb992a2a0b4c4c0524b8dae1b549254a6394c625a2a7bcfb9088e3e8a7bcc2b91ef1531e01a94f8a9771b2436794c6a80b1b9c1a553218bfa53da025c04b02a933ce57182cd1379166e2a386c90d820a0c13f82870b36036c06a80d9082210541f383d5297654a4679952d04a64c82679c5470ab215dc3678b392a5a094ca8f8cf29a730e847994cf3932e2afc1688b37157e34e458c459b850e09fc2a38cf30656035406c8411099a5014a5d859b23a605e40bb851b0082007a679c28704fe151c2ac86c90d821b3c06d80d501b2104420a83e707aa52eca94952d04a6547c6799321aa22056c15882b50d4133cea8c8cf32641547e165933303e201ea679d51f0aee4c84372834b0f6a1ee43db873f0fce20ec2d48b5515c6) (q (ReplayFast.packedGroup 6 0x145624b8cd5085a3194197807d011e36d4a158cbd067607b40fa8d210382096c0ca89c8892f10b4632832f00fa023c6da942b197a0d8c0fd833b03fe1b140f681f5067a1b4c19c82ad17620a9c6dd92cf19f2057c3188d2103822cb412d8195288a2552216c32f011e36d4a158cbd0562348412d82ab19aa0b7c4ba81fb067607fc0f681f5067a10b2197c08f1b6a50ac65e836312ea07ec19d81ff0d8a07b40fa833d0da6292466a832f1a420b7c24b82b519f218c415c8c9b156d125e0478db5285632f41b18a4919aa0cbc69082df12ea07ec19d81ff03da07d419e8c6519f2057c15c897b029a2f5a197c363149233540478db5285632f44ba81fb03fe07b40fa82b3056236ec6328cf908a62a2a115c44d1929023e0478dbb04560ab466a422b845632f40478dbb065e25d40fd833b03fe07b40fa833d04ba0b7c216ca2f06ef0ae467c432f85663482115c22b00522fdc610422b811e36ec15a822b1a420cfc19d939d1afa31940718bf706a625d41108c2104c201840ca80930e2e1bdc0198bd68457023c1598dba811f08ac2238d93176233542298c65089a36a42eb855912ea07ec36681ff0d8a07b40fa82b10d3e34840478c2117ee06ec65e82df19f20ae463a408f8456114c63284471b260ac4690866d176233542838261011e35f4a148cbd1b3647c4643408f8456114c63284471b260ac46908261005219b436685590d8a175c34f8bb119aa25d40fd81ff03da07d419e853d00c21d8443a882d0e3e33e404782b917ae058c02689848457141c1a9833b067e08ac65e939d1afa14f45fb8c210052310c03087bf0f921f148fd873910660ef4a3b932718ca1fac29e897504422e7c197822d19aa2ec46c985b901ca10b4706849706ee203c2f481110bfa461c3338515270908b60b282210b76038c40786f7045a2dc2993c97504420aac66a85bb264d08ae1158cd50b76141c9a0836d004a2f5a9a0c53f0a0e0d4c4ba82210f7e4c9e40785131b5d08ae29f850706c60d4c4ba822105562ec45248c651b2600a402f8c4301ca16e43df86f72412203c1158c32a493136c9b751418b9a0a92174c16d05d13e162dc80e5284903464bc89c28197032c0e880d08c4f1b8c3da87b710a620ecac186269efb0cd409387569b9307c417f4d998dc205bc25c8ab29b0b0fac3514d5b86124c040b693d69aa30eb42054d4f8ac6069a6a1c655294d34f612f90429a5f450412f904e9a23094403994ea99d317d43194cd78c1618d2667c209268132fe2508436996743c47c24c9fa5c24faa636c20f2721314e07695a2981b3d3c3108f52978f4c9c1014a91a72e02324b1c96328592a2628385030a12472a51dc5030a124702514d0cd21d211247c349739efa451a4b8c60b05910a6614c82c491834e0c0e048a5a89e08ca147c2270ded0a364ba8973199e35445e38ce90a2600cc15c82350eca1e3c146828f0522038c2dd8c53056a356a146c8a517ee32cc4ba8d510a2625cc6678ce905722f1c01982350eca1e3c14682df1a220acc5b88d5a914b25d46a8851312e6333c67482b9178e00cc11a876712e2088419e8c0d28ae5134460828d0e0a0d5c4528d3d047250a4659428d92ea35442898973199e33a415c8bc7006608d48f1881b0eca20cc4b886c5067a1b4c14680e318a60ad46ad862f0c42140451d85e5193214b2460cc0d289a515c4ba8d510a2625cc6678ce905722f1c01982350ece088419d86c5067a1b4c460870501c6314c15a8d5b0c5e188455b4973952233a24b8c975067a0cfc19c8ce912e62a4466782b9151228a41838d1105622f1c67481fb03da0cf419f8c5302b605344b84a9192ea0cec19e89d714920ab41558d43289a356c629835901ca112c0138bc7150f0884019814d281125ce674897503f60cec0f6833d067e0ce45438a9105720b3466789730556056a614c027032a024a4b1c34112c52f7e107821111fd1f962c287e497430d9496e8caa8527144c15c85311036478c0b28235001a0a4a0a5cd2f1a9e052caf48bde8297052c01c8d2f1a9e31b42248d991b91052e5ef8d2f1a9e0dd4281803900560da43df8cd706a6327c0a58d85294a0f5c65f8c2909a3088c02f86f68297327c6978d4f06ea140c01c802b06d21efc8f18cd707560d4c5d084d118720884a0182330dee35640a3814b014a018403393c69b3352646cc4dad84424922697ca771a5e36b2636c453088e52546364c9f8066327aaf4c3a506e95256a498d98a317111c64a92dd1c1945f606c809c99af03940718cd7292a36627bed18b088e45f2217c5b9085d3ddeaf48f7d088e3ddaaf4c45308924292af3c4b510b94e7e25b939e8ff702949e347f18ff61fc239dc73b02a5579619f85970db1578e154920cabc3131c9d855d3830a574a909c137242521ae4358674989f3494689844f189d577e15682feab87194cae184aea7574eac33b55dd8ca613f41e684ae983317142e38c18abb3061c996843b2bb1576e0c395d98cb60bfaaebc21b06a121ae43587bb069157566d084491aad21466798b368c47214431153a189764e842d655c386be570aae9c181003d4cb60c3932caba3134c5b74769a63a1da49b2465786520d42329c6530cae13f2ae7c47916d14b0e28492c2ab9b135c5af55cb889a36aaae4c1970fba571e40384beab8b15242a584a8ab87) (ReplayFast.packedGroup 6 0x2284a9c84b71565584661e8484a73f23bc47493c7066623c41ae836109a619240ba940b11c657bc40a8819106a1fdc3d796132c22231c9f588e7083a4fe49cf8459111e2284090891eac23134c9e395ef11e2502c40c87f7102a20d443688e32c2a239caf79617082a5842b0bc889083257b4238888f041a3df2b0ac41d27b9584eaf7840d2c2353e446a48bf8afa161445f4f4d9e523cec2238f4ca417482ca34560f843a4a2a740ce771d020e7c75148c5918a013443f4795911257b426995fb0f2a1c24b078c1f02ea0a2c9e588ceaac32224af6956111a502ce1ae835f0165583e45095fb111205bcaf68708916f0ccc19b88b6ac1b0d7c1b08815281a18fcaf9560ba73213ec27c84f5116222246a788a0ac1305bcad15607a81657ecaf785291745581646986f3263d215e478940b111e50941ae8361082e104c44488d50912083402693eb10ae0b44463540b86ba0d842fe85ff2815239626a84d311c957b605380a52bd94b2618892c8ac070e8c8a2560185f60bf40f386bd06a157fe37088f49b330c5c6cc5539aa72228214ac5c1052902ce059840aabfb1b8497e55fb86620cdc9db88bcabf3105420888d52bef236cafac373266157ce474932d119d57c637385aaabdf15f42bf95ed91b64e0445e55eb899a2282af4c4fb09f213d445855d78bae19da645cc8b2ae123762bf88dca7ab4f5462b55a381122acaa32c5090b76314c3c9884b28c9499630582c68f1b0ae4629878b23da51c214ac0ed05be0a543c69264ab1b1f5ca3b558382f60beaa87c59d07ea1062a75c5c118bd52561ad835d1baa52526e4c297058e0b143638dc8a9633b5c1308ff6a94f2d1c0285495aa362352a40c507101935566aa8054a8ff123c64054718a32543a60dc80d18361e62967d2cf22da3f1422491aaa8cf0acca2bc2b503914c06363869e8fff08443ff80cf013e4c023ffc7ff23aa22eaa27c28511a5513614188d2a6f309549bc539d898e4e72a22c11d0381078618781e0a88712cc33c5399a73223d2a16c48328f611daa14c4cd07e5353e47788f511d21b7c6a7542586ba0d8409381292817231c9f588e6a813158ca0553d783ce0d429e3c8f10dc623ba9dbc27d11a54e761af836129014e6645084b911d14e5e45084bb11c54e468949137088244429c2c12d08421162238c35d06c204dc23d8470a70316641ae835f017a102a9b7c1f103d207129a0c8e311420a14355517f86ba0d84993839f22fe11247d65327a35a11247e35311a1f60e9472b530186ba0d7c2c6840aa30b46948b3844723791aae8c286ab23e213ec1ae836111d2234c47a930111ce4fac46393110bee23c416785df21fd4c461ae836127d6231c46986e113ba18244478477041e0b3409381f103d20714080958ca6030d741b0841d22fe0dcc20788daa30b16c41ad86ab0d4a0e741ae82b50bea4a7424591848d5747c427d84f906b613d41ae835f06c223a426984b511ea1bac2b983f326ee1a8c03e809b081e194444488b111b6233c053833302ea0a144698211060e03349e385d10e46048435587e308ee0ff41b988e6a5c711142208e04a3e305f49db518b874645228c3c35b06be0fca353c0bd0d4d3836109811d038936ee3058297058d36d6284918a98f318fc63c86dd0bbe1fe4a584daf82ee046c0e24da984264f8a6c9c21328cd35f631586f48d1f04dc23e815e885b1b64252842c8d071a3c34186d89aeb13841dd4d3d80ee0f3a2a3c5470a921b62486c313121934c635e85d49a43171c21e4cd78d9e1b0431a4cd58bde13f265ecd75237d326e3788cd6990f1bb4a384c7584aa0944632c55305fd30867b382b31eb12fde15a863297af310c0149398976318242394b9f80560da2596c5090a06440a575c5bb05292ae60148ab78a06144c66d4a8b95163f14158913495170ad41598f9293bf0b7c698824693bb04dc304847d08e527262a68bae938f16ec1494955a5c600122f1c3a50bc601423a9d1051a7a3c3a2f4c03506b21f2c37b8429283914561ff8c14892f18a4240445781ba115421f407980f2155412a442dab3610f21f7c47f02c10fb6108831301124c421bbc12728864d92197c30926010a3e37895d683ff0b349c0408f83fe335404782ab18c9023e1478d21011e36a40ff8cd51762364c36686c503da07d40808199088a07141568dbb0d4251fa147c1ff054e3352047c08f07c20a320ffc08f051a25d40fd86cd03fe1b140f681f5067a0cbc690828f056a36ec67c82b906ee0fbc1f68c211b6a1a7c130866d14790dde4ba81ed03ea07ec0ff828f19f20ae436986c5056a18c46dd832f1a421b3419d833d067236a4350866f15d62b0c55c82d306122614a7089ec851f0cbc690897504421b3419d86c503da07d419e833f18ca038c22b8da9038a06641bb8cbd273a50ac5fb8d7d1b6a1a8c610835700c209843388027085a27b44ee828f0e2d0dde4ba81fb067607fc0f681f5067a0b7c1bb89de88af023c14683ef18ca0cbc6908c21032a07b40fa81c1011e0a344ba81fb03fe0cf467c83ed057236d413089c6885b018422b432f92ea07ec0ff81ed03ea0acc1588dbb18ca33e407182b916e21e2c4ba833f17ae1d4c6d7408f92ea07ec0ff81ed03ea0d4c0478db5285632f4197802900be10b4632849719aa038c28a82b31b7633e42298a8717ad))))) (q (q (q (ReplayFast.packedGroup 6 0x22063749526803b220400e4883828a120a440d3810502106243fd3eb090521f636486a090f70d6c1ae905720a109661d2905a803b005c00e860b24ca0ab4317819f8de21bbc144401d8036087427c825909f600741ad835d054a1cec469887f033e2204441887d10f608e444a889105723f4c1d08fd491230d6c1ae9031074240ba0cfc21d0e76234c43f8017003a13ec152801b033e22e4ac5804d1126027444888a2833f083410e873b11a621fc0938017003a13ec152801b09f209640cf804d119a562c44c809d115608e40448ee105723b1a0cfc0170de2006c27c8259116e225498f801b013a067c44b88a9112302246ef82b91bc5067e0528239112205b44538bb3033d229e05282b91776067a44ace210572385a43fc01b09f2096446188c510fe22d44648895013a229c11c80891bc1232627c8c5111960a144538575119208e42b18e348e770b34463421d843a0b3439d88c691370cc40b793708e7736ec00b421d91a611c400b86f10f2a1cec478836106be4cb49cc889b06a2087427d84f909ea22241428d4f116125fe30582ca91e30c6c46948178e121d1c0ce4795863a2e6a39dc471002e0d841af932d028a186400e835b06ba047c4bf84cf1142041c7dc8fa31f5a111c959932722fe140c2888f61007614c440d91e3055a3de411a46fb8d420f9c34f447191a60c7c37693b70ca2006c27c835103ce0954180401788e2205c00b88f111c6233cafd9425273a23a437d8889041a57b43ca88d30dda0c7c4c4873b05a20d4446381e7272526263ca93b7002e233c40b801b09f24de445047958df62224af68471041a205c9ce88e9002e233c328942511e257ec47186e505a61cec45094b5118e1e549e4473b89a61cea37dc817273a23a42388017119e238c47884fb09f213d494188a10df61b94a6088b08df7205c00b88cf11a61bb418f821d06a111c637d8415002e233c2388817099a0c940bd8e0d111d25fe45084b711d111c640b939d0df623c447195fb2816222445088e92bda11c40b7820909a625fc4639615025e26224bfc817002e2e74467497384361bb418f835088e3223c23888e691cb00946aa46fb91aa1bec472888f114223c427d84f909ea0a1c9e388ef2bde14a445885ab102e21043dd8c5d187a234a472c6fb102e005c94188ce8df71bec46a818b102e1334472832b2681239640b801b09f210649c0937912fd1bee45086fb0902525242bd38108311bee42b8817003613e41ae835f06c204dc23b86cf0df610649c0840b12fe07cc47246fb92e60d741b08857026e11dc36386bf102e15cc9ce944f0966205c7bb869f060a1bec47886e5111258244744f77902e005c34c88cf050213e4a954973902e006c1ad835f12e615cc04e83f292e70d741b08857026e11dc367835f0832102c0f9897312ff005c467497388324e0440b801b09f2239242bc48b29291cee083873a902f23d440b88e311e2177c36e8f7709ae13ec2fb801706ba0d7c1b088cf2bf6502c99688e9096a19cc7d9885f2c1a0fdc4b983e72345205e471801706be0d8440b84b52be5205e40b88e311e2177c36e8f7709ae005c1af8361119e57eca05932d11d218fc33b886510be214cb0694a10b0a22f49db82cf05a6231c4478297256d205e47188f10bbe1b747bb84d70cca525489395fb118e25fc242881710ae23ba4bfc30509f613e427a897f11a60c54458497f86c20d7c00b88cf265a23a4478940b2bf61b747bb84d711c60d741a0821b276e22f42c288190fee5854473835108e21afc4bf512786ba0d849f5830511c623c42ef84fb0bee005c1af88cf11ce121499688e92362133c0bd821307d251127d9d18f07ce46527bbc01711e20d7c1b088db119e57eca0588f5081e103499686dd11de235447495ef0a52134c31f8f389567107422c81d7250d25ce1ad835f06c245548cb84472339239612a93fc91bb17fc16786248df7005c37d48bfa21e111c89348bb8d8e1a8237dc3231151005e00b86fb11411fe67bb9098802f2acc3fc91f111c623a425a80168ff3238c25984c9002d127645f88dd1175005e55988f10bbe466447286dd0c8213ec00b85f706660d6c1ae8361281623a446384d302ea1fe424d849d102e23bc20788db254e0fdc4b9914f10ae112408e8fb2a54f1b743208333102a217ca319604902f502c2ef86dd2bde581c40b88d510a611c4a5082d1111d1fe62ef86dd0c8213ec27c84f50ff2217c33b830f116146664728ab311e2238c473940b11d2231c5c7d6150fe2579a472c8e306ba0d849f588e511e22acc36e864109f6005c2fb833306be177c473940b11d2579c20e87af2332460c40c83f72bde236c20788ee9567005c47a46fb802e23d40c5939711c613ec00b85f711e21bec1ad83110bbe0d8495386dd0c8219dc42f87a303160b74559834106592ace9db84fb09f213d445e93fb11611bee0b6864111e21b7418885df0cee21a43a78101287a4b2c10488d305062222355c4d529c5105e37d8054802f4e7400b40bf841e501200bc8e9273e0b7400e80170036103c20b84130d564edc46980bf06723144a4a81890902122c10d92048d57105c444840f11b615cc0ba82dd09f613e41ad84f506be1aac1f984b32bd62e3c45846ab882e0d0420988d511c623c403e83e915661aac1829560956701f447886e511c6) (ReplayFast.packedGroup 6 0x11441ba858116ed3456158875d83ee12cc0f781c709b21d746c28d1f07ca0f5c68a92411a31361626d84d914ea29ec20e8a6c9a3f36143ae924b0d960c541878d1f091e12d49268b05294a560268fc6c309b2498a3aecd85096607bc0fb81c52926071c68f927707ca0f5c1f58d470eba19c45bc844d056a369a93bc6c309b229ec5c6831524c74c7c599524d94da1b0c68c830f062a2c143ca8b28a497136c26c8b87171a10745bc4d85896607bc0fb81c70d961b0c6c25241891e11045b74ad98b820a4a559c033006a2b6248bc8690f5e21943f98ab29187180c9ee488f911e245c16486bd118525c637888c312e148d62b8905aa4630accaef521d8be213f21b3c02b06cd482e2dd85050cda14fc2f58843241205944ef51f1a41650728f3c14d1f09477695f9412a3b71424226866b0e0620f28ecc2710d624d228e1c64f23cd1ea611c87a927f54676264817d23392fee01f8bfa834f12e40d351b1830e196ca00843b05fd468e04485d0919f52d414b8cbf119d467610a9262a333084c95081c0a32f02ec00f4ce783ba055204dc09b19cd335696f928c86fb51241be47d18d9e1b043174535841a013490e94f88a671f44a3844df8a6a137c29948a38a3655f200ec8a30039005e00b8cd4a31f005cae15187802e5772329c0170ca545fe00b95d29183005c4605127802e4e0a2b7c0170add416e00b958ea0af005cac85031802e4d2a817c01723853ee600b95109f67005ca7f4f79802e4cca7bbc0172985164600b85909dc3005c9ff4ec7802e4fda70bc0172461383600b92769b77005c95c4dad802e4a5a6d1c0172499353e00b92409a17005c91a4cbf802e476a658c01723b12f3600b91dc803f005c00f44fd802e13f25d9c66b0ad12a460148a9106d521c62838870971f038c2dd8cb88687083c1a149dd80520d9a4c4c9751872080a453c6e1114d1aa618786a892bf15fcaf848f58b9e32fa478c64f28b908ae284822a8caf1bc432b429982720a62477c3232a8123a600b92d0806f134c01b48e7866a368a471c3112a2d236e1a0895e8b5b081c2d648d58b8e32c2469c6e5290d233e36382c8919b141c2b248cb8afe54f228bd377058d0bae175851705d923263dc87e7280d231e0149422918b0b1c16286bf118707a41a848bd842e4dfa28bc2430a2d22e610d928a916f483424248b5875e50a215fc2e5057a0afc92248b184225012455c1f904f522a61089558914f0c2cab848a38fe22172450c603171d225e0718d0a91231b7c2b186748d531b7ca04467d8b2609ea33dc67d0d5219ea447c6c70d7e0c6c9eb82fe91130e8428480250572332ca38487f85fe0bec43dc5530c3521d6314862b0db113ee90d836889f32d6450584b916a513d6227844921d51276303851e86c3492c72485c11d310d7e28c8dac86bb009443a435b896e12ec5c6410f8416082449740b38166397c1d1911081670e841cf8e6a802f13d427c801709f622c200dc20f0e8623da00bc01701660d742ce835e802f005c46a80b306ba1b9c1a0859d003622241089405179a224446d4017a92a005c23f888f002e0d7437383410166167400d835b06c2083ca0287b50f6e1cfc41d88e3284a23dc14490f1270217d446d955711e902ce20a827f002e0a0c469810f110221ec2378609016621fc46a410f86ba167400d8411093a23d42b18315021d21ee00b88578c162202238c50906d50d7643d88d506ba11c442b435d80360d6c1ae90c721a2225c43d88d49133431c86888978746393243dc41311dd215e00d835b06ba39343ffce4f073e3962238c01b06ba0cc61d083a521b50876156862e803b180cb0a401b88e20cc400e801709f20d8400d95ff043a15d4af487ff11ea0c5444788ef13ba57bc2b188e7177a135441a883701b2583442391870d5e510a3ffd5e9043a11c400d95ff11ea222423895970f6e20ec47795ef1779087627d84f909ea0a1c458801b043a23d239dc3e903810876444801706c208744ee8471003657fc39d95970f721f9c473840f11b60dcc99882811179006e00d8889050e215c477401b90ae23bc00e8281111e006c27c82550ae6103c9ce8471002e1cec1b089dd112e1ffc43d847104221cec27d84f909ea0d741b088b12bda239c47188e911b6033420e837304be460244bc73b0e461f8c47395f7117921fe47388bd118e1f9446d485790ae21fa44ac40b083122469c0828890af03042ce847106821cec1ce8857051121fe27d84f909ea22c4238873b003a005c1b0888f111257bc4ee88e704fe22f443f85592a3a104441f88db0fce4bca43fc01d111e09fc45e801706c22774473847101b2461cafc95eb0fd21eec62e4471a89e234c141835f802e234c37893b706be0d84448932d08e21e54b05473b91aa005c10e847f2a350876447801d803a0874a4a814506ba0d8443f401d803a231c166944c843b105400ec01d112a087439d88d3050a224244ac01d0e764eda00ec0170c16007446986f10c5e224e1569264912313ec27c84f5119e222445e88b111de333c64c88a118a223d200ec01d002e525423c821d041e233c471889111122284a9c888102da041caff88f5272e322a448c8e7041e0cc400b835f06c2135409488892bda2204aff88f506161904ab887b90f661ebc0f288472bce059c47484b123e21af425995d70c5d)) (q (ReplayFast.packedGroup 6 0xe941cf8e068c2738141d18f9a8c1f184c30784fca7d7194c9f3d17f095d4f8e12b93dd89ee0a928eec5bb23b94f5e30b856ea79300640a153c785e2080a772c3a51dc94ede7968df7074a3d3a9d5c4451375490678d92411e214e7e1688996a73b0c644ce4d8183d607e46c0815aa733164c70692bd04ad4a9e9538e66a72f379477f83a11e014e5623794b688db00fc2364af594060c3457a5393a17a44c43109134a53300a466d50518c424452741c28d17860e946954995932a044a719c3a51c5d38a65e68c149b134a646c48e7b073e3a0a12cd0511c6609647144e33873e0e847194d479a8e430a9c7c6ef243a493682d862ea20f055c0ac8202816702cc9269106a7073d0ca6f8f26a70354ec785492192420c3c49949c78c4214044e3537f99b639ea9bcc6a10d8e4dc628f8d0aa6970c0432c8d18a6833db40a69036a66f4a7c999c6c711014cbe037887f04a1498e2899262a5e701b404e52e588ca050a968c35506ae445a965c14d1cd92b0e56182d113394afe57b830f168124361f7847f17ed241e4868906a573113489f4fad9f5a3c6a331c6630ae94aa60a68fc2a54f05347c94f6f9c5e05347b74d479a8e44f294fc5f5252f1ba434f528784963462832c62120c949ee0f981eb038948ae36386bd0c5d27f693d922b13f949ee18a8313141949e621984cea4ef49dc18a8313142d243618a890ca4ef2cbc18c89fe920f241c18c8932a4c700ac66d525f8a263fca926d11d074a3982925c213240949061d28de68cc7416c331493b8d121d72484c909063224ea8fcd47f23f23412915c319163d477e232839499b7140c66d51418066144ca2c4fad8c423c7a06bc0d701a6080a663d27b285d24e60f981f901fd24ae685869c9233246449c82cf12552c9600a843e9307194c2544979804e1cdc38f8cc681a325e44c180d095a32c941668ad094f33eb43cc8f6094d72c641678ac48aa315441e74a2d94f229945358a2d0fca28f2818c653095d3f260728197004e2dcc397811289df14f4073442f8442141429e8357091e16e440984ef0fb61fbc2174fbda2fe0f2403d4f9f8306007a70bc3c9095536fe83b80e31f1136a60c18da782fe007a236c46d271d368e0f59336815f02dc05784189b2b523c9704d85826e084c53b815a9b030464474488f852e0c6c4474d6b8976136a33dc5df097619ea6b1ce0d1abf23a413d4d479f2e447c7368d470e2a1f24028911328aa44ca6a3c0350746351a6a5c50123bd351e0a6802300a9347e246843e9a2b185421d4d118a124b9267cc4531016497c2384cf599ea33e47de844d1f3d33e622084431f5133d6a7b8fc899db194418f86a099bf01d41014cab8c1618ba634c21702f60c740e04bfb8c1211e431a403980722fea451c039114521d601c88748a8f00e42a3442d807210b25edc0391b511a0e01c8682978f00e45e34bd5807234425e5c03922812ace01c95e493ef00e44fb460d8072183253bc039206126ce01c94f2900300e4acd475d80725662383c0392afd18de01c86368b9b00e42e646d980724f8a368c0391c2d1b0e01c93e68cc700e46d14581807248aa004c039001115be01c86d8840700e410144db8dba518226cc16d0c824eaa1d5c107148d0576109815c86eb00e4acd8d6284031bac2fa88810d8e181c2b7869e83fb00e45fd839683ef522c2fb41ef8a32203a0c7c5092551052e2dd82b919761c1c6554039807207f426d81ef029629dc0ad848518d21d746df8bdb00460dd4280858110e626cc6b5844b100236520a5c0390d861b44317403986ea00e453b81f70cc6052c67681ef03fa29dc0ad803903ee2f2c1008663029652640c783e11a8d063e0c78039029a2acc01180550e1a478ca3782b90e221cd4331814b09b2039408583ab031613fc2678695055a337a5e5c4db073a47dc2418d4a875703940a6818f1566008c1d5866302961b0c0f784d900aa1c34388871523c61cd4412946f021614c4167818b099e1a641a88996840300e453b81f70cc6052c1f08bca83ef07bc0fe815b031e0eaca4c84db0056140c0fb8bd517b611242418485073a34520fbc02b03de07f40ad83ab09b62acc1d281f7090a186493c88230e261f1c02a8855029a112467a41f7840207f40f781f719f236545a394e89a33350c27e4d158c324e541b54ca78a06329a676c3e119d9330e00c825698fb2d1c42a4be584be2f925b9d1fb0fd62dca61cd1ff0f7e059407185bb197614248ff869b0f8a0b44a1c475d840207f40f781f70eb929ce53983ce92ab00ac4aa4c2586520a22217d5a1001e10ba36ac3ad0a3d1b2e281802b06d91a6e8ff802b1985198e53b929f0d961a6c33184db0bea121234dc69b040207f40f781f71a9633e436a8bda8ebb33e45ed814d18d11a6ea2a803907a20f9436594991b2a360434d8c248dab0dd4a538c388d971b0c36584b30cc61b5434e46638eba31f43318b7898fb13641ad8c7d096a288263ec4d906b6286a36ac6d51a3e3454a498c7d08a200e263ecc7d089e346268fc443088234661f18d5e9a2b369c22683e31a8d1b5636586c309661d743318b790d4215cc36a820109b229b4194832314262dbc5ba8b29160a19246ad81cd046e09ec54f46638eba284c26c86629167029c2be932e8ebb1d741598d191a2a22ca68ccd150d861b443188dbf18d2) (q (ReplayFast.packedGroup 6 0x5926222910a96132c244f956479c1a09ea586c8e90cf91aa63d988470f621e8cb2396490d522c3c98c8b888d53158c3548b0cac932c4c98c8b8cac8f29ec98c8a44ac8b2afc5998b31003a2bcab21c9d102da29124ecc57f0afa27627d1cfa31e52066475a4fa3833606547d15641a4b6228aac3c1f12b0d58fe0db81af040558f64fe8a60a56745fc25842a382fe0a8a57ac653095906b60da81ad040503e664f848481eb03d407c49d393a62bd45215165a87a342a67ad2b319ea11448b2563b8da61b1431756398a8e19fc2ba56298d02193c2a883f29b731ba43174bf59b722fd4b145637893e10e2663c53f198d2fd66dc8bf5089e471ab1ac6b126a15856374924c9497585452556338dd21a827a0cf41032a3efa61cc4531871514617a9451054958c62a98874ac5f141c2774631a43a18c2b16d303065958ae190821e942f11048d549ff80be26ea4f9c9f3142e0c2c4ff5629a2ee11448b748e3840e041c25d88e2ab4b038c452558783d207021d5c2070755468e18991a2a3cf112c8f34917896a245a937c1eb24dd226e105889a9f0b1b747c24a77842629daa74c20f2b0d4e56143939499f300ac67c48dd8dca23721b3c44f06cd2f960148be4a77f19549df4e178dc653a20c2c1851c2d533609a891e99db1bb46764793826602e201bc793006d322e1048c8a950f008c54348a5844222929d0c20727412e862848ba09137134c44d4f8585a253322f4c44b1f090dde19a837689db13b42f455a38446569206fc33501bd33f60bf8cfc98f30c4cad144b7896e31e2b13c9d514ad58968b3916d08a23e82a2ec6f70f7e0daa8b2c44528ba45929cfc60f0595261616982cf13092e665cc939eac4727041668ae6958b2b144d082cd163103e607c8202a77f0a7c17e4b0da77e2c32b10c29d05f551664ed80ad141d4d365bc8b0506162ca2426c6e1269a2132963cbcd08e536ee6dd94fea5674acca2c92c719e928ce52582cf1465587e4b58a8105a6294a924d311219d259e924856e92cb25944b35437a86e294a4a9c95312cd5876105834aac370a5c90049d593aa0c5c54256198d921a8a4b2c96f06162592a1bd4371505585e1858a44a66b04a499a495392de0c5c4a9561594ca0c5c4e656138dca0d12b06c119003d582e1ee85568b17181c44045898b12162c90e87d0ac135004b03c43b2299297e5158a3914ea1f945344a5d9146521a450ca651482297c5198a5d1142296ab02c4b514f545062809140abff397c85a814d1f2157ee1c2838727d557e68bf84aa9f9311147e455f783e201ec65f55f3a29a133a5e3d127178d57c621d92ceabdf196ca234343824e0d0aaf6c009023d57ae3ae85f68157140c0558364abd3184428f55e589fa50f6308943cabbf01ec89381830659577612f904cabaf0c5497d55d393fa05ec4d24871806a21c2ae1cee304ba3bf2acdc4f30bed479e01191e6ab3339ecacbcead088e3a5aaa6c507089a19acaa64af99d5a391c0c78e12940f1f248ff49fb8aa6094a4f7caf913f627bc1878a06ab2300d40198ff2ab1f389412f8de6aaff434c77f825f206d0d7e1aa835eaafb09442358bd4a3bf00e48ef8202aac348ac9578706aab30e947964ee584c209747748ee51bc1555e8898e6d074a44f2774c26104ba3ba2aa0d54104c2096c8205541a186097c81a553b9a72096412f8d88aa730a9c8a642f19a72362413080b283fb5264564833b11462b2417881fc93f70c1c18a89fa95f30c4c18c830d15f1536e22e843e95db01048934ac984a6094427894da934b269458f830f15d92aee375869e934b0c541838afe92fb2aec4d2897d059e264255dcabb059a0b4c564552b96d6501c5555527841a242a164c60f05915396a72832c9b1b01d46c6551d829a114ca8dc4511ced545e0a68ea7089e39f2a88c2b102c11a6e229869aa9ff155c27e54f783da07ec0ad54f380ea095aa74c6dd17250c0e18186552851538e1688ae28c631b3c3608630a88b0cec2b785812889530616386c729814f1e9e38bd4a9bf152c03d54c38a8e15d2a4cc553293153062ab860ea9732aa41688a8ca29b196c8a654b58a2614447f254a5854e36a418153c98de22fea235c01327910dd62358374a9330bcc129549590024a22a49cf430c423d1a655c6f11955521e01c83988d2708540e146878d0e1a4a909d357086d3c8623d92129a733c84a5c83a51a7151c62799288a8c73a7c8b583a5237d518609980409e433c8479583a31bd151762278cf4a8b333d422992b2a89f03fc00f491b925a23f4166891aa89b1524a22c65509f94926924861109f9424648e82cf125d401e8b690cd212245a44e39006a887122c957848295872b0c5a0543d870a147a8a4c3a5074645148a78443229150e625a8b3290c3218402a539f957e4e7c59c4017802e1f42a17c50123e318848f842a385460c0ca14c65909f94aa69548e9ea4e349c46f84a238112288a218c653086150967e58fa7074a384aa09cec11bba0e9475a540b89061ba4957540988c6120279fcf2f0c423caa762c44908a63cfa75dc6c325112cae75a8ec5088e3aea349c6930add2b5e0db821e93632cac4d882cd15ad4fde9fb93ffa7fe113c22890d4a7ff433c22990fea7ef1d7c7c08faf889a3e227cdc45308a2459a702c8a3072d184e3098fa51c220e847d746138c26) (ReplayFast.packedGroup 6 0x87c285849d00b6062c22e87d5248255a44468e6d1cd638e47318c2189fe13ba446c35918420394399c14d0042042c39787330e360234022888d0ded30867c885e31f291f564d096a52bfe4a8c94c87279f2a053473543a783fa0a141408c21050e080415693ab031601f415a858908260fa41eb91f910ea120c43d932f01324dbc9db837108ba560c4909489019637f439387d51c5a0e9c8938e21005600b47155489924201344c353b784b209746c44e2d86e2117407f801f005a0e9c0158e211c5709747528e8f1c8e3a5c22794c69c4338d47158e311c4238b433884c29bfb509412e8dfca7574bcc43f89eea65f574c43f89a4a3f3522430386092cda59fc6ea95d3265d30860fe858905020ad44f081fd0b122ae443a887b15720ad415685d70b3a104c1f483d709063084059845d2ad2498c7348e031c4a397c71c8e63089e47e2931c35924c60e947c891091fe24114887907f004601a401993aaa4c74e447ca8ffb209a448c84380e300d22a1a610c9a12bfe30847018e6b24c6386a610c14d184259cc7ca4ab9a262540c8868e672ce63fda4f0c59d276e278455c8a6d050e244ca7e839d090625ac0268e4d1cb238041cf84491c9e117472949e183fa4b6443a887b050e244c2ce94fd23de0fa41eb896b009a39347008e572cc2113c4f054fd88262982a36c59d25c94ede2ce93b725ca51b4a60d1ef04c24e02a36d69f04c25a329dbc1fd0b3a4b6443a887b1f5f3ebc972968d04ba5a2a972d0c1216a392c1d29686a5b35194b4442f98dde27ec2a9944505f2095496c849d002600649728202939b27341888a408c37186c8d4c07907e53ebeb5391ee9c5f04fc71748cd919a20f2717c0bb2a192ece9ff8f811f5e3e3a58bcc432d5e1f0c29f882b207a2ecc82149e1aa6a51b20fec5b103f9236ea7e8b1883fb104c24581fc919f022428bc8db13c2255c1688a0483fb0a1428b96ab082637540fe8b1712c507f628b85b328c60a0414288cf2d56104c0fe8f26962f103cb3a41fda8c64e0c12f8dd5050e0a9c15982b12cf2103c0fe967b1c5d07f6564962b03f924ce9208ee5276d145e20996ab119e0a144be86150912298c2d985af0c2a0cf414c949512660acc15695eb162e145a499c9331e4e0ac49678b48926746a44994b17867a0accaf58dc91e4e1334a999692919f104c2458285119e5aac2098dd5081e59d45cc48cfad56104c1438281050a25f42d788cf12fa185424483d712fa5ac430a8b1729815ac615694c0919f01bc2b688cf283d2c5e15595f1169a267c1698b16ad3f5a7c78556ab88265ac42459464ad4f5a9c85a825d206d5a9eb53825d2d56392ab58c41309165a22aa6d6612a9a440c55b8feead131674b4456adad5a5a9ab57c02928d95ab6014853f28d95aae1d290c0ad534e04abf96a704be44041d28e5aad4f40fc1d28e22abef07e4afb5547933a551c78856a5933a5a8c94c95fe9f3359cc5e140ab99b602ac01586211f315a8e7358ffb22223e540a69402ad3f379477f80251d96144cb4f56a18b9a1d7415b569f9e16336c77f569d8712007ab42d0cf21f6395cb428fe8a94b5294196569b83920ad435256999e2224a6822825f22252486490831512515a5e363851f28895a5630a848498fb36442b694e4926746fc8b5901d18fa3a7a494c933060e24a2577c30f062a2bbab49d13d222639b4b398ffcad23442c7c88e5f1fe20d640728a86ad1f4d2c363851ead1740fc81b968b1f9d5a3688090d31fda5a2eb308ab69b77342c6dd85f315755a2687a8e551fce5a148665687a182392c85a8fe12d0b009455b5683841223fab40c30d16294b2e7599681259527e618c830f13f15a06759814d2b1d233690788cc897312e45c5499d9e223c6c7668c7d1bcd263e4d9809c930f263c4ce830f130d519687a8e55074a4332829d4c5266138ce8308e3320a53e5e40084369ed70ae4a32465d8aa61972759cf6b1d66097c7cb46f384361bcc1a8567f8d8e18146dd567d870e0102126c24d04f555e62cc86a7017a55e2b3dc3a520a559de7a1913104b64182b3ac6150726305428e82caace7140cb3a54b1a8f2343e68787669e4f403ca5896732cee3c9c1d29674acf345a47e091c1187242a2793cf2704c24432b3bcdf104c2399ab3acb47101959ce7a18261226159be2cc966eace318241cc5063858e11b41624ab99caa43d486683a51fce43d47838ab9219941261438425081e0e5a773cee72092418c12d9132a093098412f90489dcf3b9c7a2825d1e2d38be74f8df104be38bab37c0bd04f559b62078392acd724dc0448a0a961b092c586498f862a0c1c4c756698ade228c30b56678c1e0b1ab32c5030a0e4402b31d03d217e096c7845661804a00ac700565f9f164344881818f20f157eeafd92e0acbb43547c0924f20e1596e7c68f6904be3ac2b2cc5631389595e68a89d6ab875504ae18f0c81af047ca6e80f101de035c04e49a39346158c4d3565583e609eab29c189007117b613092708bcf158c5ac44e38bda138c2f35237a7ea48dc5da41a78ac61b7c0d356518a26178a974cbb5014e4ba2b27c27729d959363788b9a9b4f0bf417f82491b4d0c265098b2906122c12b25d40506962ba45c84fa18f061d02584cfa11f6e11047df4af189ee15d24f9cb0913e62bc45975641ac820e624bcc19712f1)))) (q (q (ReplayFast.packedGroup 6 0x5392519d6932b1e097c82690452ce63f424abc281050a02ac2ce852f12ae0fcc209807914660ac415a92e52a82292c8f792ef150528ce2ce852f03fa051449991ef2d5250dc972832d054e0acc9fb82dd162e3e04013965c92af1674055852f05020a142d985af0826103c4ab82b125ca58f48f78261286d255e2ce80ab0a5e07f4143816129ee2644198837112ae50dc5158a8114a629a4829961292af47bc198852f2d52098456492e505e60bbc2b789570e0d2646b358a608a5f4e04b4f40ab8b620fa405582b50a5e159615886a48a5f07f4055828725e602740358285082615b4158852f220e0cec2b2899113c727bca1b4565851a1b346818bc1074a278a297c0ab03fa0a1c142828108264b6429782ab256d14be66d82b1056a14bca8182ab275514be5ab89fd05624e4a055c3e903fa058495094f7050a104c2d985af157202ac2178cdb0a5e0a1c2b682850aca4edc05982b3244a4ac49b84565850e0274038840f082615b42128d67028a38141ca865125a61174a9085650566269e67a881f96522b541678b768acb55a49318e391c36397c7018e6925c60ae4a75452f8cbe0a1c04e80710ada0a149fe852f0aca1ffe159892b2562147a2b2d3770a3e36ea297c287013a01c42099533081e15b4212859d20920e54285845d1692559cb49939109fe14bc40f882b0aca14fc29e9046885f0a1c0fe809d00e2103c209856d02c253dc2128d670b3a1ffc19891ef209238141ca95350a16194422e842f0566548497247ff8b3a5a34a9a8a610b3a5a2cb42968d03fa05147d782b3244a553496990d11f0239347f190d520e213fc9ff80231bb608e492740ab83fa0fa40b084130b5e2ae42d98281050a4a8405589a719b60a1c20784130ada0a1421287ff060a4edc9d58395055a117467a92768fff0a1c04e8071050a28cc3ff80b294670a1c2078413084a01f4824839508ba566c2558cf516f22ca45098d9916dd269e055828707d20274038840f082615b40fe8161084a167419891ef20920e54a9a850b08ba566c217ccf5134e3f8c86790c9219610bc86a40ab850e07f41f481610ada027403884130b5e2ae42d98281050a4a842ce8b57156228cc1428287082627f4207842500fa24dc62680ab05661ffc6fec39508ba33d45a440ab850e027402d856d015637f2626cb5915fa2c649b68c4c9bfb5a3c18040ab850e103c20984250b3a41241ca850b08ba566c67a96a301565a42558ca612d0a3ebcb1684f893c751b418095328b372c642cd8b56892f1bac55d856f08c6125a2cdc6e5059e278c2cd8ab0980f0f1c60384fc9bdb177c5734cdf93ae196c9704cdb94a62a041678a3892570acc153830312560cb2658cd0b0d3d255e22f8957099d317e65880409843183c98a4bf1959a247a58fc11d23312b66658929280e701cc66f4ad39b0209ea566c09919612b2e7eb902904be3b7a55cc61509012abe0ab898e92af453403c932c89df2abc2778956955f0c4c9ce499da5462672543c6210a02479a4f0c2d1155d22667888ecd1e3659cc6f347ff850e31f4b4b832c8663226419887fe934f4c44b3088cd1cba0e9488148cd889a19ac46647d5887632ca39dc6072ce108769448cb2840348ac55d41fd83fa1bbc10092650c160872100c1fd0c32080414687d52c761b4c44082b3056a264419d81ed03ea0ce41d389ef038b1cec0e24991851a25d46958e831f311f564ba8bc12ca2340a1c1c3830716120a100c7d5040124ce143859d14c259acb4f47d583fa0acc3ea486b8a22497a3eac6ef0fa908060fe86ef04021f56319841328851cce97791050cde43f2398cb1f134e0b34565470f8dc221aa32cd623167508062d882008b832a0c59d8307162513be18a8960876b0bdc32e420183fa16241428281056a278410083a792d6294c1668a3885f3181cb3f420183fa16241428281056a27841d382f9055a07f414382010b121bbc2098659076a3b949db8ee7126618a4241825b0faa522471a43b5856a07f410086590e1e1624377840f08260ab403c84ef029a170443a8629090627ec32d944505ba142c24e845d0e6209847548e1d1d1e39ec7238e970a060ae422480e715a60ed456647319bee378c6f48ded2c5e37ba2e0cf27255113be03c83f3056a07f410086590e1e162420982ad0dde18644c382dd2bb6133c0c5817b24621b1c9358553288a120c12a850b093a117402d84ef0e62098470e8e7b1c8e170474b47319bc6377c6f48def0b83170415c844918bd13be01184ef04c21cc48b1900b2a9e0d64110803317e2042a398c3530bc646cc81280e508922a1a277c4ef2ab23d3a277c4ef1e563c947918c211de113be2f185071dee3cdc2778f3c8e1f509413094128cb307f42c48413056a0ab430c859d2ba62694918865924d64e3c241850b093a117438787310e662644130802726fe3aa24c8cdf71bc6377c6f48df51bde141c56c47339bba09847094731829a1cc413080211f96336c7d347319d5e3b04b398eb48e1f269c18a899085f30e9c0fe82870b120a0415682b513c2104c55c88750c52120c17c8eb325962684499953b08ba55a41ac80e5111a1c3cac78e6c8e1f009c08587310e1e1ccc0058081009d223604488fe8fab511417d83911b510be655c81fd050e162437782850c3216744fd80790aa60be416e944504aa) (q (ReplayFast.packedGroup 6 0x56240a292a103960dcc388855105f22984140840f14bd0be614386ef065a4ac41f4861905f234e46c486130c6e009c28285e923863e5c383861a8aa31bbcb1d859a85f31bbc1f482a70c0a18642ce856505023e5ca1a855105f11c461b982a703fa368c95080ab0dde06143178605245658ec343847f08fa10bc30c81450b3a062c1098ebb14ba2fc42b28d391b12184c31b80270a0a17a438380050e6a1cdc3e28849188650448474707a3124b142298873228915965a4852f1ebe4624019802100aa1c4438a879f104a0b6426f82b92aba4b147bd4373839607f495080ab0dde06143178607245658ec14282870b121a1c23f847d085e562410082b708762f2c00c801502620e649498d6706e60a0412882f907a612b467a88a113e602ca1b9c9ef133a02cc4c841cb850207f495080ab030a48ac14281cb06460c84a728237050e31f415382dd0dde58ec343847f08fa562403c924d0a6e103c1b98a5f14c10dce1828287081e1c1c2b28d391b12184c30d86370a0a114c3ea87ff06e652b23ffd14b211640048a1851306ae2e3a3eaca0f011224f231bcdcf2326453c1d191768c37284c044893e8acb59ac13187790f6e2d645058c4b1631072e0fe92a101561bbc0c2862f0c0e181491582870d0e11f410082b706020a7431b9199252257bc26783f2830b0a1405585890dde07f4343847f08fa10bcac481450bea0ad415982ad29ee21d40e58281030a53841f49198872b4d1c826418593f606141ca8287081e159452f89908acb159458b92408acb292c44c439593de3acc4f7840f13fa02cc9208393072a496c0168015091a5254ab48565089224a22b2c0e506b2009c088872f0fd613446cf902c830b0a1c03e83e91ace109404e9495081e06141ca85651142160658b80b28acb15946268936839702ac143858903fa1a1c15a92a1055a0acc2fa86290dde072c2c082fb0c6e466426782810c351bae2a982f719862f2a31bcbf10ad910be2d8842e8b5f194c258442f8c6e0ac40fe80ab0d0e18dc23e890d0dde53dc2179293026216bca4a82b30c5e32cc2368331169110be0fe80ab0c6e10bc19894f7121a1bbc159859a885f07f4055890d085e24ca343cbf702c118de2ce92e503fa02ac1428637056a080408e8b168c6f167421792e503fa02ac1429199266e2c5a2cdc40f2ac110be21780ab03fa0a1c15a963b0c6605640ab891f131d10be0fe842f159a4a4a217c28501561bbc143842f056618bc9158c7d07d24ac2217c1fd050a02ac377958907d251b42178b168ae71f5415b4565a76e02ca24bca6b16ad02ae05581fd023a07f4055816129ee084c9508da3240a125a297c52f16551546a4c85728a5f3b14aa28f2e892f104c24040ab8b6214bc1ce89070aa2166c55c8907050a15442cd80ab07e614bc20784970d0e0e7437581fd050215942d7807925421ffc159892b238613c44d383ce8b3707f42b281608aa314bc207839d1c5a241c24b80ab0a5e1a1c1438285073a07f42a88dfd0b5e166c69c8e2b19b515462a884978d0e241c142852f073a1bac05581fd0502103c2d7849707e64ddc35286a30aca01e498a86372c52058468580130a3e38141ca845d19b625e41308a3292f355a47598569088a065c4f28b29059e28522b4d04b04be44e224bc5af081e0a0448380ab0d0e0a14297839d0dd6197c0fe859d07a625e42408615092e362469c95e9016609842b48abb1b7620b465882510e3e0ad402d8c290c25125e1ce848108c6117431b8ac91c0a336c24b8ee51465125e1ce865f1d0655a424b86811c42097caab4e21a08a36d48274e05aa4249024bcc1612a060ad434f86512a411a1e343852f28ca241c2d791ef066202ac9c0839d0cbe07f42ce82811bfa166c1f9856500f25aa42b4882d24920c1415993f72d5a25e47c04dfd856253da343c52f28ca16bc1988285073a241c2ce92e50902118c31b95208b375024343457384a601e412884f70032511a2a8d51103f914be483852f050a02ac0fe84130b5e103c1438e0505660ac4153832302c24adc2a884b31322166a2a8c5730dd6470c1f992252562154468580131bfa147a702c9070a5e0a1405581fd082615cc1438abb2a66264444c4abb8ca22aec15a92a1246114be05582870b3a14bc20989908acb0ad42b249078b62241a48bc9170ce52c5e70294369563590400980152ca5255e0f881f3254203c403b89198082007a483c9570826103c48c8285120e38840fe490792ae02ac58b8413081e0fcc48c828503fa0a1c14089069467096c82c490780f254ecb3a890705622ac471a82b302c215444d3c013072a11744d3491981562c5c1f9841312ae07f448c8285050213e403c8e3514c227f64fe8a33113138d6196865b15612c5e259895703fa104c2078919050a2c5c710d4371c4138b630a967509023752710ce21054e4adc66d4e21816659d466d4b178966255c48c8285015607f41438281120e0c1419682b1054e05849508da3256e38ac19d8d3923be081458b936d019a1c943ba8263046e57ca58bd0911291241e7108e2d120e022458b8a009c5b02ccb3a8e2ba4e642440448a01059e279a710d2411c0b2c5c59d831914012c5e18a83131441246605581fd050e0a1453089fd2cd62d5c44c9507054e4adc48c8b170f7255c458c4b17a466282a558c2b12542) (ReplayFast.packedGroup 6 0x845968d5500663fa2583c35b13a129de84987fa94cf2ddc53689591156598a51dc25b2079256650993f316dd22ae84990671e92096c89b47ed87ce019423d83ad07aa0a243c9833f0fda22ac32f8571117621f498a851f1a1613f46c08ad327d62444211801900ea10e48838cf5103e25648218a1292b343ac87f90cf1b6a3c22488c29f1b4d15e62bc857b101d22ae1448d8120011fb694e91d314ed0b26a5890b480cb0f8c03287ed05920f9c2ac827d209210341ea83eb115643cc86690bd21f23c1c81d844d03364f6a455c8ab0556541472182f9160e2dda455c3b106e222ac4d78b7724e24e4c4ac8a6f0dc624424acd67704b641923f6c06507620dc41ea840d07ce0b242ac87ed05f25414455c2f9056e57ecaf847ed96522ddc372939312221fb418982d312b10b261f180650592314457883e7042e36bc2ba83c7087a4c7c35f88ab2aa236cc54e82a50a960e7417c900716ee28ec1b287bf0fd62c1c83a90f321c23414874491194de244491b8a6685930fac1f183e703920aac8e89001279615c48e982c900ca0e748038b99217a43e4879844d183d41269a98ced1b653ace41984e28fdb0c4c3f64c1f965229b41838b048fdb280450e87ed141d2af6981864f2762108a25cc4b9143d2a76a2693e091573de4631809920910a6e14d860f05963834455490785a62af2446c57d153917765108a1d13b6126664c89f480cb0f9c82883eb075a0ebc2068eb3120e0e742ac827d2d2a437c6d985750a6e307c8858e1700ca12642ee8aab12960224104935c8bbb0c642ee8fad228a22322eec31916f6392c7f090b51dfa17742ef80330112512a8a2c2d11f5a2766044891c89332b8c5c98947137a0b4418c80891df9019670b8a1d13b2313441c883f106a210441d879710a61f9c91e895b113e283ca2c89db13ce242c44e820d09ae4c347be8271066e17fc1689365012a1aec03284990c4a16ec293939aa217287c5548b9517221b7c2bf894917a2564a60fcc1f1501437e3769378983f15644e8896b040e385c2ba8a830a6e29fc51c85ff05a228ac48988af14d2503c2bf8ca3107220d469a85130e7e1e5c42985270c4a049c26b940d02a62e3c60f50938c42424a86cd3d905fa27ba4c8c1f103f22642759c3eb1d65414643e94b6a0873f5c0cd81991d61154614f85509fdf08042a6948c9d670e741f383af075a121422a82890c2a09ac7f7490787d6241a5bfc05f284649b41224907920e085c7594b7b9e1e431412d9042960f26bc1688ad495432a845838b7f19322dea51ac9af05a228d2759c3e71d65241e1f5848520a20724155920d23a21154144900104d6241c2b8887d117650f427e85d508ba0f8c1ce8fef9732414c7f790d9274a431c86d94b11c9d43667658feb1fca3f8c70c941d243608aa849d1731d4e59cc8115059a18e4e947f14fefa1be4e947f75053a1b24e947f45051899a0fc4828828920ae4002828cab920034004144504b9f5a3bf2824d127038d411e45582caa05b593c2b750019b6652dc13d4fd79efe42fc0cb8efc81df03bc23b4fafa39e43527ccd33b26b13e1682891109e6f1a9c1444f278a9a48049a947ed8afa1fb2772c91114ce293453789cf11513b16106933c9d670eb4576d1d123a62bb40e34e958c42352a1b9c6bf06e53a3e05283769d171c4492e4e899bd237bc2238df89c8757dc1624e35a48609ea716d645165138ae7df91bd08964692710d49702fa2bfa702c061114903ae28180ea9bfb45fc2d74dcf873e38f26ddcbcd134d367e82b8ab898bf317c00f4d95842e23026b1cd63127d12e625c8b949ac7252c25a894499872ddc63eca1f09762e52626c6e30b512cae0c384ce95ff4a3ca4b84f320612aee22e843a957307cc0f581c093ff00847f8904520fe4424885803313fd29ae50b840a94970e947444a338afe206250bc0b7232d21f6360887c942b1b0428f48bb8d7e22ea4fec5ff19211fb63f692f093cb0e2caf449d7a92e17524d3c1b30356080a4ced189030a51bc7af499180f62f32383c707225d263e68586a092f30e947374957a56a22847d183a51f8e24ce0ca8f489257189c05f44aba88212aa483c6c922c922fe400928e914339a488783a5226d0a5674a8e431cd238c414a8e8a90e755ec4394899a12641548af829522a90be617c9184912b11348b44873a2c2110c8bb47ffa57244423fdd1c722de111c8d647d5917e44ea388d4911ce6110c73e42f98e22113417c4711942e45b2383d135089a44322e7d48f25c20bf417d85cf25bd1bbe492891d128a00744a146d3a8722cea2cdca21096a286a2c4c3d5112915969df82fb1c1a59522a8c29d1ac510be19b87fa86e71b1c36786d312cd0be6221915c840336544eb41fd841a3e120e5c30d06322bfa0c2d55d258a3eec2238fa4815716c40fe80ab0d0e11fc23e82870dde562414281852c7618bc302860703960ac40ac8157023a4a3c4c7820105f210bc1408bd52cfe29841b9855112ae362431b91070cda100c5164551ac760ffcab04373815607f4343847f0dde2984b1d8372885f02acb1d81fd0d0e11fc21786ef050e27bcaa3899106e7166c05942f9815606140e582b103fa1a1c0ac81572c760aac91586ef08fe0bfc17e81f300ea3ddc2cd8040839702ac37781850c5e58ec142858903fa1a1c23f847d085e))) (q (ReplayFast.packedGroup 6 0x38e22c0c5811e5609848884581894e098477f8f2f0a2b3b3c4e38ef0894f3fc488a907f138e42d21cad165072a2a2475c8ead1bee36d474b40e78182129c27c80e70ad620b4389871f0a2a160432d8cdb2701196e014804f28fa3a322c0c2870cc51456143866319b6434227cca8909fe14148bb40e781ce13e413093810a2a37d47a88f3d088e283228ac3a5232e37bc7448de323ba37e227cd2412ad236d44bc913e81cf13e41308f2b1e4a3b3c0738ef089f33fc4ab4907f01ce4442253d16523de129c1cad0fb0729129e1d28ead1c3a3a5c72384638c423daa1cad0972016458c073c51301cd0e4e30a958909010c2e75d921129290c0e52d8a9915f62d2c64c8b4e80ef105403b830b056a0a1c10c94f72a5a18ac31485f529850aa61548302861701dc15a807701aa0a0c13f82b3072608640ad8137026604848f480c1082230548fb8f771f7a0c2a1c9c2190bea0ad4a9642fd8cb6481203bc41500ed00067af8cb323120614000870d0e2a478c412899d1d2a0ae43fc41899a1658ca03bc07708fa0bf428a81570506035410c8287245658ec10191f705560ac40c480b107ce45fcb1994970726160453043938d9a436427c87d516910626915818906df0f9cb194189850e5544208839280ef086417e848107c60a1c28a828301aa4e5430a839514c2262408c82b1055612041f1815708ba01dc19d8e8307ce1c4203bc46308ba080c253865f0d064b040c48f7700ee0dbc388d2ad139e290c29487fa872b120430a82fd0a2a0ac4155821907c6055c14180d5072a02c47bb86cd0e2229948838d2b19ca34dc3108b568e23051406081832a66125c72590b5165a3ae2366d1f901650e5617e8515272a046415882ab04320f8c0ab828301aa0a1c1ca86c50d9a25d414683e70d4243644f943958902118c22e8203072a129e37a94c2872b18541f1865f0d064b040c48f7700ee0e545a495330faa125c8e790b4872b54841b7c8a1248255a41b78e6f1b6a397a1b7d56906de0e946da913e86df445422189fe8313004c1c883d50312342c25442fd86de11f428a815704fe0a0c06a8219245658ec101800923ee0aac158958905fa4cdc1ca8a610822297a1cac145018227bc1ca8b492d322a2425384cf09463ae47448e6d04be3892253ca89028a030420883f31d72129c3888e68872b555c920825f072a24a21b7c4810a2a0a0c06a82b123ee18541b7889b14c2262666d83309137120430a95c32a76125a1b7c4810c2a0aac8fb821906de262444d49f399ca2f0ca538d2a93132c5c96095209137336c72590b521820e94530436f8902185415591f702ae570c1b7910713120bec36286cd0d3e27bc69b8e831a56271c666436f890211748fb89f3113627bc9df836f030613f41c88f7693e74b04a90889b903e125caab92412ad2097c4948447209d198e53f85291501145606a8219050e056c95094f72a5a04cc09b8515145a1f4424e8f7729be198a28ac21902b604dc09981212a5a4a848f4827f0506035490582b7040247dc7bb922b266e01ec28a830107a612b467a89f30822226a905c28301aa08640ad81332a5a4a849158f77294a01ec1e99584a40b50041e984b085eb14f45c740f580ea03d417a93e2a3f3096412d8d38a3cf0dcc23b45158a2a3ee28d6ca8921f645dc2829174a1f713fc2809178998f14142b5920f23fd2996a99928d2c792836012836d248e013a4e6cf271b65072e4e681cb141a0c3c4f84a2d882230524e6c9cd14c9272e87d866f21810c2e44d963d2a76184c69c8cc7145a065418589ca913702cc44d51978c420e946fc519384a613c46e3489b96322d1454d8a0b16a6226c5ac50eda1a2440c8768f8b01ca1a6a8c2c27b2cde54028b7cd391e563b047a8818f1ded1c0e2848702a2cb3d3c8d991751b6a472a438d13d222239ac438911c998f34e430980272a76096469c8cc71b1129ce36386bd2c71129e03b84a714e5289e87d8f8b032e3c2a4eac9d5062a0c4c513515f85de4f749f6489b815a226a8aec6491ab5189e29486268fcb2d9c5538ae30fca2e0a8aad2950001453e0cb84c49b4f080c07a8da68bbb52dcaa885dc97bf167c9764a4f97be293c106892e94a3081cb4149f993f25a045134a4f97be265a217c20d085d28fe4e88a8306222912518ca4f1462294400e8a3ea29b24749958942a2970c549a84ad1803e2b4404e51458112289a8a1c35306aa450a2a7c54f1325442e22290caa1bf4984937807aa127135426b8b62942b1afc50a5067a24e513a832c56f20bb147c3295049a262144c7fb48739bfa133a3fdc8730ff524e613d89391abd4006afb897e9c87017c030905c95a3449c07f4907920e2b42459c6df1165369e03a94509aab09749054d0585a653a24f2c31d26d116562ca89e4990f1b84aca424d816a0932641c31f190d307e00995de85d71abc17542bf86660afa01bc02b006d2c1e104931686fb0d541be4a77ac765582533d51d2a2d22ae9cc94ec91334a1c9a547ed8646586a1a1c2cd068504ee1f5813a8bbb2bc49ec859b8dea4f5a14ac59b142504ee1f183e70fda019410d928b15e20d4435e86bf04fa11ec0a2839d075a0f549ab813b29c236cc7dc8c8305560bf45338295113222ac1ad85dc91571f547a688ab1475226666192731e990a565408b07052a1f547a6889914ee) (q (ReplayFast.packedGroup 6 0x12124b2c98712c9163e9158484858f415c03782c70d9209ea163c06f20ae09ec0378013036241940d490570406047415582b50d9e1b042c7931f058e2f1c23085d51d19130e85f90bb216a41bc26190b8a0fb033499f8152a0cb517c1f280aa8e671ccc86290bf0cd6430a82fd605150514ae014852aa09f038c819c1992063113c61fc02b187d40b624692e09fbf000414389a312d13f2605582889f7b458c8bc844b1f4d2f6e08e821317b60fa49f24bdb82f6084c0e18acd1b462f6a3fcc7f91fc13ee68bf843c9df736a49404eb38afe158c0f04e4989fa3834126446b88d601ca6dcc96f01ad35ee00c82491abd34468ff8ce19d661f12557c4531a2129660ca89d092df05644b74a3d8c1636e24b7c001155d0dd61ba86fd8156104c8fb43759f7a3bec83e90b11c923f7c0108033294e42641ba826b28f21d9c389896f0dfa05347cf805492df39247dc90b321623f7c1ba827d20fa3ef477d94a72132422415b826107c242b43528671033625bc08e89d086eb28f4858907d1c923ee48598fbd1df63f7ca539099004213fc144837507c23bec844826119c242b4338819b1af627448198217139d0dd651e8289216241f47248fb921663ef477d8fdf294e426437e834d064e0c6c1a7837507c242b21bacce10966065c4e8825f07a240cc850949917aa0944a6c8fc90ade07e49d88375214928f6858907d1c923f7ca538d9d213125be83e896f14b20b341698a3d24ca2a127dece4920fa42c47ef83e51f793ee67ef90b11c9241f4a538fb89f7b529c84c4fb987c642627cfc39d23ed1db602f876d0e3620ac93a80930622366a7a0cea122da0e948e04f3d9a1653fa770c9f70426121275dca4f019932d608b8cb49d731afc9804e95a30a1a9a746d647051117362e68202900b20141b64e83942e441a739c52912551a76915869c9b4f31441444d7ba8464dcc6cd4d55972a4ebc50f4d41a682389a69bd28905f121260f9817b109134c635384189a2b07244ce89d099e34be413249958b76038c4ca4ccd841e17f41698c908a6b02942bf853492570b4c4954c9f858e172427e4c65a78240b25a7c53f048d2d2e9ea8c4a92bf54944af485180020a1c4284b2ba75a25aa592c6c12c312bee68a8200807f119401f4af98a524ab2564c59509112a661c5847495133a2c8a487fa94df122ca5e848494bf577489e4a439ffa52c48894a2da14e417c8de8d552375283626686a4940b014c942946893ff1afc69849f384aa09442a98d4093ab29bc2948a70939f474c93f8bd4933b26749f78f40933b3e4c78b8197225d050e4ea8b410632281201fc03f0285262600c829d084525e6ac38bd52b0e1b62494cb6926d62aa246ac8f12aa240c244dc023228117362308eba876b17341da856e909735c417d469386aa00d49ad451d99e251ba27ccb2507350866289823483f7119c28e85cb0c2d00b66bd85308003212c016800103f64a4a000c0d9005a047400040b19dc2269a000c161005a4664a9f847d005a08646d192a10d260f9c208919d07c227dc6d18219082a4a848ef861905660864016818b0182056c0998145054e3ddc000805b1b120cc431b86131a7213e4013808d0bd21c740588833030a504485148718d821b2434f484b823a00b2424d4f304f5177696b8c6517a900b62ee802d011d211689a911b1cce420c85e910d11123fda2eec0d9005a08640b19239082a36745168415005a0a0c10c827f02c2058c09a923924c2051414380c105560ac415a86331092177479388449093375453288711fee399c85e94a7221921161ea8fb8904b228c1cc47f98066392a3f2c0612b411e8664f920c805b03640164711872a565c89e94a71ff91b5e85f90851ff244ec4e39136831317d40c446cd889e5922362d0bb218a111c85a4683950612ec4e84581a91e320c26740e7a936164203bd0cf09ea3e22016c27f050601dc06a8287082a00b4073854d1b660c2e82d888081cf035403b828304fe105401691f700f208641f980e702ae0ad4b1d922b220e2f549e3929f1655039e03b827f00f210548fb83f301aa0a0c016847d082208640ad92a129ee305407386290c562354a5484b10d924192073c4150822035403b828304fe00b423e821902b6305409892a100f247dc1f986190726051414380c12456039c267848d0962511c21d85b509ee095402d830b14c22d645aa8563072a2a2475c8af8872b425c8bc91752016271c869430b850e362431b83310c2613e452f8395108621248fd87c72b4247fc8ab8395108a0c2c40e84e50aba14b21cac5e50ac61f92185c843109647ec3d083bd05b2423415c900281cf48ac10c815b182a04c4a7b8619028a0a1c06086e9252e0c2c8af80011b1218dc1988d390c2613e401385e90162458461c90a2816302c461c83a51b9d02c6b018e72800300045a4402d84320a1ca96802d26a615346d982ab05624802016c2192a5a0ad40ab8481072647dc208807907e600b405880e70d8a1b5caf482b119620e54b1e849719c90e5619d95210165039e0ab8009220e3e7c5ea402d8902115410c952d056a055c1c991f700f205140608ac908ba0b7419d932d220e4f1c6d384cf0306480432f8f770a6e00b40738a61072a13e42c08eb90d0639ac1308df48d07196c1308de51bbe378c4e38df88cb7386c7378e4b138e) (ReplayFast.packedGroup 6 0x161c0128033074a147219fc50312ea0cec19f8a99174a2f0ca0f825d176d199e28189750cce098454c8bc28d37372c69581ed03ea0cf419c80ab1a06505c00080d9185609844b1963b056a070452c8c6e8ccf25d45f394a71a0d161e4ba8da519b914e6071810a8a1b117458e42c38dce5872137c3350bfe2db2103c353006a0e84a2e40a984ba0984775402f8a0a16ec0118703155e479433386610f7e00bc3e0406386ae01a49d1405d88a600ac1a985bb01c62a94621869b187e199c33087bf0f8a081c0c68165106632ec6719411024e4d542ff87a70f561e943cb81e510620b0c02e8539045900be67c818f040e0594671816d197616ec071822508a600ac1a980a905da14fc407802f165e1434473402f805e018c37b40a98bfe0cd409380e3044a00ac1a987a70f561e943cb885303ca20c43c4931d015214342cf853904de161a603c2610a7a0184928937318512d3e12e82df00d22d3a075c0510f921c543df91e3074a144c019947928de03aca018e8f00a530061d28ab6968f009c0118b4707d239da499c9330332065c78d4933926644da5e3c5bb25d52e860138b4696fb399c750866d1d3d2d1e011802b1bd12cbe7be8859263911167158451088a46aa57fd6251f36113c8de4adb954a13a466347038e0611c255ecf9104b63db2502c3a3006a281242ac5030b7619bc2268854954b14142f592dd1885277e33685050a7e366c413920902ca16ec4ef41ef86aa07ba42ac5eb25ba215254cc033074a35624bccab912f12a46834825b1e9d2a265de85630dbe495a535c53d1021291e71282611bc128b612d9382939b15fc13949c98ac62c4a4d8c4fd1a16151c35149a381b206a248dc69712351b2e22786ca933f140ca29499d817a3a52375c6bd0dd5254e0988cb48c23184454c417f82fe58822a6c357228509362c9824c85c70a1c2a642bf85c60afa01bc453006d1fc62638abc8dd71b2437540d7a0ca035a277c4ef12a5126e24d87f127f124ee3058f7891f70cd436e85ff0d751fb6328832324621a822a6c54d1b66267c49d827f1e4e4d4c94186510fda095402d93d12c1e23ec00080c107c60f9cb1989a30a2e0aac4ce49a3a17a43e487a8e55219a43cc7838501055611341d293ef1521267e2a68d8d04fe4d4c9f6948b1b6524ee13f893a92df50f424244f988ba13e249dcdb307ce24ec9a988fb0ca20c8cb19493b882a24ea4acd0431fae3c240ca8f8892770004245491ba85624ec2e482771e4d23ee53e827f055a273243fc6df1d651a0e3418a6c908b294c5418b4b14891c4693d83f115711b4601980250a0e01441d285130f7e2adc6ac88e50bc6478c2d0820d148e51ba2eac3a11835166e29f95a2858f3f342cd8fa91c2a01441638f668b3751547e2451b85720dd2218c3d30d4d0b1e5a38f8e850300d447d941c808301046d441fd83e607ac0e141b18392274201ed66f007a46120d4d0650352359c0d8896f023d06ee7fa94a7217506c61f281a9013a53740dd821b00d60aac158856d084a0ad408080ab05123a3413d966f0b2e16d436794cb03fa06c46008431073a133c8038b1722621c1c5458ba1217907f61d88418837706a404e92f329ba0aac158856d05f60ad40dd81fd076230f46ea81cb108907f60d4809d00d64bcca6e80ab056a48e4038856d05560a24746827b0d9e1b242ea83e915fd06ee0d4809d29ba48e40d8c1a9013a01ac979807105560ac42b682fb084a0ad405583e907d61ef457f851b2bf20be413d8a6d0d4a18cc5508959145a4e4a0d4c2b120ca06a40d8811b03fa06ec1f280ab05122e6c3608099003e00e41d8841907ae29aa0ddc281056a06c483281a920ae080c08d82ab04fa0b1c2cd86cf0d9238342ea81bb0132007a0ddc1bb027e0f5c710459b856a07f431981b120ca06a482b820303760facace827b00de2ebc65f8bcd09e213dc2a9859a858f06c40d482ab05624194ac1889904920bfc45586d10d8e00e428f41fd823604740d881a903760aac15882b520ca01f408082c710fe026400f871107ca07f2388c2c707ca3f222c7c13d058907f605580392b162e6c62888c50916121450a839d00ca301c2c781fd137a1be64bb89c1131632644b541fd8df22a0451c891303fa2a0a37cc6f912962e4c5898ec515551be639985db061e1be436b8c99096a2a9237cd4e31721176e58882d11569163e5828a9f16f229b464c8b74858f06a415582b1056a047416381b120ca415c1018bcd0b1e0bfc08d801f007232fc090826b0376062c0808281178e562cb1987d104f608dc93e89c915fe1c4437c899f07ca176c399891b13463ebc87f49a3934643ac22390ce9347473c22190ca92372df400d8b2e8bb7176c48d89a30cde19b48559021138e47124d1c9a30ce245e47569029294e472a4d1cea7204626c48e345db8c323a2c3fd85c10bb6268c33890231363529c8b949a3a39245e422091b68bb71404337866d0bb642ac1499020933f0e748fb86371b120cc43368a8912372b6c1668b2e8df31be41ce91f701651be630c807d0dae1be44cf89b11236083453682630ef21edc97f8b28933f1ccc1f284c28e2318644b28711073a1b5c4d786f987ca1be24b4d12d1ffe1e3489046f98df21ffc22684a68e2347dc0598969133e268c38886c4978f41940d481b1058e047482b8203179a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfac1ea83e3189214045fe8c1b18ca31242808bfd183630da5ffc4d32b592ff626b84d3181e305c22983e723fe309c3df87c502ca47ec40383bf07720edc25f8bfd00b614dc0cc825718160b741778ce317fd31266168c6d09a6312469f8c2b87ce47fc6c18c2b0f8931b62298c6588a20f9c6a64c49986e14243eb4c3789a60f9cad795c91a9930ae0cb95c69837114c3eb4c0589a608ac22695488faf56bc3eb8c9497df0e7c2388beda4360de25f3c4d309792f86226845318d52f7e1cf837897ab1ae426b81d503c61ab449e922916cd0dee5f7837b1bb20fac1f183d5186e35746c795af23f61efc0288dd286f70dec5ea83ad1b792f561bd8bdf1b1e0ffc5ea84d716892f7e5ea8bdf1aba141cae095b1186e1f6c3e18b9f01b206a41634bdf94220dea5eacdd3073a2fbc1d28bd486f735dc1bd839d1ba60e7c5ead1f71ab92f060148bca86f72fbc26b84d5006a0dec3e787db17aa2f0461b4bd589ae135401a837b0f961efc3e787db004251dc6c78bcb07a235725e5c50706d12f06ad88bc09787135c26a803507420dea5e0c3d71b1d2ee63eb95b0976f01343fe933f02a12ebe91a88808a1f16849d492c90b761d1c407850f17bd2eae7438e991d2e382c6f78c071cc922c645894c517692e96108956a96db0f941d84b0782de2c1a593d26f08152c262a98874805b4ddc28f802c919f258c46788f893630a242cb827a921f411c144420b93a2082c104890e888b111471582c708863eda40bc149029a205a016c02d13612c0e01695ec88d700b42354aef805a36e2039c02d00e52b6e0168ee0956300b463249cf805a273a4bcc02d12f1209601688248bbb00b42ee40b1805a02c207ac02d01e90ed601683b4954b00b4abe4a73805a36ea45fc02d117d269e01689a694bb00b47cb4a5b805a2ac2375c02d0dd5292601696a0948300b4b344a33805a58fa517c02d298528a60168a72835b00b40d64967805a259a504c02d2bd527de0168a5c93e700b48ef49f1805a521a4d9c02d220d24d6016924a807300b401c48a3805a228a43ac02d10e9151e0168546885b00b421648ab805a2f5243dc02d1795200601689f68c1b00b4306475d805a26ca36ac02d10011b0e016875c8b9b00b43614583805a353a004c02d001115be016856e840700b41014255926a296c0448a0882bf00b42e6404184aa18640af807d05660f94055858324d601041d880d90ada562c1ad840d01a60dc436a8a532c2e170236ac9210daa029c75d87230fc62ed42e08315166d1b565778b03060e2c9a069d1311cce443482485e280830f94055806f2c9e0ab412a85f105661b5424e9291008215b469889f2808301bc13f80d304a231d40f880408dab00b412a858324d60f94055806f2c9e0ab449d85f1056a0acc0af807d046e03641eb856d2b1627cc1f48a4f08324dbc98786d51a4203ec21b846705fe15bc36d887b2a06298413187790f6e0d2458c487b92ca4d3443d92bb1156358c82f86d3193a0c1c55a48aba03643cc74d94a722cd21ee4d28a608dab0ab415a82b315a200541c7921d161a1b542c3950316921b3489746d592ca4d345848a29029a3a4a2c1c02d07ca02ac037964f04aa057c43a86290aa621ec90e827f0a3e160c1c184188b0700b4037964f04aa21d431485530daa48721adc17b24610956037959b18f62ebc12a82b31a3205ec2c14295852a4fcc1ad8b6e82bf00042b6815f18f62ebc95e85f682bf00b403789f104262b345ed811d1156057cb18825693e300042b6497b85620d42333c44f0ccd25d6a0f91a8920f275452d484d948202244f847fd841a4d0a0ffc20f03fd18c62c986308f4f37fc1d28f7a822f00b408b81ab1d051e262f984fc8e870b34426470381c640c207fc0ff095e557a34dc66d15b50aa6154832c8b0f1a6c28e85871f211a6e28e91f71f211476701851d1f29199e22682c68b0f0ebc7c9454f9c063e541f18f910a3b3dfca538f588a3710446eb40a9815241b412d8f52819308240d2874b0e9a1cfc39480c902a10cfe106874327850cf619b8a32811f1884163402d811e47dc016433b80c214f49d1433998da23da031c5bb00c50b7e2dd93a280c71514031428d829a065c00241f586ae01843fe414b920e153c4d6408f805a0ebc047402d805a052c5f041ed8a064f4a0a5c02d03da0a345e082b1175625d415982a717da2ee4229814a805b07b41468975004a00cc055941701820b7c1d2802d00a61c3438a91e30f9251bc15381f485bf505c06089751a060ac4637946b05be1c5466c87c9055a47fc6e842df98720acc6e841f592ea0acc15881f50a3634320facaaf0c4231220f6c1ed051a50ac0559417018200040fa82df17862edc12d943e85bf0a340f680ab282e030400081f528560b7c6578ce504b6419460242df851a07b4a1580ab282e0304000897503ea529c6958cc104b64194615402d806600942818513074a00b20fad42b12ea0cec19e833903ea0cfc6958cc11a06258cb1d82b5055a31bc66c814d05720b7c4bd433f8a3a25d20fac97506760cf419c8bc317822edc4b1963b055a2ee415c82df145d07b60f681f5067a0ce434d80ab282e0304000833f0b0e2f0c5e089630cce58ec03e82b5038229645d546678b0e03645d24587818225d4146851d8a062a6219fc28d12ea199c524833f17ce) (ReplayFast.packedGroup 6 0x31aa2c6c0030342371401581df0b19172e001837b0e7a00ac2e5473d89f613940d48bac8b97110c5f444e589ca036427dc117174d13960d0811709ca045c1bd84fb0b96113406c8c268b9700941bd844703be110c2c6c3d71b05110e284844289f7045c00180d91861139606c8c0e897b0e845e1921b155d11c61bd850906da1f1440381df2b6a365c6c18d6d179e36aa223c37b0a12045c0018c31184e110e40295b4881300940158bac83bf30bcad841a1822e000c1bd83e907a630c46078c170a0a56c43ec91fb0f9a1efc8ff8bf303420db40128ba68343045c0018c3106f6111c60e8c230562302c33684bd08ba304c0ef8bf8822f0dec2728505022e068401495b306da1f5c3e288072b6a10246bc83d31b2d10261bd84e5022e0684014850506da1f1440395b50f7e1f2c3eb84091b06110c6d5440986f6139408b81a10812574426495cd1426103c2088c0514d91026014850506da1f1440395b50f7e1f2c20485cb08872f3c1e98d6d17862f72204c0290a0a0db43e288072b6a1f5c2698d8316de131c5bc41a188e247dc0d08d3f022e57441e095cc8343045c1bd84e509ae51dc3ee88072b6a11c48fb8d4d09ae134c5af8b6f081e131c5ba8b790ac629b208bc47106f6110c08b81a12b9647dc6a641a1822e13941bd81a107c235220d0c50509ae114c633840907a635fc8f9866d0341102613081a18562348a08bc37b09ca141426b89f1034213ec08b84091a8a112c62a83d31a7e47cc1308bee8813135c25e83d308ba34fc69d94770fb21f345f3411788e2068427d837b09ca141401495b308a612f42c6840907a6045c62d8c592b820e845d644098812359439e84cd09ae134c1e98411098e35e44a28a1b011247ca39ecb5907422f4a2c6c4d707a611746bc8c6123e609841588d1c897b134c26a8b87098e2e020efc4d709aa240a08bc37b08a611c40d084fb13e203cc20484d303be045c50b89b309462d4ca4b84cf2536117423e8c3d26522e2c5998adf059e0cc20efc409090611740ef440989ae134c5b584c716c9077e1e980030d4e1024205858d03be21c42378c2483bf07540ef81e316b227045db84111295102624581d503be078c06a8409097a1ba45ac89c1176e252a27dc9f108860dec27285051a9a00a4ad98d9717ba1cf401495c106d2360c3df8bcf0f962f0c6b641a193e2110c1bd84e50a0a01f400181a11a9a00a4ad984fb1b2d1cf61d28dc089f735341f98bcf1ada2f741d084fb178506861bd84e50cda110c23884d709a6076c0ea81df0d5a200c39e8b4513562d942648a0f020e06843a587490e7e1ecc0a8804d127a0a0c1a48b228e7b11c41bd84e50886200c33686b90d66134c208840f0e7a13245c48a8914f51cf63368bfd17fe041c39e8c0514c201344894c058ac602244a34bff93a2158c50e473d83b607540ef81e302a21cf43a087490e52068450587fd12152ff635c86b3137a2a244b548039006177c269800108fa2e2c26492731501200e26984d509062e0400084c9128628640448a7488870dec238844d088611445fe880323ee35125fec44d23ee3522401c4e506f612cc238807d100647dc0018d3b179e0fca401c66b09a647dc62a8bfd0982200c3e58be797ce2f225fec19b17df0ac46894be789ae51d46a944e5800613946ab89f188e247da3f7c06109ae134cad58bfe89cb000c6db837b0a1211c400184e51ae61fbc6d0845d179e362c3eb8c1b089a31dc9478dc5292e13cc24184a302b227c25e7c45d07fe424a3f7c00306f6142422387d70856362c3f783d30f8a08ac6e244e580063734014837b0a1211c400184d3073e2fbcae092c3089a362c6d08dc5093e2d4a238c00306f613542388bcf075e0eb469d91ad1aa613945e44bcf800636dc6d8847106f6141426a8d49075235a45ec91f119f511c62388bce97ab2fb45e5447188e20e741bd85092b8200a40018bd51b1635cc5f7844d07a637125eac5092b8200a45e587bf0f8a1f2c40383791ac20f4cadb8d6c979f11c4014839d000635bc6e68be31796486c5e148bf881a2d7a238c39d06f61424ae083ad08e20decae583d31afd11c61bd85092b8200a400184710f8a36dc6bf88072b6a172e1e98daa80070dec00183e3117e172a0afc4a302bd22fe284839d0ab2135c1ea841307ce10542068bd52b82360c2268b5e8b973524001837b09aa0eb46a98d3b17921404272d1f119d512f636a88bf2536117c250856e80070f8c0018c0506f62f3c1f58c0f17fa31541f38d4d2b5e1f743ec87ef0f9a12f46a28443085512f61c08d3b097a0de46a944bd870234ec005cbc90746354a001cc05179e0dec28480030fae5704223844d07ce2f846cb800b1ada0e06a0a845d1856172c440848080170e7c6e04003980a2f3c5fe83eb06f62fcc001844d0015000e001800b87ce309a001c4d709a6135400187bf0f8a1f2c8fd87eb100e0ee41db842b097a002c2728c1d0cbe0e046158c128007142426b84d306da000c15883b918161f74337880717cd30165e783e307d60dec1f38d490a12572c3eb8c22979f0f541bd83eb182e0f8c69f8bfd18b62f3c1f38d82979f08ac3df87cb180a35845e18bce980b3014226822b0f7e1fac2158d790cbe35fc615d41508ba13ccb368af097fb0f8c1ea83eb06f6134c5fe8c371a7e114c6154c3786f6)) (q (ReplayFast.packedGroup 6 0x45c26b817d16be10440e1c61b14d905f60be83e707a60efc0f181c3078e31c41d28bac838707540e181e3022e000c0ca8449056634720eac1c302fa131c1f383d302ee045c0f1802909ae135450c8a0f088e284c51081d5081e28742b1840108e211246bc41c382fa131c1f383d302ee135c26a841b03b628645078447142628840ea840f143a100c0e141db800605f426383e707a612cc08b81e30052175c35c86b30d5a076cae68b79081e2dd421681950cee219c41d847703be1f5c28185a288ef000c1598d16885b0efc08b81e30052316c0ef8c7683b705f425084a30006131c1f38177077e078c08b81db18ee0acc918851d04c228fa0edc11709ae041c21689ab0002076a216c117032a05f425080030b8e131c00182b30bee164443a8d22878f0efc0f1811718b631dc28395c082fb05f41438177022e135c2078a0f03b7139449e417d82ee078c1b18003078e05f4982840d078210441f98a2911aa4ec425481f30846171c2c8840b0792076c2339563145e1bc44f7832d0949076e35981db09aa2c2cade8943170626749da8aa287931a242b888a309f905f61e38177022e135c5078b67011224f40008415135611dc1ea83c902fa158c12f8b6b2b9a10b41df81e306c6000c62781070d1a3104633947b156111de26b83c7022e05dc5078089127a00044d5842d03c60d8c00185d70d66076c35683f3094a1a5c23b43c7878e135c2088a6888ef2dac9d095cc878f05dc0f18363000613541e3847708320f041f989d114ea28a421684a9094a171c34b85f70aea18243788546894b0efc0f18363022e345c2a78c4f0fde349223bc4d7081a29a2216c3bf022e06540cd8c6a878f05dc0f183630d72135c5348a7f14a6244c98283c12a420fcc2ac957482fb0efc08b8c77032e37120bbc3bf000605f4207817707ce072421683c70f5910b60018177077e0f9c0e48697060a15640be840f0bae1ae435984d30d5a2e245c6867510ce20ec5de8a7a82ef05f4207840d0316078c1b184d309aa05dc1e984c9099a56e45c08b89171a2dbc20084490386100c6e695d5073e11746b94403822e078c014856308e2361c6bc84a52b7d070e08b81e3005236dc0e18d7e88030efc08b81e30052316c63b81c38ac611c20bbc17d077e078c1b18c1107e60ffc26083c302ee0dcc23a417789a605f41e0840f171210345a984c107fe100c20083bf1822000c2eb86b90d6e1ab40e18177085a349c5c5442d8c1218ac21684768387134c0be8411128a10345a983bf0d5a070c49a821713722ccc64e87a115bd07561df81e306c6000c63b95d5086636dc2868d73073e37320bec4d709a62d941df817d07a60f5484981e300062d7c0ea84fb18d611046308c670866143462c84a518e113ee26b8b5f09a62d9484981e30006113c2248d971b5610cc2868d6d094a37020eac3bf03c631dc2278dc482fb134c26b8b6502fa424c1df81e306c6000c2eb86b303aa132c5b584c907e607246c981c30ab20c144d582172bc62c8c3a18ace89cb022453444c189a6135484983c11701129608b81e300520e7c5ea444391ea20920f1c1e31f3e110c6a68117000612946ab84c11a26066c13082b5036113061598002894b35242218d4d022e000c1ea8d3f2b5e1f742d88807094a12f651494b710ea558a252c00309a6197c34b84c10336344a221c44307ce355a221c11707a6000c27284d71a7e51dc3f0872100c2000c1308c29056a31520f1c4a5081a045c1df8443094a12f427d8c550006175c35b84d709a607540f186ad16ca05f42c6893d099207246c981c3060a26ac10b8b232ae21ee439580cf029a35249c395ce8b1b0efc22184d718aa00044d58bc9029a33aa27dcc5509ae10345078003032a065c26b8d4d1a261a645b583e7082610546ab8c0514d112f625e84a589aa2d44252800308860efc62a811714160654272c2b31a251296adc84430006135c26984a516a62d1460c817d07fe0e2c8c783f2894b0efc608800309ae134c5a98b45183205f46c981c303d6461c2c884f10c22102c8f3848b094a21d225ec40d2125110e1df83e10886000c15981c888e356bc8f58c7e8887045c00183e10886111c0cb819505663492223c4d714161034507444388860f4462d95af0fb21f340d08a1118b1110e5d683e117ba065c50583af17b10de61bc81a117c50efe15a8002822f000c08b82b517e5045e08b8c2c86f7134c227802b0a0e552a08bc37b184e0efc6098443181e113c08b444389ae2e9c1f183d128ea30c460b87cf0fb656c21dfcc2306f6309c1d683bf089e110a1dfcba718460eb41df8443a3ee303a1dfc3a516910dee1bd83e1181d0dee61683e707a630c460b95b123f61efc0288ba6822f0e7c5f68b5c80070dec001811723ee0ebc611437b87ca000a0d0c4d709aa569a001c11706f606842728003077e303c6a6845103523152215d5b11a7d0efe00184e50342045c1bd844d17c206a4613400389f613940d0858d004a111c0d481a10b1a13ec012844709ca000c1bd84d30886172c25e91fb0fd610ac1eb847123fe362c6e287c5077e201c66284bf031615b22e5c58d09f600941bd85090f7e0db2221c00306f631ac2218c768b1b0dec0018d5703423534ad48d3f022e0f5c60744fb979206841bd84fb089a2f7227dc4fb09ca06842e5858d0352) (q (ReplayFast.packedGroup 6 0x488c1a98541025904ae870802119ee13a409590cd00a22adc3df859f23c60fdca3c825f04d604b603c903a82570f4487040df874a488a033c12b025a0d5c27f8513006608841cf90cd004a0e9402894f50bc6239460087bf018208342d091e3043251e409380a526ce0fe4783842f0352019c00180df0ded0fe68fd806128ee10a45da439f87ca3c1c13090bd05660a9c90f90f8825b04ac1ab84ff0a2600cc110875b0f8e014486683e51e0e008403082610e0a42f415882a70006038c83a412b86ae13fc2898033044233dc1fc88130eb6204438d87db10561f1c8f6856700a208642cf90cd07ca3c1c0108061025a51dc63f870528fa568405383fd041205bc095839f0fd10fe627f83f90b3e159c41688290f8e2074028861d219a0e8c50890d687f333dc1fb90cd14220f9486b812d1e0d0fde28983a50bc60fe41ae412d89fe08841d18cf7004201840968709015a16141fb84291036209ca3483f90ad510a62da803506aa1f2c8fd86f709da5074ad080dd21d2115468f43f98bf618ec2ec86dd03b6213a1fbc061004213fc1108511006a0e8c1aa81ef10264e8c4088ca924321c3438b87db23da1b74a2d959f18fe568410c820d02d218fc207412d80c21c241fb83f900420884288803506aa13fc6ed9479274a22942d087670ec6478c8f6812d0e261c7c3ef882b10362044a2d959f18fe56842b594690c0210a410681690c7e125424d407780ee13d488547578dca1b845cb475593862d6c026894c81f703eca41474984424e8a3a1ca290d121b0c1e4473d911a54f2397d56d15291b5645183b08287050cb1346bb804e008c6f3469994ba1b54af24695a0be29b204bc6990d2901ae04b806f00d626c2356c0230572053407186ac8d67359c2b68d5e8d5b044439785e9a3c6059460493c4881300cc20b436582da07943d582ec858311f494440c78112098c063877a848f009c2f4400386ca000c1f08f808007000c7c683e706c9000e0018eb107d20d92001ce011f1600a42838353188e0e9402887bf0f92478c38a86bb018a030c7ab82210a263004019946f28f2178c02a81270bfe09ac001823700f249647c187810f0a01843cb81e50dee03a416040039f160e947ab85130bc601443df91e328de17fc0148c010b3e168411085070d7603143e1882b0f921c84904807d0ab20d4c1b284b3188e3da4b2d853f00be091c4638d9b000610221b2c3651d621d0c7c686ad1efe098435946ad9c021d0c7c683651d621ab47c080291f161cf45e587c90e2a1efc8f185071f120c1435d8f57018a3004019946f28f20154093875f104249647d081528e873e2c1ea8f831c0215641b28eb10d5a3e047c48c470e7a3d5c2a1c06100a21f2439081930f7e47ec8f185030052144c0198c011cfe51bc5f585e311ca1b8c06181270bfe15fc23b84950a860ef2368c78706f11ab635691f68d670d944ac81b086cb0fac1f28f811f1a0d947c585d71eae1b44700436587ca3e047c5873d1f1a141c5d983650f7e1f248f187150d66380239ec3a51c011aceb3086b28e13481ca3a46bb9cfe3d5a35cc6890add1ade2788c208d6701f47c58f57006651e4a37805300aa0834052812720f91ab61d78f86849f16ec8f2418393c6060c6a184fd049e4d8234ec9650d1a4afa34cd50905a6278234ac98d15ed1a3618a830705a62c52338c68d0ae20c2c338468d899a19c42fa959c8ce319c4266832b0d1a318c763809923a60b2a346d37709ae22ea33ac6810d1615ba338cc511731199e0b6823923b110069c684008c23158c8a545cb93662c0a2d1c6bd069e0bfa218c431083116361e8840a8a9f294c4af8a2a8a8f1184241451d81ca458a28dc2132a59143e284953089f71014a8044e5acde146a270c0011b4d135e34a869707d6515a26ac27729b1000e001850e89a7000c40b433d80060cf2260c00311f509be001826e894b000c59740eb800603aa017c003005d0176001805c885f000c21742bf80060afa250c003248911de001937a88e3000c984437780060dda223c0031e7110b60018f7c8857000c5d140df8006037a207c00311cd102600194b28807000ca06440180061d521e3c0030eb1079600181e4877f000c384439f80061d5a1bdc0030d750de6001886c83c7000c41841df800620620edc003102907562f9859083431ba434e417d80ca122a0bbd62515fe199c7df4117a346076463c400b96b2282c25d8b48800705dc0d081d517920754675800303aa045c1eb83eb055a002c69f8d5719a20ae4ad88ed328dd05de08b8003056a077c15983d707d605dc6968c711b9a05f40f18dc082ef0e940ed8cef02ee34220edc3a500060acc1bd81771a66076c0be83791b890dee62d8d1702fa360c1bcc3a50a060534227819912a9078e338837a83bf2f8c00181170566140c5e282b5055a2eb45dd83e901c640cc5ee400b8016324c5088c8c8343045c1f28d5282ef2ee4a40400b82ee002c1cf83a117c5002e0ea800a82ef07540bb8bc903421f3c3ed811707d60f5c2158d5682ef000c0bb850317be1f2c3df8369056a10220bbc00306f21f3c3e587db0f7e05dc15a8c7083b7000c15a8c7682ef135c2698b9f09c2141c1db8177022e0f5c6c541d587ca045a0bec3e9022d05de1f5811789a605f40bb8a1b022e135c5b28411128a022453d417d82ee) (ReplayFast.packedGroup 6 0x1eb64a088fd05a624b21e3c0cf0e520f1a3d0ca5318962a0a3c3c48b02ed1db636486bd14111d8e0b6864109411d7e37892ae8eb33c3c13090c48eaf098476f45cd840617347dc4753a54e42f238ec4790c6508061009505056d1c6e00984230079130e4ac84c28e2f22ec1f38eb88e1311ec21d4705a8aa3d0a37fc3211b911bce264930483ff0b4c09388d311ba07fc9f8889b11ed1ae61a682888d1f0f9c828466f938659644b6459f84fa2a7a127c24f0b3e529c2744667989649a4985461d8d02133a26dd289087633f20d7cbf1035d106e08e9576835f0474abb8b1f0642047410984b3035e1a3cac484c91c5906be58f81af09660cac59d832115e619045298b29060a2ce426d886910be1ebc3d184c9166605d4a42885d245a4d2420d8b3105162a544a988e91269057608e815c89531b1c254460196da10622fdc5110a2640422f5c2372cdd078e42381e28bbb0ffc1f945d993720b3456f45a3997a019a2cfcecf1dbe3abc61c8ec8849f37a46fc8de31bba1884127458d9d9a271c7774545875e3f0a2a1c26114b1145607182b90bd113e68fb82f889e334f442544e99e5e145479541b180fa06c209fc13f2cf907be099815a81ef08840f7405981ee0162268c6e70ead03d60f980f488d30ac415982c685030d54140445784ba1db2220c5dd04050bf60c382fc885f0c1453243c38682592a19fc4531a210b7e32a891081eb079c07a42bd852e0b1211ec23d1f8e3e942208fba847b5594227932680b311a4a388058840f58d4a9e4193809a57f40ee833e831f1bb4641938b0d3d0636245810d843654b2075c01900de357a070c3eb07d21a8a06fc34925fe1d5a046c4f12ccd01a61e1840a80c71ba491a856e80a3006c529403789d21062017d23d0f46199a012c0510566014415a8003004a0f8c01b802f07aa15640c6819312b2037c2278063206a088c02f87f900d2038c156906e80d30d4c01386ff0e021bdc38d87350f7e0234086804d13b9018e0c6825b2072038412d8cad00c640fa028c02507c600bc02880df005e0094028818d004200dc0c98b7b0b620f542ac80eb089a000c155806901c208942dd818e832728ec85f418f8a120d4c1b687bf0f8a20cc2f5865f0aea14dc4078513139503ae0288b7b005e00940c6803707aa156408091ff12b21f2439c880b00d203ac070418d9c46096c72540eb80a22dec01b802507c600bc8ff87c5100e4ffc0759035207a19bc8a740eb806601445bd8025005e0f548ff87bf23f600a41a9825b09a242e40728c81205a42ea070cfcf04b63f82028c02507c600dc01783d50562000c5d9802700a2065c0c680830322433c81e8e5721c643fc2a291ff0f7e03841458a2701d63fa2070c50906a6000c83b822d1fd101a66648e3720e641dc83c8fd900c70e942a14051805e00941588003004e0f8c01b8bb307aa0a9c02880631c9a432481b8fe320e20d5c03082230066225a031c003004e2cb461f800f01c2038c6df8e371fb241e40c980ea80a3000c0138bb30e3a1c8439a87c90226038c6df8375045641c201bc3e7004900be01283e700ce00941f1802f07aa3c247878eff006e000c1588de505563c2c77e88551dd900de6f28eff1e123c0c7718f0f23fe1efc8fd947f1e0a01a42a283bb07ea0ef424687cb0056113428482230b6200dc578955109f24e5c7808f0b0a22081c22b941a806f3bfc7848f031dc63c3c8ff87bf23f651fc0348545077a1f1441987c91806197c9c08051054e3bb401b818e80a347fc3e2880702023c242268959098900be1f18eff05663bf415a800307ce3c2478582ad0a06413c776402580a200940318efe804b01446f2823d00a23c3428383531dc614fc1118025074a00bcb2d82b50ea64b9c289803315320b7c2b582ab28f23bb411d85bb057a203c9d1870d01d210bc02a402f847a0e94028802e8ad70e94012850719950b7e687946e805f3c34ae1830505660a9c3a98eed08a600ba11ecf0b00a3570c02882b30ea5014602880632afd0146ae182a70a1200a41a9823d04be388c81582250b7640fc02887bf25ce144c600855d101d08f683d85bb2082088c72d850900520d8c1a9910123de4b9ca588513047a4952031d5c305660f4415382b125ce1d4c001822100c63c346f28f0b1e063b8c77695350a0a008c1ab806901c60b7a031c221004e018c12f903f1c4640ac81c80e30b760cee1ab833a80c7088472d9101208241ec872850101c6018a2b3c88128f633a22a0c6e50dc629520d8c1010966065c0d844f58c561a2c61d44ed82ca478c15c8b71001a08620b1c21b06a21bcc0b143c5878a10620b1c21b02c604cc13e816124764984360800109da30541cc84f103520aac81785a304a64c1a276d26f0002106481783c5878a102a274ca170b19126e2bf80a523ae4ce4138433b804213fc19d4495878e1e0c13844298d121a5c1ea84290be6164420581eb06a110a61ea8f3687fb19fc35c43f983d207e48e98b0287ef59bca77439f8556275a096c48b00cd04ae0878a0081bf42d412d903680cf395487a8fe701be019c87b812b025a037c03390f707d63c1c67b854307ce43ca096c0df00ce43dc1d2812b87c6433206fd0e101be0f5487b40dfa1c2037c91040678a7a019a06fc02121c2037c095812d0f7e2f2c911412da1c2144c8f1947904d6)))) (q (q (ReplayFast.packedGroup 6 0x1724387820f06921ee43f394072a56158c553413d80021a3c1d3413986420784141800102be19c413f85c3050e00040af867105060c8413f86d901b2035451984b3060a083c31c8349027a04e41e984c90d5208dc60f801e8db3172437086e7172518e6166868f1471170e14385c888ef0eb4232848285ff036410a80d50db21c5c9f241e184fe0a0c39884b3050e1c7c0f0800102be19c42e480d9042a0c840bd93e508ee18e415582fe88ef0a0c143800102be19c459d85c9152a2cdc37f8abf0afe0cdc36f8477057610442e141e1850600040af8671041e0b340f085c10e5e0c5437f8ae68e5f1bfc1d341e1850600040af86710e5e07844658207155507860008671050e21445538b930dfe1b849a88b0f0d620782398c15f0e3e0004338821501b2151c141827f050e17242e0820f050e1cbc3988aa717262c3c643823919e11cc620885ea8e5f0a1c53f88cb145517062e083152c2d17262e48b368e3f0364141800102be19c410a84d50e3e12cc2a385b28e3f00040af86710506135414389bd1382265c2d9827f062a25dc103857f10de074454488350c7248f498995808b67000414389bd1382265c4c5827f2aa625da2a3c32124fd1356000896a87f70014503415f82be0a0c06c827f082a00945158d9d0a8e0dc41438a7f000225ac52980bf0f721f9c208880282bf3674171827f01aa0854000828700ce16cc058832129321354129825112ea105427b8019037a122c1fd815f10ea0cc465983028163036410a8979139e046c0588717882a05022d9c0d9042a0cac26689ce81f7118410180fb09ee2122051ce5b1c9a028c6f2446fa6662ebc2fa846f10ae1ba42b787170646036c0009615255e09fc55281a107a6155a2a3c331004a29821fcc2b523590506000848302821194a3d848b0a8e048408080d90506367444082ab056a0ac4a2183f9239a0f9c2d982f10e3e2d2456286c48b670a0c00083a70b651c7e17889a48e1f2d9c2b18b6a8df71bec70380211d6d1bee01180271bd51be60008287158e158c398469b80020a1c4d08b1915362d545a293cd017d1a3e00088510ac6196233ec5f5034119de2e485eb041e1be22f5c8cb0e7917265298b3b152a326457945c38e5e2c8a0afc15f08791506373854114ad16ce1438a7f00a225aa077c11f2a0a03bc24245ab823a19c22cfc2830b3d06e60dc8aee80ab5414add8872809f00cc0138713009e015439b80e30bd214e4294808914fd162e2dd84ed151d134e27f8dda829f053c269455588a61a6a25fca6114a650143138a8087f7464c455436f86ae38120eac1d50e8610a2197c5b30de90c5e51a8a7085db155433e424589ee17142e48cb683b330ec2fb85c308e5073632795e083873a4c707419d896617dc61d85c5095a0a52065c211122501c6038809c80ef01dc00140a397ca388a049ce4b032e0ac400140639a6e0be40798176800f001c3f5800703160c5c5828b750b3e2ca4373893f04222de49a68641114e1ee43d9872b0fce211c03181d902ea05cc5b780a30bae224433b84bf10124c8c06787210042024a051d22b284e31141d992f716bd018e18b8b0516f2167c9a68641165224fc45387b10f460bb411b8b7514da202c2b18a9f115259bc5af40078b3e2ca45ba8317160a24fc509832f0f66211c3d887a30f721cac3a7816d0612084446f88e100c62de4320935518ae0a2c05181c3033a040407182b70bae2244387855b000d028e18b859f00c60cb2003c6e72646325c06580a101460914003876e80c7167c5948b75062e2c1449f8a1302da0c2437385f514da186c63c955509662d7c0e695850ab2018c9e78599153d07365ba8639039a356c2f58a9e862f167c2c583fb062e2de42fa865106460dbc94f4317942624fc5948b75062e29b42b188a9117d0fee2cf8b290b562de41fd831514d90fee49f858b081a2d7c05383fa8b570c842fa86e90ca21bea1fdc59f127e2ca41088b7525fe1edc41d87b90fce1cac190818b0b161b9c30c840d16be1744067857d11522ed41fd8061004216ac2ac84ff28d24cdc4118b790e3e158c049458b94da2d245ba893f0b3e2ca4373858b135e01341f68a130dfe327456a458b94da2dd43738bdb14260c4c08b956f09662d7c98282950646162c0c4459f8b3e2054509893f16ea1a3c5bc80a50afe4ebc5364819846e0ba240bc0c303391a3e19485f5266e48ac3478062902b1bc45ba87eb16f209f43ca8a9f14da3264582480b927e4ed45364805ad2a019a333c6672876123c9a74803a66229a2228cbf50c6e184c2298451231618dca8d86128ff3144c0f647ef94a2549a3f5c5f5099a48ac195963286ff047479040a986fe02a478f47e9aa720cb23ecc5910b111c560d38b8a86ff02a4697400580561ce4085800d000a114c29c871506c60dfc3ec8f4100aa3a823ecc7d900aa1fa23ecc7d9074a1fa61568e408fb30ab4854437f8e2a1ce4002802b0a72042c00687d901ba112415687e9163a143422a83a100aa39141bf8e3c87430e846e78e4487430e841d2909a8fd338fc68d90a28fb31124229802b02020dd43ec95431a363a623ecc02b06c610ec22a845d0c6e01547558e8506ff140c288837f0f961efc5cf45e9857217a49014235857208d48f082d88faf0f5c2054471824e11c23e6c4bb011250c23e3c2d31641) (ReplayFast.packedGroup 6 0x444405583530a0e44c42a38bc111ca1efc0a487cb0a3644742ea861f0b0a04545a1825f0b35146e1d6851a8a8f0f440008546892f125c73584e3227a3fec019800106c653d42a3c0ab073a02cc28dc3ff0831138e1f191111cd600040d48f1b00420f547fd82ab056a448c0199087227e01844449131223a0eb41f3913707021ffc4dd912889ab0ad42c3449787a24442249c56d088f062c1568703210d0eee0008f1b0352161c01584531a5247fc3df87c90f8a47ec39c883307d60f5c89e91230a7a003c1dd95a107d244dc33588cd23b6124c271857d0b6e1b8c223409da5c2421a007c00f00b6485404e4495acca2e7a237cf731d82097c7e5442d8a720ae44ec441582ee207a208d3e7261e10921a4cd670a190d0e01a841685ff28cc19642e3866e1252161cda924610aa6000813d0dfa0a2209ec497027a308446d413d892e0a64126813d050f007c155858e827b125c126859305323de400f827f1abe2c342c7842305160ab475c88db16322b6409e42838556599a13fc01f054e163a12cc5b10d2e29f4aa882a882eb256c50e8a1b13b6287c4fa89e728b20cdc371864902ea17fc09384a0842b3a048c683a52315078608e851a83bf278c36b415f890a019a0a0c54b20b622042ba413d96b2282c5a58afc8273279c166895a81b705b40f240d98902019a06ac5ff03bd034e00094772a1e485a060d2b724ca22da058c61508764ef494440ad94de11ca04dc48900cd02461248ab080972f044068de48003000402580b1046e1054141827f08221a6a000c04b013602c411b84150122000414194fb015a09fc000828701aa15fc0608b39132e2ba429494f91072214c033931d0912185455f40c1850e0f0c3d8862701b102b6025809b016208dc0488001050653ec143827f082202b2025c09b0506034c13f80c10162012c04d823701220a0c00094fb2a4203542bf80db167253e441a923d08224dac59140db8dce257c1a485290f62036691e8411125103565548a951ce625da060c09b082a000414188da8097026c20a80010506012c0608b9d12f9030604d84150002122c058804b064603041718d9d2a0603642e194628183026c20a809100020a0c06040d3850e036c59b40b1882a0244000828329f60a1c0698a7f013602c2069c0d9004a026c04880010506012c0698b9911de5482069c0d301b2009404d855904fe10540488001050653ec14380d502722cdc46d8529167104e600088db01b6232c99240db80020a1c09c40d581a60364012809b0ab20244000828329f60a1c06d80d502732e4416989bc81b70a0c1438b3701a60364012809b0ab209fc00082830096169c41a923d17322a544778af32a2a104459140d5aa4a169a069c09b01a610540488001050653ec14380d514fe258c25f40d581a60364141802500022e62069c0d9082a0a0c02580911b3a000442b84112cea034c012953b11b5034e00080c1a9f60a1c53f80b1ac3e12fa056caa716ce2cdc9b5923f0785026e237804b85060a1c04d8b9301220004a7d8a7f166e10445b38c870f6248f4025823726d602b2025c091000253ec0258b1701360a1c53f8b93143a2cdc64387b90f5e199c5c487b10f4602c458793fb015b09fc553409b882210540488b1700960004a7d80c114022cec58c8b23132e1b7c2be85a9107e20d442087e7247a09fc04d8a95015a4dacafa823716624f7c55f842d02de02c459940c184fe17aa058c7e9291d012e20a80b10096179c530404b81620a1c208841501222c5c13f8d9d009659d4060870f0ac628845558b3b18ba1ee405987e7065a57d49ef8b8681832c5c4e88a2b0f4229a43dc87e7016657d419693df14e9012e058841101222c5c13f800129f6030409e80d313a228ac3d08a5312d628e45418a690a9e1ed43dc81270abe14a439f87e70686012c502933081a704f405882870822105413f8091000253ec6ce870f0ac6288455589c116762b9c06a80db0586049c03383310f72323c0b389f281630a1c208841504fe024453f8aa7172628745b38b3716aa312c3d487b90f622c3c3f3923d280e57d49b583b3170608dc12f93df1b3204f45c4930307d20092048c2151b3a0004143815f0ce20a0c06c80910ab21054171841107ce151c13f809b14fe21445538b0f16aa59d411c82588137000414385c90b8219da048c2830002057c338809101360c842d984d48137024426a81e10002057c3388091082a026c24180d3028209fc05840d3850600040af867105fe261a04dc1e1012200040af8671082a3f7c06c8d9d0136170ca81409b89aa02460f080d9050600040af8215031636740608139082a104404d827f01a61a3c35480910e321c8440e87c9201e18e46ea8a63178218648a38e7528d245a231cc2830002057c33886388d5303641418d9d000249c49c18bf714c51a3e77382610b8625e415a82ab1dea3b5c7a189c71e8d034e6ce8753056a4e4c069414181b20a0c6ce96990c2a1be4920825f14be3f44a538a4681371054000848b03c20354141815f0ce2085404d8141040605e449d813c81371054000813901b210440f080d50506057c338821501364fa4ac38179123218e6b3a813c8b8709849c1413982720c8418281e101b20a0c000815f0ce23674143841107e60ecc13f85c30db217245158a69041e23241a445c38db2)) (q (ReplayFast.packedGroup 6 0x25431281ff01c600cc01185130a0216ec029870d02ca15e44078aeb0c8e0de2108c21109e900b6592802c80030004223436780020d9a007c001001d1cd600089b08823000420840cb8002032a0eac00103a901c600080708e6300043f7472f80021eb2003c001000d1c9e00087d88c03000430042558002095235cc0010d711c7e00090908e3300044844037800200da1e2c001078904ae000812a8c8b000432246b380021aca214c001085110c600084308e2f00043aa458980021622105c00104151c3e00088ce8c37000430d47018002243a0bec00102f91bfe0008e8c8df30004a5546ef8002293a370c00122991b660008a508daf0004568413b800204ea365c0011dc9019600080648d5300046b146a580021bba34dc0011acd1a3e0009272884b0004212467780022b5a333c00125e5196e0008920821f0004087419f8002067a324c00111f118e60008d908c5b00045e8428980020a2210fc001043d189e00089008bd7000444345e7800222122e4c0011225170e00089268b83000449245b78002248a2d9c001122916a6000893c8b4f0004482459b800225222c7c001126d161600089428adb00044a3455f800224722a7c001127d146e00088fe8a1f00044a844f58002242a271c001129d1356000892e892f000449844638002252a221c00112890e3e083833886db0e3c00f434990fe2c4218ec31d239a1e520d8cb610f8e26a206dc33301b506a60d48e5f28aa399a0d4c34906da161c0d48e6f08a629b20d4ce6706da161c1a484630352379c0d88e6900520014281836309aa11247368e6509ea110c5cf87c90e420f4c73183bd80c231fc0c583bc88870e74059850d08ba005422143bd8a7a1efc3e191fb10560ef43b0848d1115118e1a48a6c86db0aac15a8e6f1c9638e41b68e65000a18841b18e1b0cb613b415c851b073a540c3cd82d908ba220a1b6c46300090d2672581a91bce00141a48e2504be39b41ea8e6306da399424b858705560ad471c8e6f08c7118c70d44978352379c0028ca7089203943df8b73092d0db60d48de70692389412f8e6d07aa398c72580050a060db43df91fb1902123427185870a9e0f9c73492b50e06143a2a7c5871cde30e49708e3889c7001415a82ab1cde38e42768e1a89ab113c24bc3e71cd10db60d48de700520014281836306d20db41ce80b32a060f9c1c08e69089e161a1a4ce4b0352379c002850306c60d4c70d80ab0442144c2718e6d1cce146c1d6854707fe101424b8e6323f61f6c29e87bf1026310c2da83f309aa399422e941511ea12042c38875069113562dc844909aa39ba2a3c3ad0833000420c44978352379c1fa83ff092d146e00285130352379c014850306c63984059836903da1efc31091e31cde0864287c2ad1c71138e0028e1b0a260d8c11b81a91bce00a4281855904ca1dd441b850f09c63984059836903da1efc62687cb0afa187a271ce4b000a06a46f3802906c602ac1f38e691b66197c271450f86c602ac1f38e691b66197c0028e1b0a26392c0d48de700524a6405984e389c639bc287844d0c423382271ca2912360f22251c56309250d262298e6e8353128c28d8e25000a13fc72580010352161c1f483d707ca39a47318e5f0d961efc8f191fb28fe39942718e6f055a386c71c87030432399c0c583491cc1146e72580010352161c00283e50ada0fa41f58e5f031639a473685030e0638e41568e6f09c71884335833e89470fac7364497a8ee398a249c6fd16a9086615c803b043111c61a9925317810e861d0909521160e8c71d44478132087c3ae442d9bea098475444278ce204b2203cebf1e1205346f943bb8ce216ac94e4325a7960c9415686a4876712eca1843678b62162219dc33508e10a3691581a12c1658520a4d40b091504e673c8fa5212a402404ec14d0139044609c8a0081ef0a6400f405d965a3404881805d20f103167b282611d5d02c612e89de813b038c2f4401184420cea002d0c1018a444400280c30b0e00ac07b8f1b002244dc227883d0f921ce41468e6a802303dc78d80050186161c062911100560f4c8918061002220f43df87c923f61ce4ad0848d013a04440618726813b0394071809d2251004607b8f1b07a6448c03080c30b0e0314888802b06a600042298449227e44a42e380111ff60ab40588e6b0442421c0a6803301c61c0439a842c8023030c2c380c5222203dc78d83d322460184002802b01a61c8463f81050186161c062911100560d4c7fd8e6b044200cc00840d38a0e1f243f0882f17820e7406940f787d244dc00280c52222030c2c3802b089e20f43df91fb07ae448c03e850700020eec89f844709264134a3f8c81225212346b38d20800b44c489e85b10186161c062911100020f9c1ea83eb226e448c78d8933089e03dc20c83f51cd6053400280610f921f846ba8c9481ef0f9c0618587226e0314888802b073a0eb41b38e6b223a1f240a6862c8187030c062d4552261030e271913d0186448c7358ffb0066088400081a91e3600840559131018a0eb420c83f5080e07d41f982ab210e03b4894845d292e120c25189b2818b4444283853d00c20d5c73580330442008488e80b317821efc3e591fb0dee03dc91395a1084e16d422a928f2251030e73584e3227a3fec019800103523c6c0108d290766125c06180c507a2) (q (ReplayFast.packedGroup 6 0x1acc48393810a521912053c57100c60dcc2d88069051201ec00c898901fa4b1c5698148813716c403482890ae2018c4b383e706e601ec350832b064616c4034828904ee16642b8806306e601ec30a83e707c60fac37c95290562026c053847b00c601a430a8b98814f00945d98a6c813716c42ac8177082a0094365407b8d1219fc559878880d30ca494581eb0b622ebc61e86ed07ce018c034898f10fa01942c4838b083101a61f583e307aa0ca494581e7025607ac2d886ed18a2018c2b8837307ce19fc0ea85f30f120ff437c83c9156653641ce813f0a9a01ec00f82b501ba077c05392b500d202ec0028587013630d205dc0bb01fe066c7e394a71ec103fe76094a71d5d02ee0cc81950f8d026e00285872b22140c08388e480d301a47d18ba10135029e031857106e60ca494581e707aa23c42d88baf187a19fc0f481d5273e0ff42bb86ed0f122acc095820518a205d204dc1a91e224114aff95910446017c20b40698fc2161a031c3e300c6050405d958b09d601a2031c14101760c9c5cd86bf014e16c4aa88db3153a562c034827d15e20f9c1f587bd02ba519c631806500c6026c1818e332706540c12d8316817716c40538db32aa215d4034814115e2060405d80ff05660ad41f183e707d61ef400a843f18f60a5430c859f038608f44cc882122ce1fe480d40ff87c60f9c05d85b1014e2bc40c08063031102ee03480a7028206041d68211016f0c6c1a7834d14b501a603482ad014e16c415982b50aea152c9ec8db30282060463d86f12b160d4426781e703d207ac07f891907d601ea034c14100d20c9c10b83eb07ce2bb2034c5b100d20f8c1d883eb014e15d42a58db3028202ec23f80b70562135a05dc5b100d20f8c1d883eb07ce0e7405385750a962bc49ec8db3028206049098295090a1f1c30c859f19ea1fec74582b1023e17ec010817f0faa07b451f825b20a902de10d8da302b64a84099807b1eed01a62d88419014e16c42ba854b2aa22bc49ec818100d207ac0fc80b7017610341f38f77242650b4151c4f90311077e4ac802513a1062631982950c622dda0a0c5b10512050405385b107aa10646e1899c82830a8c2d882c30c6611fc0538af11c1a55441ce81811b6605040c486ff039a037418582b10556415c02a829503bd0c2e05385b12aa236cc57886ff248639240c0843712720a9c388917d099e0a544f18e691e323fe485f92d10b0e00840a68e4305f3088420442c3814e16c45788181086e38346d982b5055a24e2151c0a70b621bd457895511b860b0c30b829905450b0e2d88a2e854716c457881cd8b6223a437f41898b6255446d985510aea0a8c58640a783121a1434880a70b620ca41918289017a166420685890e3620920c4c0a7081a029c3b085b1039a06240ea83eb07ce21f445d85710b120f8c16184f3131e0e643768013002a318c1448d5f08464af468c952f013625f438793828587029c1f385b1039a06240ea83e307d6197c0c0806301b210dc1dd82551e824e0c16186210c8a2752161d1a71b6a45a212acb4d04aa191a0e6c571085258520c4c481081a029e2b883e70cbe06042d880a7061606240e688b918420a2417c85f314520f2421b879307aa0f8c1f582b5055a0b0ca9080050352161c261881f0d9a3fe4a53910e85f315c40e68c21014e22e41f3830b0302135c1f18161292e0be440f806689af16c409d8480839b029c2d885710616073403286f8839b15c418585b10f1228a4344848507c61b5420c418987ce15c4053830b0b62538433884d700ca026a095c6ed07ce1fb2053c5b106520cac5d7810f014e29fc59b85b1031216c40e68a1c821f043c09540a7860a0ca41958baf0a92193c2ac8b3914022c8c26a86e30afa029c9a2464f860a0ca419585490ab21b9c97f87b710764fd419583050ab2283c2d4808925f515262ac820b14a654f42be8a68839b15b48d180a716cd06263728b9083030f9c32781810a9215c42d883d511e21fc40f381f325161cd43c4818900ca04ec93041818c9e0f544098697039a15c447883292c2a07c40f98181273e203493088159732019a406c3ad1231193e1f3880d102a193c4094821aa0638cc1f58a2d1a29193e2d8864f0dda1a840ea86f8902b2034194881387ce15262d88af118e615242a59356901b0f9c40685b105120f540e688f10fe207c40f98181007a2462406c5b115e236cc37f857503e6152c46a421189060a3c240412b842204aa405ca83148a25ac36f88e290130b1c7ba89c71eb5200e6fd84531c3d1ffe11b831b291d1c565ca8b910e2a166a3f7c5b10d121a44374813a8fd33bfc7808f0b1bca3b2c28185d48fc33e8c75a8abd13a11f667958ef71e1630e47a847c79be63b647a48f29294e3c223d6c08f1d811ea61f38cec8f430d3c032476f8b6210623b0c5b103d602f494582888eab1bc451747438b2a10621edc3db16351cf60fe86fe8e1b46643384647a9263c1a318d0f329aa46e225ec5b10979189626a855f059a146a2f7c5af099d17162d8872703e6461a214c5b10bde19fc1e484288b2316c42b645798b2e18c21b3c599017a0d9a223c5b115e2368c37f43798b8a48aa0ffd289002a1ef20aac387258e49e400f40958b8a50a2047c08f000501a627e859100d1014e3cb93650e7e049c10786e510b217fc19a815302aa) (ReplayFast.packedGroup 6 0x210442c86b529f107fe39687450ffa07749e141a188320f44353401da5ea294a00ac17f0652007437e80150512166420c4015803a001c37e85f5245601540d0817f06461fac37486190ade159c95786070c0a05141f082b1054e4a846d18211047a49f41118a770e7627dc1fa80150d7207fc10e826b030a46242978f5f294e51e47de87670eca1f7c3cf947705b20ae4846423d82fe17d491586e90ade181419486fe844705fc191927d08161062108c5f5152e0a32003c6fd000d007600e8413000d0076108817f06460cac23c80550bea1ba451e867d0fa212cc8e18a5d003a088c1d783e9056214ba00ec9e713ea286c00e8a18844702243524211882605fc19589d1065211fc02a83050bea28f433e84b314da29fc529896b074e0d1a100c3af0a5d077e23c841883b34a2c92c81e727110756142859e839b06b451983f283974a3c26d41c380aa5a6a0cccf6f207506262ce85408307576c27841818fd612020bfc055266d05f63d48c8282ef11ec91d417580aa28320aec055064905560a28730818f08240634149841a2eda0a0c33306c904ee18884d882570c140c140fd8536599a017c30d005d035642685b6805700ac5a340bb8c1e327a057c2610aa9029e08e8ad8813700cc0fa407b96124872034c0af0789018e19a80d480af282c044858e80ab015c2d8809b08320f541f380692aa22bc402a807b00c60a544c1845d0b89015e031861500aa01a425e85b1013610646e1806300ae1d7c272405780aa01a404d8dc30916015c0c6844680af026c02a848b0b6210640348af100c6046450b8057071a1c9a02bc0550136122c0ac807b0b62106408c8a170b96029c031813700ae01a425e83eb1b86009457885cd1b5202ec40f8b4901fa14a413e8aa081fb0fac1f3805700f6186c7a440bb81360fac02b80691b8600941f183e700f63a2c3fd80bb0a5218840e582b1227502ee03d806916ae27e41d282b1221d029e04d805500ae01a425e85b107d6370c01283e307ce01ec0318b7516aa085422e8f4d1d161fec1d291730b221884511409b80d216c402a806308f212f409d82b100aa01a403184bd0b6211e409d83ad07aa0f9c03d809b052a4c0c196834f014e12a4255409b80ae018c30a805500d2018c25e85b108f204ec23d83eb1b8600941f183e717320d3c0538cf50135029e2d8845f145d026e02a806308f60fac1f3807b135e186c203405780aa01ec03480630b62156402b847908f629fc4e884bd02760f8c1f38a6d05622ecc59593df1015015e02a807b00d2018c4e8805708fa12f43af861514da25ac5418a53074e52fa032c2090b91015e530805500d212f403d86830b6229b43318a811506177c1f391c680ab018c02a80690b6236cc2ba854b07d6264202ac3eb00d201540318057070e01946e181612c1a0f5486f406580f6026ca828055013601a403185b11762558c15880648137026c02a80690b6215d42a580631762558c02b8387255601ec6fe84cf088a062204dc05700d216c402a8af100f6018c2338a2f014e1bd438e80bb0136096205dc0690b620154031805708ce28bc37a86191b6652dc380828915e24aac03d8fef0b9e278c0e681a90ea6392406e843302aa0a548428ff90bd242fa053c5b1014e4f243d040a78b622bc43aa85f680af53c402ac06900c616c402a805708ea1afc3678a090ede16241b381eb051225ec1ea876f00f62c9c1f383e307d637543c3825480ab01a403180bb03b2018c30a80bb00d216c457895511b6647dc2ba80fd08e61afc053805505624b3c1f3807b00d257140c4405580d216c42ba854b27b201ec1a8805503ce4b3c1ed84af0311029e053828880ab01a42d885750a964f64aa8807b00c60d4491d81e700aa12bc15140fd80f601a403185b108ce28bc37a923b069e080205dc63300c6182403485f10c6a1bc42d88db32aa2067c053c3f70dfd026e96f832c80f716c403d8289064e2e6c35e86bf2b16085c0348af100c617dc04d83df07e202642088daf29c22f3421e817d08e5026e03485b115e201ec144958b0bee0c9c5cd86bf042e018c58f817d07ce36bc8e988bd25a901ee1f3806300f60fac04d80691b8616c45789467014e367c032958b0dfd029e2d8832705621cf204dc47b02b901ee0348dc32cde1dba034c5b100d21b240318d0b287a1d0a034c57100c60dcc2d88069051201ec30a83e701361ba434880a7081a1fbc03294e102c24b349dc84fd070e0b7c4d180bb01fa0f8c38340fd80d2018c2b883730b620a2403d809b0dd21a4405383e700ca53849dc8387259a13f416f9520817716c42ac881f06121b2c77e93930c89029e053809b0ae2018c1b985b100d20a2403d80bb01fa13f415589fe81fb018c2d887428177029c04d80f30d221b04031857100d216c414482ab1abe02ec07e8e2f083103f62d88069051203cc4748063055647dc34886e90d82007c16f80750b120e0407e8d85084d03f634886e90ae2018c1b985b100d20a2403d861507ce03f4383842f255a274c7a08529112a18c207ec81f061242f205dc4fd2536335450a839122fe49f447840a781361a44360857100c60dcc2d88069051201ec30a82b7014e02ec7f785d3142a0e446d640bb8ae2018c1b985b100d20a2403d86910c2a1b0437491f707ce33d45ba881f025a0514a7090ed1692))))) (q (q (q (ReplayFast.packedGroup 6 0x26fa284c56307d6013428744fb825a13ec153906289f707645cc44f18c2a00f403782a7035d076613e81d88447158c11141d98b3613c412d8aa90afe02946aa84f11552096c3478a1f0412333c9ac8b110e460c7c0ec44f184b63144278825b18a2047427c8aa9172a326458844f980da31a2278caa909c6166c4df804d041a4eec5ca434986922e52275c0551fda136c88044e580aa384c7e584db1ec9138e5ab80b100151386b37837689b70a2413585130cd1035615382b306e9002e1bb800b051259bc11b849316b21b7c2188b190b1e0c5467895708017136c00580d50862138226dc0d5086209f45ac849309c22a6c26d886f00da20d441b923d0eea138c267948f046e496438c826489c710c402a80571e951386b26805523ee13740b1812d22d6407474f94a7237d1376642818c89b7124c64c8afc89b3015481091c521fa45c4a538ea481ab0c14218827d16b2124c1938a9b10de326441b877504d20c6c06a42678472099c017877289af1b8c2ef86231941045608a8f5089a332ac1568970899719240a580d11166119a262d1631cf645d47d38a8722f111ce7748a90887f09842c3438b87820dda1c2c57f267a272491441c58b3202f43eb406d863601b206bc34d0eb901b6036817b042e268c0e2406d870a45f454b806d06021af41a8821b01ad0e16212869b152e523cb0086671df60ab418093610d8e1af4364865524560d440f4821b1a32147c2628473087e0e2c1c2837688e711cc14a84cf02be46948dc8fbf237a2a1c74d44c586a2086c4b7944289870ab49e544bd86820a22257c4450995076691e865103b112b64bf92650556561a255d3f126ca24ac28995a4895308243b140db8412036a251c63f0c21127e7088e7908a63aaa248c00321a6114c8824335866a180ca574475a8f200cc43043bb95f20eea238cfab1c123e742ea8f5c88cf2b0c4c2951288af52d4298444f811e3f02223c2a7053209fc1e59666888b0f5c19584cd038510f624f94352c6e13dc5704433827e1212085c02302161374a1943739fda434c2ea90dc81b3141406c430386e602244b0856306050dce2d3856306e510c62518b58885326d42b183f6884f09ac1444423810202845d24419846e0224131434b8e9e05b440b80da841f083c1a587b50e7e339c97e441385a604a466693f92946006a204c6fd0e29068637e81a083bf1bf40ef44078dfa151a1fec6fd1af9013e37e804e87ef1bf45ba43f18dfa18021f5c6fd0cdd0f9e37e8a7e81bf1bf406f40378dfa00da034c6fd00d10f8e37e84d080d71bf403543df8dfa10c21eec6fd0e2d0f6e37e84e087b31bf4a6443d58dfa1bfa1e4c6fd0cc50f1637e8aa087871bf41e143bb8dfa274a1c3c6fd1c2d034637e80d087031bf4679437b8dfa2b02144c6fd05110dde37e841886e71bf431343698dfa2e0a1b3c6fd14390d9637e8b8886c71bf457143478dfa26f2199c6fd0ad90c9637e8a02862f1bf459e430b8dfa2cda181c6fd12b90b7e37e84e285871bf458742a38dfa2a9a14dc6fd13d10a3637e88ec850b1bf4475425b8dfa2e4212cc6fd1449095637e8b3e847b1bf45c9422d8dfa2ab2115c0a5041a0dda111ca85228a143a0d7ccbf0589066e93385f7055a4b020c8c653095a0f642d74115a0d6097c8e5411387ba17ba053c0a722f903660cb866b132902c600a8ce8815f265c0d78a00815716ac38640a3821e556c377409389fe434202fd2b3099d003e007821d1c99003e0078e5b07ce395c0518e5d001e396c02f83eb1bca08ac3e4872107aa39440308029089a14246e18e23004a1244049852a80bf028c72e8e57089a197c0558de504561f1440384c5229e066c02f80028147028c0078e5b056a000c22783e71cad028e0518e57001e0f9c72d40a3814602ae00783eb1cb5028e72c85031bca32543e288070f921c840078e5b056a000c8a781970cbe370c7118025118d017e15881a8801f0d8c70c8e590a260884726850706a6017c4d1966107ae394429e80a3107a1efc3e49209101e1ce40558e5d0b7616e471b8e53107a1f2439c87bf23f6000c007902d2b4102ae4d1800305660ab40d48e3701c62d3c0898e2303162a5a051c003089e0fa472b405f9c32396428982211c9a141c1a98de500be028c00182b50556397471b844d0b76395c15881a904c219b490c853d07a6394202fce4d1cb238646f2805f046e144c1108507177e310c3df87c10f96478c8fd881d0156393c19892270c3e267ca0c87990bfa15f42d0936b022a1e0c030853d2b420dec3218470815739346f28c4301561efc8fd8de500ce151c1fa83ff28ee3942051cde51c9a00a428384530892113c0338e5d1ca6395c2e380d906d21efc3e591fb0146115422e8e4f244e3862051c437286a12343f28e5080bf379472685071c4602bc72e80b100be112422780671ca6395c051804b01b30e74198845d01b223d427d8874814700a428387c308ae0acc0d4405f816239346f28e2304be14fc0578e5900be141c2ac8c432d5e1dac0518bd70f7e1f0c2d081950322065c904882b1866366c052864123e902c600180af056a3972057ce191bca388c02f853f1c9a00a42838353016202bc8ff81a90f7e08b41538e368163388c00182ab056238dc05881a8843b5154033421181123d120a4c107029107fe29486e303fe) (ReplayFast.packedGroup 6 0x6862b18206818f022406383a50fb105968da83a51d31045e1ba87a708a6001a030c00d054e015403891ad080e0ffc1f983f5051203cc13a80e704d6138c04e813900c228cc23b80591b8e0514285811702260dd47ba8e3b150e423a08bcecf201a3d6c123900482270ae416c91e10461027602a800f23de4e0400190711fc64324011803301c608940fa4061801a0a9c20383ff07ea039c038828904d6015409c8061212e38ec7ed8ef1038a4232030c055235a039c03082c7201a027473e40618b76089403880e7001a0a9c09c8091002a0cb416e926500aa101c1ff83f309660dc427184cf091a0bf422e8483028a044ca128f9d1eb63ad41ab853d00c256842899362822716ec5d08ce30f221e2c0b287370f3a210c29c82db0bca312c08b87b50fe61b82079c07105120244271805503b254ea073c2b1001901c68fb8070816f17741bb407180e20acc006407184fa024400686f10c5e181c3af87d109c6015418d958b249a01c41cc806922fa0944a9d40718122562c006831b069a195c3af922b0fa21bc4271805500261094128953b0aae02dc1e68a76801b47dc048800d0de20d440f4897f2c9a03cc4d1806d0d3601c43e8887b056d01c62718091001a59340798a9706ee01c421289a30de20d440f581e7051e05fc0ea80e70816044c39d863482271a6c1c1850d084a37f4089829500ee228426c825d03c23dc40a68e3081e70244006828f09c6015417881a101e608d4203838301ce01ea11ac4e3012200340d086f1051e510a0f0c3470ac627020cac0552981050e75682611bf103ce2718091001a068402a82f10de259341478377080a0ffc1f980f32456155c92640f390ea18741c18652801b024427180550512050c0f091f705e20764144826b03f601541788277001a0a441608f4f23de45d4812840700660fd41ff919f00c208d48e580f3055650940ca814d07f503ce8e582b7215e3dac15c91b3045e03cc22e84390ece12343ef83b8846b01548128033056a18ac43a94250d86154c0a684fd0a160ab411a90ae85830a441308edb27023cac01982c11ea20ad4315887501fe1b0c2a9814d09fa142c15682351ded0b06283866d067e3b041558ef70b760ae42f294d7045d0a4602a842c801b0a2413b826b03f601541788291001e003413084ff1bd2377c289840705ae37e433682c1067e378c1558ddc85af377c6f4800f056a18ac43a8ddd0d86154c27e8595055a378c07182b9206608c43e3876511ea1e3c6298dee801b003c02a8df71cf6140c203800d1d5a0ad43158875284a1b0c2a9819509fa16541568e4701c61c0c61f84d9089223d474b400d80aa39ec2818e1d0582391c1559425032a47fc2298c3f0f7e00348fe42c189da162c15c879b062a0b5a148c28904ee09ac0fd805505e205fc1d2840707ea0ffc1798f2d21a6402c8ac80210066144ca3c836f0eca03743c783a3235a45e416082ab212e162c2dd82b9061e0a42160c05521a605fc15b84c5284a174c0a694db058213bc37989648747037402a82b50a1a1474a1242f3874a098427f93811d9e3c8c11080330a2651e41ab853d0ece478c8f688110fbe206c2968563076e12341798f2f056a18ac3148eb5029a08d41da8ef085e7162c2dc8ef125c23c920fdc05505e206a4002955724820e947f89479080e1d9c1fa83ff0fbe51dc88441e18286138c0efd1f7034301549c1950304c2518a0a1c289012205fc0a18633008213820a1c2890122050c0d081d9acde077c01e41a1812205fc1f2814307d20a2405989a30082120c22e8cf5000d050e1eb82890d4e0dda059c0a700de1382048c4e303b20a240d08143012213841bb83f5035200141d2826b00aa02cc1f483e107a63c44aab8ff122120716a3c80611da651ca059c37729c22a5c8fb85dd01650246048832303b2068404882b12542071411b927d065623c459c825b143e2e2c8ae8b10838b13841444091a3ee050c0ec828904d6138c02a80910352555c00283a509fe3fc4289947923c6206c2968563172902460ec81e10342051414484e3065a0ac415382b305ba4a841bb8091038a34e4309863707420f7c0138451249d02460ec832f03c20e8c19682bd05120ddc1ff966f01220bcc0fd84b10812287a1d1c1a1074605840a184e323ee0ac4a8143a3aa3e06820f0c1e10341050e0ec814316710db644c836d1231050e0d081d90626050c0d08181143d04ce32881f1026204cc9468d431b590606aad891f026e06020a1c30502860c1e48f8acd163d06860ec84e307d60c1c0d083a3009a125c18a850e8747266c18a89c48343068400280550342138c1f583dd060e14247fe81d9051209ac1d194792aae44cc29f911f0ece0f441f283e107ea1f7c8928f1d2272018424483b908ba123c895430787d606840ec84e30972122c29592a5009a125c18385c28a5747dca8144b9825a076429543eb83b20fac25c800f0a572e745cc44b987d607640d081a9255a19c400743eb834206a40ec800f0d3a07640d0828906ee06a40a1800f07d601540bd889915923a7a1f5c3eb09720c5434684fb9b92119a25cc3170ac62d020d0c3770a5613ec0ec82890b3202f4b37957908160bbc0d0920d07a60f04190832309722e6472b41a183b20a2427d84e3091206846ea453f8b3601344cd956f135914ae271859b009a)) (q (ReplayFast.packedGroup 6 0x8c01e83e5073a0eb40008619003e436c7f287f9218d007e019800f073a015413e801f21a23f8c869809309b5007e019800f073a09ac02a9665092a17543e08feb103a115a000c033000203ac359818b014e00f41f2805507ae0eb44d18003073a09ac2428455179a007c03586bd08224b8403b8d2101ba4164b32903120a501de36d807d17660adc18281ad069e027c2a785d1165101ae01e800101d6029c0198485003e117c5e686150d660eb44d18003001e008c1f2807d0ade183466f806b17660adc1fb804f060a06b42b1809f16f231442a79323165101ae02a82b3005a1db200fc00101d600f40538485179a268c001800f00460f9402a8077015a0fdc02786bf0d8e158ca738b78800300cc01e83e500aa268c001800f00461b3c36086c90b2e164c13c8057000201dc1fb804f0ac654dc5bc400187ae10444d192e1003e45f434d84391a4211ec23082b701ae000200fc3d708224b844d1805501322b6c5e6813f035a007c35182b7086a17da02bd21d0c5d013e019800f073a09ac02a90d31fda44042818cd306d500f603383e5007a015c156806b009e02340d7949d1c9101ae13e89a30bea15e42f880410d660f541f4927a809f00cc1d8837104fa268c0b0807d01a219240278a9729f659bc974814a809f19240688671009e119c36f9237081a052a02bc27d134618cc035803d13460adc30a95f100660ec4319837104fa058403e840d07ee1cbc37792e9036100f613e89a3056618cc1f283e9082a0a9c08b4033a3ee009c13e800d00ae00cc01e82b31346019c30c8dd509e201ae1f48414807b009c0338033054e09f40198027001a186402a82b10566058408b85a30c8e013c387403380ae09f4013803303be003430c805513460ab40b0803d1baa518c8318067009e2a5c8be84252cde01ac1cb404f81a219c42b18466807b015c01383e503bd00ce0138067004e00349c980550b46098432389a3089e09f402b803323ee3d02019c9a302c2097430c866d0c42418474e8a97029a19c427d8964804f024401381b9001a186401981b52a5a009c01981bf036a0cac13e82a7022e18e415981b907ca003430c80570132013c01c803d04ea160c243403d804e59bc01e8e2908ba1b5a027c0551b12085431b83310cd6119a019c027152e1382013c091056209f404882b300ae0034013852923ee09ac04d80c707be00cc1bb83d307ea023c1539063013a188479f837b01aa4034027937c818f02442708057001a009c29491f700aa0fcc93e8323064202dc1c583d90429026e2708057004e0e948fb8055006609f4048800d0a520fcc93e83210566023c00784470c4203fc063403381220acc02b800d004e1494135805506ee0f4c1fa800f0c4203547488df91d5a387ca3b82b91da608c2013d1f709c20244158802705620acc11b805704d6003402a82a706ee0f4c1fa8033212a0dd477b90af1ef6427cac691fe8067015406c803323de4e0402e80028067036402a8033204e30e47b140338572026c3d694251c22059401994771da608ba04dc2251742038c3ec8c391d56472c04d91a081b3089402a8f2b1f4a45d48048e7922ae2e84071809a804f01548fb80910566015c15380b717ea184c31b83a11a720cc4013901f0d5a3a8a013c02700aa065c06c8bc70572409208bc29904fe0934b3340ff9d4e065c6fc409181221382079c05508e5015e13e8056816713340ae405780ae003430c813d00cd015e1bb8b192cde02441828237001a186409e84930dc60d143d987750122002c131832b00ad02460068619012202cc13e813c81670184135806f016647dc0fd40b380c202440378b1f04fa003430c80b30a520eec6e480c706260c2a073c31904a9031e19282cf053502ce048800d04fa01840378b1f01660c4c18a82cf018e279c02a92b70d6e4c5415686bf1961031e4f18dc913d902ce13e806100de2c7c58b8061012201bc13e8b1f028a09d402a91f705e202bca9084d5049237240998089157e3b6c15c84071dee03d414e836c8123018404880b300df01bc05340b3801e025c8fb8194812f00141d291f721690246048800f04fa01840a2827504d6003430c800b03022a5c04b9533085e09246e486511132350c14e8dad18be0e442404097800a3f8477e8a0b01124552048c06103ce01d47bb8793001a1864a978e2f080d01c6233830f012d0186644800da3ee138c03880611346003415980910c660a2405987d10d6606fc00384512a3233d2030c00d01220184159863280c301c4144800d0122138c02a80e701e609dc03086131b1234e45d0837700d20f7cabc93c1042a0bbc43a83a108a2036431b4061801a0acc02a840707fe0fcc038828901e609d40068091002a018436d862f249a11b412582fe80c3003415380f3046e039c271805500c2031c00791ef2702000c1d2805c818f01841a98091002a0034153805500e246b420383ff07ea0a24079827501ce138c08b8225018e509416385bb02b605940d080ff1bb9068629e800d00aa51dc04487dd0fbe20cc3ad85e50a16158c6e381cd06cd059670483a51f69056e23185630665031e2718091001a0c1403880e7080e01541ff83f3054e018408b801509660a240798275046e30e4003844902ca117402c848302b6073410280c708c613540d08332818f031c50083671442) (q (ReplayFast.packedGroup 6 0x1547ea825d202502fe02a81a92d3221ac2f140bb81e6030a059c0b3073a003430c89a3031902ce4d18217004e0c9c005809907d249ec9b78daf1019009e05980270fd60f6c24540b398a2111402a8289000222d2057c0bb01660a24019840d015d02ee144807700a602ec05f87b710761ec43d187b90fce1b9c0a2803304d6083c2118047008602bc25780c72aaa527c9fa92f7176a097c288848501a22c4498c8b8a81a30dc43d887a30f6a1e5c0a2839d08aa4e94a0d93f10f9e1f6c3f29319156a03e490640c7817e1ec43d187b50f2e1fcc373828904d6236446b8b6916022d94495922d26321484293828b047e104c5b1920d159e049c2558338815f014c0569555015e283a03bc0332cde49f403b40af80a602ec37380ad0ba2077419c8107015d02ee37381450dde0b4c5cc86710c2a2e7450f8b852a422c4462e83ed02521ee40a6834a80fb183c28f405386660514377828900661354373805308f2161400a815b08c60c5464380010f66575c3ba807d04ca08dcb3785a90afa169405d86252002111c25640bb82520a24019839d04d6015499a833919fe3fb2029c4d50bce17ac0a2828900660e742cd82d3017e1ed43dd8797090a18542af805327e102be1fb80ad015e02ea05ec40d135502ee2a78b292aaa2d7a056c61b051200cc03e80ad0112146c23f868f08f6161408780890116020c2fe851b051200cc1ce833309aa17ac2f392ff0f6a1ec43f987a3270a00c4007871f262a1b3c95b828b026a0af456988190b8100c620b86930062116a056c07d051200cc1ce84f50102021c087861b113a28041b3889f12b64bfc23f847b0f6a1ee43478a190fe61cac3f385fd270a103450791d506862ed203ec07d015a186c0a2810700060ad41589505043a1b1203ec289006602b41d78a0109ea0a2430d8033001e00840a2807d010200941d6821f081a09d444e8367141e22c4a4f8b030006040c00f8d05050102e61d783f2815f0a242068032815b0514144809b0512010405882a7022e1c3a053c05526ea3d9204dc00100660e741358055000a06a404d8021015a3ff40538474815b06a4000800501360084019839d04d613fc05680af2962136c23a8f85056a57fa057c0ad000a00cc7f880a709fe06a41ce88e52b220eb47fb40ad800a00040d4809b004200cc1ce826b014e11d41d78ff6814f000400281a9013601040bf8145029a029c387409b806609ac02a8f1d1d9a51e42b58f11075e3c5a048c055148501060008033073a09ac02a80910082026c00281a906ce02b416f80891e3a134c76640ad861606a4002810f002e0004019839d04d6321c3d98775015a137c40d91e328f23b340448332815b0b4c1a38ad308320cca04dc09b064a0c5412c409b8626039a049cdc9056e058452482f7053a11ec5208c5e80832c5c04880050136010404980a780ae161a04dc0910352001400b800100660e741358145121a0cbc504809b1e3e3ffc04fc02108e9026e02a86210a02136c7fe82231d99024e04881a9000a0004019839d00aa087c5cc80410c32161c15a8b0304ea02a428084db25b50246019839d054e0ac408b809108d2024c30c83ef0136196400385630bc2139204dc3810615024e0488469054e045c1598305002e00045cc8ad3103e08dc049809b062e177c12a409397320514182810f01250246153811705620acc182810f002e00040198091028a0fbc5698237013e024e04980af00aa2cec59c84d50ac60224606409f8616026e087809381be1ecc3ba809b04c5024604883f7068e041c14d82cd064902465cc86590c3201542b186250222001c0448105020e3b746fb85e91df1015e14c8283049a0a1a020c1a9000200cc1ce826b00aa1aec0a684751ffa0c0c7664017802e010404982770b26165c2cc800100660e7402a8e0d01fa526c02b8091277e133c40f89e3000a06a404f80a90c42140459c84db01363b3204fc1a900aa0ad42e392a10b0e0644b4c84490375005e2cb8593002e010404984b304ee1b04000803300aa03f43c48cb1054e0ac41918b9902c2051423d809d0136470c716409d873a0f841d6824f22dd026e34782cf0e3e02244f3409384ee000402a8e0d29a60094706949b04ee164c07e85970b320004019839d00aa024402b93bf13c600140d4809301520ad42e3809b25422bd414a409b80aa15a478c40938a02188426d8cc31ff1024613b85990d921b3ca7282b1294a4a846318057a9f61c3c265404184ee0094000c033073a015403e89a3007a0f9400083d700ee01048be86b30cce093436786c10d92165c02b83ad07d209f40878091056602ec070812b099600140d495911a8e05140ce84ff11ca443a048c27d00820fa4019803d075a1acc3648667152e00041f289a3073a09ac02a91ad1752539418089e3000a06a42c395910046053447284751fe10106019803d07ae01dc13e804080ef166405e8d5080830fa4000803d134601f401983ad0132029c37780910ce2132c03b82b3008217c493d83d4812303dc65f80b880ef00cc03e803d00021bbc03b83d7075a0f944d184cb2456104404980910cb1024e0198619073a09ac1fb834719ea2fd4533843b09be0b1c404881b089a478c53c40918ac61b7c26c95d70d521b4c4598b2080ef11e430a84ca80d70c8444c400187d2268c0018033001e) (ReplayFast.packedGroup 6 0x20e429980d110a60b442ff94a114410046059801909ea11e423d895b02aa0d9c50f827d13b61b8c2068a0f016a021c0409367176a2274509845524b2126c3c0923d05021cfc41a81030246503c0a98261002102d627a836711664d6499e8a210e4602d44fa401988f611e400c827d017b25dc06280bc81a30154641831f033503161a3851b01121b644598ccf26b227044c58723016b05f418f923d24b208dc0cd401988f61b6423c80b300aa02d40838019060a0c3418c8615018a03442ed8b130006268c15a94dd031e570a068c27d0c2a11ec059806d00aa02ec5558ae708c6029416880030676570ca6e82ab02ce31d2062c05516222e5405dc6510176320a05acb7707ee1b8c2a7861b0db209f454f8615066e15fc0528ad505a2049c2ff80b506520c6c5bc8763160902d605a830d06322c145bc865102fa02ee94581e7246102d654f8efd00da507ca918b04803311ec05981070032028600194dd0562268c02a90c32b863bf404482b5031e056a00cc615020e11e413e94b90023185423c80b30032004457785868033006412d8329063631f41a4401985a20ca46f68468802311ec23c80b3035200441558587029a146c156895b01123eb44df4011835211ec13e80b30032161c008814d12b500660d4800508f6115402a839d056a537408f80f118ea02a4a1783ad003100461a08587029a146c0448eef1d9a145415c879b05a9001e02a91ad01660a24206826b0076028423c80110876061400340a18166016c1bf821323d2247c20d881f0262132421c818480b702cc029d695173100ee00790d11fd6175486d401188f202fc93284c9000e06140088436806b028404086ef019a02ec39487b70cb2321c2b1830a8057014c28d4013816602fc2648289006611e40088437018e12746cf827b00f613f4125801305da243430c839d04d6009c0c5805500b60adc01582a509ce037405a89650cb600d45d585b901a100d61aa80df006a011c452803a816b161c06f81a880b702cc05f84c9051200cc23c8011086e031c24e8d9f04f601ec27e824b002614dc30c839d0556016c06181a910d6178c1d784a680b702fc059802700aa196c02d829101fa035202dc355051200cc1ce80550a22016c11280b50176021c0f683af072902ee1f080ba816b098427f83e1195213a42f1836080b714441448033073a09ac02a83750a0214c440d91e30f323f741308ec8802702cc1448033073a015400982ab003203fc07c80e28033030c8908ff3138e4202009c61901660a24019839d00aa03140738d47035200148908ff30a0a136a008c0b3051200cc23c890d0c3202fc264805509e616d427b92bd0be218141bc839f016a35c412b805b00260064235839b087219dc01580c501b203940738d47222e06a40028f1300223fca073c0b3051200cc37d890d0c320e74013896501da03fc0a687f9075e39c206cd17b2306460488c8c071e61031602a8fb1087e3ada015c0b3051200cc1ce826b00aa00ac06287990ece478c389881b01b20b1c2c38d4b1f96098476040d981ca2cd45d540c580aa00ec0728ff5202a406480b8c071da900ae05f84b301660a24019839d03160154015803b01be06a45d58e1d1bbe329470f403b80aa03142c3402b86aa0a24019839d04d6015411085190f3200ec8f688a5075e00ac8d6847114d6139205ac0bf0be218140598289006611e42648379073e13dc2da84f3018e1864013827b1abe38d405a80dd05420f3c1d780d881bf053408540d9851200cc1ce8055235a153406c811506ea0a4c56540d9851200cc1ce805501b2056c06f846f1012093c014825f0ff23d5206fcba123ca13a412f80811a82389c17c8fd281b301548d6828900660e741ca91e509c9031ea4d8e0c817f02cc144803300aa106c05c840d017e0ac4155805720ae0bb40c1927d2b860f5413d949b173102fe20d8289039207f4223832124fa0f5413d949b1732009205dc28900660e7402a8df71e9e3b74796850309b502ceac584dd064e02cc58f958b042e009c02a839d017602fc06381c70382080c24282b505561154539846508c20c7402d827d04a614dc06f80e7001e044401082611fda440483d90ef21ba088406c411180aa3b2c7858eed1e1a3c0478782210a26489c2dd84ff06aa5122073c39d00aa039c14880d10c420f14087826107c23a22087c3af2b31039e02a80e701aa03fc07ec0fd1dee098485740ff80aa46441308f3281fb03f413083e11db6222479540fd80aa46cc3c6902481ab015406a40e780aa039c07c941d285e1f4c38582190eae40a207cc05501da271c79a8261232903b602a901304c23b42073c05506ea50bc071d09d04c23bca06fc1a9000a037c0718375285e4202071c005035225a44e3942f1fe5037e8378efd216e42ec112802101b303b414040d78eb2441206acf5104c2472a068c0550285031e10b81f102f609f445540bf81760c9c0598b1f2b1602fc2199126817f02ec98f86c1064e02cc58f958b042e071c0e08203090a0ad41558a73287a11844c889ff079613f205dc39d263e1b0435e832701662c7cac5821700aa07cc0fc8ab91b3e474415a82ab090a110422a943d0152570c1e9855709fa16d44ff845d075e46b405d8621017e031c0688e4705263872068c25d148d031e310942f018e0a4ca53908a818f)))) (q (q (ReplayFast.packedGroup 6 0x24008828900022ae4ac384c9004e0adc1fe801b03ce00c41ad885b0aca092403586c90eda1a6401ad06707121272018c02700220a24039805b018e21d42f8865d04f5006e00480110512000455c958703824fa40bc880c80130044144800100f201cc15580c1001202fc158811b20ae10344d3803f0025002600480110512000403c826b001e02fc0de80051fc20f84164400980220a240008079004e0ad40808073073a0c1404181b305560304206803504ea269c0048121007e004c007803100360c2c18a823c8037006c59d8b290bbe17842b184ea80370c5400d89c0802700440398289000200ac013805b0c32004a01ac0110512000403c802701060aac06081ab060a01cc01582b500aa03cc17d95c30152188403883ad002700d4009408380220a2400080be80f3004415a82890002015415880790082570c13a80730022087c581407980e601540bf8eb9075a03ba039c08302b2055c008828900f2005c6c08ad3023201cc406408380220a2403c801708fe020c05080a7865e2822050c0832542028435e868b2462004403c8289002e368c13d800100aa49f405c40a1802201e423f80830566027414480172542292415681f72a410276056808f8512000404d8efc81070044950828900f2005c02a808f013a0c1415b8eb901060c2444c8d7b053a5a7428f40838022027418282b70e12051402a839d0142098405383af021e46b404181848143004418282b70e120a240008200813b023c008828900f2005c6d1827b0002051402a839d015a024c04d8323054e49f404e80b881270154049800e811f00441448079002e000423f814500aa0e741978041001e023c05680939e1e3c2c76580830a0a3c32047cda304f60c144f18d7b0125021e02a84cf052a3c2487e8261015901e61d7807881070a2413584db08ea008c047407980220a240008b1f073a051423f811d042647a4159841b054e368c23d84c91002062c1358055235a0eb40038079103e02748c4809f1ebd01e600780031966008c4aa84751fc500c602a80d6802300c413e80110166015406a80790c3224340cf81d5018a020c06e801508c6021c5898089020e01b418d835103ce07a44bf8ae701be02840718f0c81bf041c23180a5011223cc11e8b87066e01546a181cb01be038c76e8ec305720aac77c40e3847a118c12e8f9881bf022402a81a91e3a3b340028f15029e011c2b0855d0842107c0b5874881bb2a4c55580d1863e05fa041c07904fa00c404180b11555020e06a80790c32031448680310022036404180a5002a118a03cc0d5006209f403c80d11556118c667823c81b3146c6678346810708e418680830d6215fc0a0812906d1020e11c816d061a09c4171877f02422b743d282c505160ba203cc07900620044b088b1280f30c6c008848512e600c4231827d01aa02245bc8b8700da02cc02a80d9010646c405c8295171a01e420e85cf1e75020e02a84cf0106160206cc2450bed03560598031144200540598031144203460089610806309f400880b300620d9c27a89db0ac6034404589f5061e4ecc11c88790efd022e13e8367121a256c0cf8a130ac6286406a8a1b0116061c2eb862f0c0e0c6c041934a81ab197c02a848d096a107426790fd1d4a46bc26c814d292e1512068c0b314260d9c2b186df04fa276c27a8a19143e177c2fe80b513ea022c48b8a1a816b15fc19b86df0c821b449d9408b86ce09f44ed85630dbe13d4a078835106e48f44239259046e5824a4784b3060a3282018c3190cbe09f4008803103a2073c0e98209018a16cc2c2833302b61b742bf85fd0a9e12ec33d84d710ca217c43385270fe648f40ed8779270a116c4e682710c7a18ec11d826901160d7a018c31904fa004405a803104b60da419986dd01120fdc25d85df096e04ec1b282c306360326a47808380f25762018c0c9002203442c285fd0bce17ac2b180b5063202cc02a839d01aa020c04584850c3605142ef867b10ca1fcc9c2803103520acc75640d5819203442b1831904d21de4433867b0a9d034606480891166158c044831904fa00441348563034e022418c87730ef248f4433867b153e2dbc5af80a504ce49641e08b05046e581c99640c98ac61b7c05a827d01662aa42cd868f26b902d618c827d002202cc1ce8619121a075425d80c90dbe158c06880890106022c05a85e70b0a041c09488e30b8203542d689eb0e961abc39f87f308b64e14349815081ab16142f385630dbe0c640b78169088603543bc87ff04c90356094874110ce1fd40a886790d261abc22d40d18ac61b7c25d831904d21ddc3bd87790fe61d3c43383b3034a068c6508679136e112c0eb86af08b1032625d831900aa0da41998285051a0a8c1a380890f9a0cdc0528107019204a43a3874d0802011c021802f0ef205bc0b4816b0586098c1b286f700da08dc40d948f09be0ac423740c584121b6423f859a816b0224347847f0a35021e4e0847f172902062cd817f08c5006618c867b0ea21f32008c0b308f211ec00c895b143e0044040827d13b502061b386e3113e13d40aa857f014a18544f382d10bfe12943b48863045209bc69a80e905ce14ec2df856119710046059801906ce11e450f86e309ea284c23d895b02aa11541ce827d13b610345079367176a02d4008823704be08e49fa8ca313ea) (q (ReplayFast.packedGroup 6 0x4e0c93889a0805b00ac37680550c961a0401691f7016d01e6044807700561bb4006803300aa062c64180791d721a7c94589fb03d20b2c04180a92b86412c3108ee91819020e4d1869b25a60ada03cc077065200aa03bc00d070e00cc00c80a500560224104935900f21c8c392872b247a00bc423883f00ee55cc11e831901060bf41fb8d6b0d6209c418d823715f6576a041c23d063202240c583d9160e0d9203cc0330032124c218935c80ef02941c282c280e701ac144407181962a0c5408a3914da177c4fe406b80c630f4031801912d631444ad80d9017a03444c5406380c601c44b58019068e15fc28d80a5066e27044df86df0ac601cc30a89810bfe02d44c5806d00d6279426489af1372177c31f81e30ce501ce1a389c10ac61b7c28d8055136e17f405a898b00da0c6c039895b13ca13244d789b90bbe245a039c08926bd01c600c8063068e15fc28d80a50de225ac00386350bf2270436f8563016a262c3ca806bab26256a031c90d00c60f9c003955b06ce018c1f3800702c20ad44d1833304b60224323406380c601b4038806b1442118c5ca8a830112001c0b082b50c8d01ae03880190afe01ac0038161056a01cc2cd862d1aa901ce2b1800700aa168a035c07100d62742038c11d09f101ae540817714ea17f436f80190afe05dc53a8019066e0c6c53680c9295e29ea031c0190afe05dc0318135245e247c00889d10d0629b45418a81148a29d42ef86df0d55018e0bb805500d6018c2e08a45000e158c0b0955b134608444fa406380d601c40318a3915ca4c8405a4063814a190436f857f073a0cdc0398a81115a22bc53a932100c613043fb87af0fce1e0c4e6925914da08a411382430bbe10ac99588c30482579c293841f27360df2039c007047202d4aad804b0bfe287a038c06b19321722035c463170e2b9c5898a83014a04bc9d980070f0a556c06d8a20809749649d393548033015425e82a3152a006454f804b00d601c45558aa91172320c37189770bae130c4ed83ab111e2a32035c04b153e12f454a801905460154515856300d60c644ed964d09f2223c554811d063a2a342ef8977055e0b44882406b809612f454a80190b660a8c02a856300da3c7404489db016644ca025c4bd152a0c6c00cca2b0032012c61e8976809f1864035404b8032012c059955b12ed012e00c8977009600344868aa880972a4c0278aab0b660a8c4ed82090112158c025931a803300645558a2b003201c455482a30b6605145498073153614a40ff867113b60c34194800480e70ca45498c5113b60c342d98089002200640388aa90dda0d440f480730c9a038478b407380ce0b449cf8a8c80e3186455585f514560034008863280332a4c51582a3003201c4ac589da80e3158c36f88e3153d00662d98a2b0546158c554807113b6006454f4071952628ac18782a30ac601540598327226501ae486800c80bf30f4b4a405b800e019a028c4f905560c72027c6e30dba08b2025c4bb153d00fe5259152807328c4526402980aa441486a8f0f21ce00a4025403787ce25ac51b8050806b0f9c2e4896b14c22a0c0c98a5280531f243908029077900c69158824805700cc1444027873a086c1a888b902c61af4013811d1346120401591f708ba0e7402a837707fe02dc1c6805e80570e7401381191346047402a821b06a21b0445c803705e20ddc3418a1708160f4c10a4027873a0432012c6c720b9007e02a80b6802b0f841d84013802a001c00983e7031227444b58805147229b45298127071d004eb4a89628013001404881a8800f00240088289000e007c0208003001e004c000826b00aa0e7458b80ad013a3c2c7658f0d1e1e0cb415385011bb6144c2ae856305ba3bb44798b8e803f02c4008828900e600240038013003e0c141538117015a00041358055073a2e640078f0b1d963c3477680931e1e140411094791bb6144c2ae85bb23da02bc4688810803f087c144801700aa027415b8eb92a4219445ce829f053a15446d68b0d01ea00e428f84fc802700441448007002e01cc00985f50566121404e943d055a1e2442d95208027001c00882b3013a278c15695db051201040008086800f009c00380110512000400f8083055a13241fe80130012015415995872b8609dc50486c310ea01ec32e849d071235ec833401f800e00441448001004e30ec2e38479086e132405f40078012004400982890002001c05f828909924b8415b81b7004a006e13a827701f62002003c01b24561f44003401b8036004c008800f0012000c0118073051200ac377802704d6057c1e183e30c2a1ed43cb83af21e2013c2148b7707ee2b544708423008612aa00dc0090022004c1448001004e01cc041801b065e057c012827504ee04fca1e8a09224e01ac00f8b29075e32ca00fd65708c20bfc15b401b80220a24063801b2456001e1d783ad000d006e0088289018e11e400080830992009c00482ad056617c4aaf88751272561c32e8095049200d2003c0090022004c001800f0512000402a839d0c3221d400f91ad000e136c7f2401380220a2400080bf002213242598073004e004c19082a70182016c23c8e2d0dde176432c84a30701004e00882890002002403995871572006c018807700b625fc1d68012806305ec15e8d4300d6154414e86eb049236b41c489188037) (ReplayFast.packedGroup 6 0x394224804500fe22947f84013800201bc04783e70202046408e82b1055626cc4e8868302ce01d462f8009012e555c2e480130b42030a009cc8b14a500264f195db099e007a001c001003202b4037823723ee02c404e808f08fa015430c83e706ee008404f8007001212442b98cb30b92000c0079381054e01640248045123e2744082801300ba4342009c523074a3f8c1b790c88013023c1bb8021013e001c1f983f50002029c1f381450012020c24f8139030a0adc02c8305039a27442e48045002a15ec00e8013022642ba00ecf6308a6409a00ac08f003a0f9a009c23302261c2c77b80d3213d00260478007235a0f9c00081450a46004c0048113002a402a004c009212e10ec7de4013811e0f9c2918001014e051400380131ebe10ec02c82b705fe0b7400a900d1eb6400c7ed835705e900561d288028027044c004801328f23b4c00a402186ee0e2c1e983ff0d2a085200ac07908763bc4a3b908c8027462421d8e3a80130e948c4843b06ea114c3d34007811e29b2000c0350002016c0008067006a000400388050012028415682b500aa006c007839d084e197c2f98013090a02dc2228455287a3cf427e80b3004614dc5e6813f20ce117422f867503860f9482c966506ba0dca004c007006a00044028055003602840ba80128003001c02a8035084e006c01b800100120ab400a80ab0be6008404680b3035d005615682b5084e00040209587058a2e62004c007084e00dc0008055006a006c00a80090156026c0108dc900ae4ab42278cbd0a86191a004c007173200dc213800100aa00d400d8dc900ae002401d4037800e587a00ac053000f00540338015006a015400d817f084e006423c8077000e0ad415683ad004b21d424e802500f6557c0574007800e2a0c00d873307c2001c5368573020200da00ac03500aa006c0bf842700fa001c00080410c6649ac1ad9467056a0054004c3a9000e00240f085ed0ea5002600492a9130d01f603e863311260e9a03ec035084e0e9c03bc3ad00770a6401d949d016e3ecc07b80a900fa02ca01ac0350056587c03b4035817200ac0588034817300ac1d380b10056109c00c860b24ca015c4bf8f79052e318c14582a703d202e4460884513a1025e04b800e8033031c00c404180820062000c0010031015e02b801880d709ac035406384d6018a039c26b00e502f613580c88137026c00c40b981d6006205bce0d003102ce7248018815f24e400c40ad95a60062054c24d0031029e6c08018813f1a9c00c403b91d20062014c2770031008e13a8018803700ec003828900360cac058832305620acc153811714da336c0098145000e0a24135839d001e000c011806f24fa0ebc8d68bb3013e114c0144023801e000c011801308f60a246c081450162001c1f3826b073a59bc13d83d5175216d4a5d8a81087a0ebc8d6965f09220eb41f484750a4215343f487711f9d027e77f90d1013e3f8a01dc01b19d20a2419582b1054e045c0b0806712c6008632480170a2d006e15882b3054e0a2408b80a7000e02a448687d114da006c1f286b3037e0e9c5d9401b815e0a2405380a9121a001c53682b30c320a9c08b82b1073a0eb405683a7031646b453683e7051209ac0078491176632cc3f4896b150600ec010855b036e1324a5a81ed16fe006c6a040af875e029a056c9d1074e000c083896a81530a2405382a7022e001c038ccdb00e1029e1588161056618cc14482a7022e2052050c96300e102760158a60812b00ac25f406d805601b2049c39d016e3752048c26d057d023e003802a80e301c45294089aa063d043369462810f4a2c75c950a81072aec0c240798a5e51dc8ad8f9d150e454203bc6ef00db12fc1f3402f841a00ba01ec5fd025212a2017c337014a0f1a016c0a50afe0cdc36f8311005a033c3918725247a1e8c20183bf108e09cc092802e805b0c44052857f066e1b7c021802d0f0a1eac434833d04e600be43b82ea805b1d3c0f281472591005e01680070112082403c8017007a00641449359005e01b439187e307e20dc49988b00802f01dc0168007073a022402a818b01060a2400b80411e1a3b2c0078f0b09fe136c30c80a70c8d020e016800700ee022413e806324e20ad43198647056201dc016800701123c5c18c8b9480f31034016407781060c1403c828900ee00b40038089007a0ac400386470c66058493883471336555420689ac8107062c02a8089005a01dc03c887102fe0a2400386b3011e191c1898b3880f30ca403b8055190600b403c8083061a30f44c5408382fe001c45c9393137d01e603b86ed00aa1a7c641802d000e0e740448079000a1d4c13e89a3055627ec054858d2b8501e603b80550dda3ae40bf8c83005a001c186835103d20b2c2ed806680ef00b4003808900aa062c15a807704fa01ac9388a9705660664033875304ba4aa203bc02d000e0ad40b0839d01120a24135803d24e201dc38289af1dae3af46f8810908e901de0168007056a05840448289007a49c41a3820903160ec4206837125d2264c18982b3011d00ce13e8018805f022410480a526b200bc391402d80ee00ac194807901120824019801900ee4d640528723005e003430c802b11724a2c0f4802d00da0ab409682c50bb6262a016c02b00ee22e403c82b501121bb4006861900aa00b435183e10916))) (q (ReplayFast.packedGroup 5 0x440068619003230f410d800b004e0ac4a96401980020044030401389320d9a007c017001a282c29a8366800700040198003002617240018001150222b4457806b014a05141f3857f0032062c6288a83003a2cac51c800f008e010c00f80511489007e2ff83e70dc608343208403081e1c8c0b981712842033200ec001263e1afc193801b918a3de463182ab0132365200cc00107ce2a04371806b041a02942bf805500320ca402f80bb1472590c52281270456103c17282e2803300044e883e7150201ac052857f066e2a0c00a8a39299e29b200ac00107ce1b8c30a888f14ea00f4522401389161724004c001006600040528c3d07ce15fc5308a811506009c1c394f90efa0c9c153831b106a274495b8a450f46019451c8c570122012a001c0010de2000c10d890d08fa0a3c4bd82b303de1f447bb803100d1000e00184790b92001e00080b100c60004052958b0d0607544e8806507ce15fc19b8a8314ea1b7c094800709a228e430183350ec629ec05e8a44800f000454188af13a2041c03283e7063611a4b218a4510161984016400394c225ac001804d0b91000e2e48001001e562c4e8806501620f9c2bf833723ae1c8c3958a83247a20fc36f85bd281e000c0d484d10cca28e415d81da80070004ac582b306361d7c6558a370005001628d801712b5000e2e49643005d00060008003084e0154003801b24c2556c0b08005056a268c1558013251a0024033809b255a32f4130864680130004001800902c1004e00080032ab6109c009804100cd004e002800100060584213800980ae336c0018066800f0154001800100560f9c0b080a3000a025415491f7056a0ac44d1946307f24e0c044809306ee0f4c1fa91f3007e466a002c0010d0e000e00183af0002023c001847f028a01cc02a8005000e006c18380a7001201bc014820b08f60054a308013254200642eb82ad251a49f41f984c7096619d401c85f9003a3244540401d811e336a00cc0010006051403980a700aa006c0028009011e0c1c4e885c900de0054a308013073a0adc3848a6d0a5e46247af8185010a11d200ac3ad0005004e4d980752c19002605683d50be621c2003d2b7055a001a002c001000611fc04780710002000c0a2807300ed000e001808f000200140c0820b00da0e4c66d4007a62a4adc1538eb8800b000c0478001000a120409b891f0416336c03640058002000c003808f299a4adc14b82a713c60f240024007811e2982001c42700020064056806f014e47dc058809d011e11f402a801300060acc156887500f62c7c012850b13a21a0c4ab800711ea0024ab485870352490435d85c906b2) (q (ReplayFast.packedGroup 4 0x242cd800b0b1e01ac007806680170ccc02a94d08013000402786332b16146c0ea85d709ea041c18c8a8a800b0004003800300660054002800100d6005c000806700aa00246288329143e0b4400889e68013019c02a800900160034168800f00260d8c2b18ae68027000498f86bf0035003e2d182b525510036000806700aa096c5ca8563255244cc155830f063a2c42005c00114420d9c50f8c9905a227d444789e68013000402a8327056628841b38a1f0ac6168a002c001000e00cc0018001001a005c02a80090016058c0028347134231444e085290ac646fa005c001064e0c6c1948013144100260008067001a015400782d118a20c9c0058535009a0d8c11e800916f900560008007002e000c019861924d602c466b86f12b1600342b78bfb0bf2288400080170c3200341b380b5011627d2003c0070b9100460438009855a2312003c001000e2a04019800900d60514001806716560074000861514ea04a42fe888f148a0f9c371820d014a15fc19b805513a2590c00a84a105c62a0c1708329010e0ad43a94007800200cc004806b028a4f2400340098b920004019801100120f9c530896b0a6a2a02008c001000600cc319926b19ae1bc42b7860900220acc14740118002562c4e881d519360294530896b15ba0522001c0010006) (ReplayFast.packedGroup 1 0x10006001c00280330012000461e851b0652197c040805500ce0b44008855e8013000402a846302b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36737 : (runProg 6 (evenMask 217) (s36737,get4 s36737 0) p36737).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 27] [30] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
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
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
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
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6401 := (m.poolC false [24, 27] [30] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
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
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6481 := (m.poolC false [27, 51] [30] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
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
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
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
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h44 h48 h82 h84 h86 h88 h90 h102 h104 h106 h112
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u66 := (R u90 (R u84 (R u82 Z904 82) 84) 90)
  have u114 := (R u90 (R u84 (R u82 Z905 82) 84) 90)
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u82 Z997 82) 84) 88)
  have u92 := (R u88 (R u84 (R u82 Z1007 82) 84) 88)
  have u68 := (R u88 (R u84 (R u82 Z1008 82) 84) 88)
  have u116 := (R u88 (R u84 (R u82 Z1009 82) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s36737 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3741,(R Z7353 u83 83),(R u1 Z3 1)⟩,⟨(R u79 Z755 79),(R (R Z5144 u48 48) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 Z2006 104),Z6052,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z3030 63),(R (R Z6736 u68 68) u92 92),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z250,Z4004,Z7579,Z250⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R (R Z5413 u48 48) u86 86) u112 112),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z6242 u83 83),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3209,(R Z6852 u68 68),Z3209,Z3209⟩⟩,⟨⟨Z459,Z4748,(R (R Z7685 u92 92) u116 116),Z459⟩,⟨Z1497,(R (R Z5683 u48 48) u112 112),Z1497,Z1497⟩,⟨(R u49 Z2543 49),(R (R Z6481 u92 92) u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3323,(R Z6973 u92 92),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4987 u48 48) u112 112),Z7785,(R u79 Z657 79)⟩,⟨Z1791,(R (R Z5853 u48 48) u112 112),Z1791,Z1791⟩,⟨(R u63 Z2820 63),(R Z6612 u44 44),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3539,(R Z7108 u92 92),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3797,(R Z7393 u83 83),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5189 u48 48) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2087,(R Z6082 u44 44),Z2087,Z2087⟩,⟨Z3086,(R Z6780 u68 68),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4176 u48 48) u112 112),Z7611,(R u15 Z302 15)⟩,⟨(R u90 Z1271 90),(R Z5492 u106 106),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2327,(R (R Z6282 u83 83) u116 116),Z2327,Z2327⟩,⟨Z3226,(R (R Z6877 u44 44) u68 68),Z3226,Z3226⟩⟩,⟨⟨Z512,Z4838,Z7704,Z512⟩,⟨(R u90 Z1532 90),(R Z5725 u106 106),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2652,(R Z6514 u44 44),Z2652,Z2652⟩,⟨Z3380,Z6992,Z3380,Z3380⟩⟩,⟨⟨Z694,(R (R Z5017 u48 48) u112 112),(R Z7816 u116 116),Z694⟩,⟨Z1822,Z5938,Z1822,Z1822⟩,⟨Z2870,Z6667,Z2870,Z2870⟩,⟨Z3587,(R Z7132 u44 44),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z3832,(R Z7432 u92 92),(R (R Z139 u68 68) u83 83)⟩,⟨Z1037,(R Z5353 u86 86),Z1037,Z1037⟩,⟨Z2141,Z6111,Z2141,Z2141⟩,⟨(R u63 Z3128 63),(R (R Z6813 u44 44) u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z353,Z4423,(R (R Z7640 u92 92) u116 116),Z353⟩,⟨Z1364,Z5605,Z1364,Z1364⟩,⟨(R (R Z2372 u38 38) u48 48),(R Z6338 u116 116),(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨(R u127 Z3250 127),(R Z6898 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4887 u106 106),Z7732,(R u79 Z557 79)⟩,⟨Z1606,Z5752,Z1606,Z1606⟩,⟨(R u49 Z2712 49),Z6540,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3436,(R Z7027 u44 44),Z3436,Z3436⟩⟩,⟨⟨Z718,(R (R Z5053 u48 48) u112 112),(R (R Z7847 u44 44) u116 116),Z718⟩,⟨(R u102 Z1899 102),(R (R Z5982 u68 68) u92 92),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2932 49),(R Z6691 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3633,(R (R Z7164 u44 44) u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3874,(R (R Z7480 u44 44) u116 116),(R u1 Z201 1)⟩,⟨Z1096,(R (R (R Z5378 u48 48) u86 86) u112 112),Z1096,Z1096⟩,⟨Z2219,Z6147,Z2219,Z2219⟩,⟨Z3182,(R Z6830 u68 68),Z3182,Z3182⟩⟩,⟨⟨(R u1 Z411 1),(R (R (R Z4659 u48 48) u106 106) u112 112),(R (R Z7662 u44 44) u92 92),(R u1 Z411 1)⟩,⟨Z1456,Z5646,Z1456,Z1456⟩,⟨(R u49 Z2510 49),Z6446,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3268 63),Z6933,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R Z615 u68 68) u92 92),Z4920,(R Z7756 u116 116),(R (R Z615 u68 68) u92 92)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5821 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2766,Z6571,Z2766,Z2766⟩,⟨Z3500,(R Z7064 u83 83),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z738 15),Z5116,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R (R Z6018 u68 68) u116 116),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z2982,(R Z6716 u68 68),Z2982,Z2982⟩,⟨Z3670,(R (R Z7332 u83 83) u92 92),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3749,(R (R Z7359 u83 83) u116 116),(R u1 Z7 1)⟩,⟨(R u15 Z760 15),(R Z5150 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 Z2013 104),Z6058,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z3050 127),(R Z6740 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z261,(R (R Z4036 u48 48) u112 112),Z7587,Z261⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5432,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2293 u112 112),(R Z6250 u83 83),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3214,(R (R Z6858 u44 44) u68 68),Z3214,Z3214⟩⟩,⟨⟨Z477,Z4758,Z7689,Z477⟩,⟨Z1503,(R Z5692 u106 106),Z1503,Z1503⟩,⟨(R u49 Z2549 49),(R Z6487 u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3327,(R Z6978 u92 92),Z3327,Z3327⟩⟩,⟨⟨Z669,Z4997,(R Z7789 u44 44),Z669⟩,⟨Z1801,(R (R Z5863 u48 48) u112 112),Z1801,Z1801⟩,⟨(R u127 Z2834 127),(R Z6620 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3553,(R Z7114 u92 92),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3811,(R Z7397 u83 83),(R u1 Z42 1)⟩,⟨Z935,(R Z5314 u86 86),Z935,Z935⟩,⟨Z2099,Z6088,Z2099,Z2099⟩,⟨Z3100,(R Z6784 u68 68),Z3100,Z3100⟩⟩,⟨⟨(R u15 Z315 15),(R Z4268 u86 86),(R (R Z7624 u44 44) u116 116),(R u15 Z315 15)⟩,⟨(R u90 Z1321 90),(R (R Z5504 u48 48) u112 112),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2342,(R Z6290 u83 83),Z2342,Z2342⟩,⟨(R u63 Z3232 63),(R (R Z6881 u68 68) u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4848,(R Z7720 u116 116),(R u15 Z519 15)⟩,⟨(R u90 Z1539 90),(R (R (R Z5734 u48 48) u106 106) u112 112),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2664,(R Z6521 u116 116),Z2664,Z2664⟩,⟨Z3395,Z6997,Z3395,Z3395⟩⟩,⟨⟨Z702,(R Z5029 u106 106),(R Z7835 u44 44),Z702⟩,⟨(R u104 Z1845 104),(R Z5956 u68 68),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6674 u44 44),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3594,Z7136,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z154,Z3848,(R Z7439 u44 44),Z154⟩,⟨Z1063,(R Z5361 u86 86),Z1063,Z1063⟩,⟨Z2145,(R Z6122 u92 92),Z2145,Z2145⟩,⟨(R u63 Z3140 63),(R Z6817 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z375 u40 40),Z4460,(R Z7644 u92 92),(R Z375 u40 40)⟩,⟨(R Z1390 u92 92),Z5615,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u102 Z2383 102),(R Z6401 u92 92),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3254 127),(R Z6919 u83 83),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z573,(R (R Z4899 u48 48) u112 112),Z7737,Z573⟩,⟨(R Z1630 u24 24),(R (R (R Z5770 u48 48) u106 106) u112 112),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2731 113),(R Z6551 u44 44),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3452,(R Z7031 u116 116),Z3452,Z3452⟩⟩,⟨⟨Z722,(R Z5076 u86 86),Z7851,Z722⟩,⟨(R u102 Z1906 102),(R Z5991 u68 68),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2947 113),Z6700,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3641,Z7169,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3878,(R Z7486 u116 116),(R u1 Z213 1)⟩,⟨(R (R Z1102 u18 18) u24 24),(R (R (R Z5393 u48 48) u86 86) u112 112),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2230,(R Z6152 u44 44),Z2230,Z2230⟩,⟨Z3191,(R Z6835 u68 68),Z3191,Z3191⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4696 u48 48) u112 112),(R (R Z7673 u44 44) u92 92),(R u1 Z423 1)⟩,⟨Z1468,Z5650,Z1468,Z1468⟩,⟨(R u49 Z2518 49),(R Z6454 u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3291 127),(R Z6943 u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4942 u86 86),(R (R Z7760 u44 44) u116 116),(R u15 Z619 15)⟩,⟨(R Z1735 u38 38),(R (R Z5833 u48 48) u112 112),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2777 u38 38),(R Z6583 u44 44),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3506,(R Z7070 u92 92),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z743 79),Z5124,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z6023 u68 68),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R Z2989 u26 26),(R Z6721 u68 68),(R Z2989 u26 26),(R Z2989 u26 26)⟩,⟨Z3688,(R (R Z7339 u83 83) u92 92),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3767,(R Z7366 u83 83),(R u1 Z18 1)⟩,⟨(R u15 Z766 15),(R Z5173 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z6064,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u127 Z3061 127),(R (R Z6745 u68 68) u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4128 u86 86),(R Z7592 u44 44),(R Z271 u38 38)⟩,⟨(R Z1257 u26 26),Z5443,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2302,(R Z6258 u83 83),Z2302,Z2302⟩,⟨Z3218,(R Z6862 u68 68),Z3218,Z3218⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4792 u86 86) u106 106),(R Z7694 u116 116),(R Z483 u26 26)⟩,⟨Z1510,(R (R Z5703 u48 48) u112 112),Z1510,Z1510⟩,⟨(R u49 Z2597 49),Z6494,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3355,Z6982,Z3355,Z3355⟩⟩,⟨⟨Z682,Z5002,(R Z7794 u116 116),Z682⟩,⟨Z1811,(R (R Z5869 u48 48) u112 112),Z1811,Z1811⟩,⟨(R u127 Z2846 127),Z6628,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3560,Z7118,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3820,Z7414,(R u1 Z90 1)⟩,⟨(R Z939 u20 20),(R Z5341 u86 86),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2121,Z6095,Z2121,Z2121⟩,⟨(R Z3120 u92 92),(R Z6789 u68 68),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z4300 u48 48) u86 86) u112 112),(R Z7631 u116 116),(R u79 Z331 79)⟩,⟨(R u90 (R u82 Z1331 82) 90),Z5588,(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨Z2347,(R Z6304 u92 92),Z2347,Z2347⟩,⟨(R u63 Z3238 63),(R Z6889 u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4857,(R (R Z7724 u44 44) u116 116),(R u79 Z539 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5739 u48 48) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2671 u20 20),Z6526,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3413,Z7003,Z3413,Z3413⟩⟩,⟨⟨Z708,(R Z5039 u106 106),Z7839,Z708⟩,⟨(R (R Z1868 u68 68) u116 116),(R (R Z5966 u68 68) u83 83),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R (R Z6679 u44 44) u116 116),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,⟨Z3614,Z7143,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z163,Z3859,Z7444,Z163⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z5368 u86 86),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2155,Z6128,Z2155,Z2155⟩,⟨(R u127 Z3154 127),(R (R Z6821 u68 68) u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4539 u48 48) u112 112),(R (R Z7649 u92 92) u116 116),(R (R Z379 u24 24) u40 40)⟩,⟨Z1404,Z5630,Z1404,Z1404⟩,⟨Z2401,Z6411,Z2401,Z2401⟩,⟨(R u127 Z3258 127),(R Z6923 u83 83),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4903,Z7742,(R Z587 u44 44)⟩,⟨(R Z1655 u92 92),(R (R Z5775 u48 48) u112 112),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2743 113),(R Z6558 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3458,(R Z7035 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5084 u48 48) u86 86) u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z6000 u68 68),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u113 Z2956 113),(R Z6706 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3649,(R Z7296 u83 83),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3882,(R Z7568 u92 92),(R u65 Z227 65)⟩,⟨(R Z1153 u24 24),(R (R Z5401 u86 86) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2237,(R Z6159 u116 116),Z2237,Z2237⟩,⟨Z3197,(R Z6839 u68 68),Z3197,Z3197⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4716 u48 48) u112 112),(R Z7677 u92 92),(R u65 Z437 65)⟩,⟨Z1481,(R Z5656 u106 106),Z1481,Z1481⟩,⟨(R u113 Z2530 113),(R Z6464 u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3297 127),Z6961,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4953,Z7764,(R u15 Z630 15)⟩,⟨Z1765,(R Z5845 u106 106),Z1765,Z1765⟩,⟨(R u102 Z2787 102),(R Z6592 u116 116),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3525,Z7078,Z3525,Z3525⟩⟩,⟨⟨(R u79 Z747 79),Z5128,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1970 102),Z6030,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u90 Z2995 90),(R (R Z6726 u44 44) u68 68),(R u90 Z2995 90),(R u90 Z2995 90)⟩,⟨Z3718,(R Z7343 u83 83),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3774,(R Z7387 u83 83),(R u65 Z28 65)⟩,⟨(R u79 Z789 79),(R (R Z5179 u48 48) u112 112),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R (R u104 Z2081 104) u112 112),Z6072,(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨Z3071,(R (R (R Z6767 u68 68) u83 83) u92 92),Z3071,Z3071⟩⟩,⟨⟨(R u102 Z282 102),Z4152,Z7596,(R u102 Z282 102)⟩,⟨(R u90 Z1264 90),(R Z5466 u106 106),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2315,(R Z6272 u83 83),Z2315,Z2315⟩,⟨Z3222,(R Z6873 u68 68),Z3222,Z3222⟩⟩,⟨⟨(R u90 Z488 90),Z4828,Z7699,(R u90 Z488 90)⟩,⟨Z1520,(R (R Z5713 u48 48) u112 112),Z1520,Z1520⟩,⟨(R u49 Z2610 49),Z6504,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3373,Z6988,Z3373,Z3373⟩⟩,⟨⟨Z690,Z5009,Z7807,Z690⟩,⟨Z1815,Z5882,Z1815,Z1815⟩,⟨(R u127 Z2852 127),Z6660,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3579,Z7127,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3828,(R Z7426 u92 92),(R u1 Z103 1)⟩,⟨Z1025,(R (R (R Z5348 u48 48) u86 86) u112 112),Z1025,Z1025⟩,⟨(R Z2131 u106 106),Z6100,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3124,(R Z6807 u68 68),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z343 79),Z4332,(R Z7635 u92 92),(R u79 Z343 79)⟩,⟨Z1343,Z5597,Z1343,Z1343⟩,⟨Z2358,Z6326,Z2358,Z2358⟩,⟨(R u63 Z3244 63),Z6893,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4866,Z7728,(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5748 u48 48) u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2701 49),Z6532,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3420,Z7015,Z3420,Z3420⟩⟩,⟨⟨Z714,(R (R Z5047 u48 48) u112 112),(R (R Z7843 u44 44) u116 116),Z714⟩,⟨(R Z1893 u38 38),(R Z5978 u68 68),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2920 49),(R Z6684 u44 44),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3618,Z7159,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3864,Z7451,(R Z167 u20 20)⟩,⟨(R Z1075 u81 81),(R Z5372 u86 86),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R Z2212 u44 44),Z6135,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3165 127),(R (R (R Z6826 u68 68) u92 92) u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R Z4635 u48 48) u112 112),(R Z7656 u92 92),(R u104 (R u88 Z395 88) 104)⟩,⟨(R (R Z1418 u20 20) u26 26),(R Z5636 u106 106),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6438 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3263 127),(R Z6928 u83 83),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z604,(R Z4914 u106 106),Z7746,Z604⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5785 u48 48) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2753,Z6564,Z2753,Z2753⟩,⟨Z3464,(R Z7057 u83 83),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z732 15),Z5094,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 Z1955 102),(R (R Z6011 u44 44) u68 68),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2966,Z6711,Z2966,Z2966⟩,⟨Z3663,(R (R Z7320 u83 83) u92 92),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3886,(R (R Z7575 u92 92) u116 116),(R u65 Z239 65)⟩,⟨(R u88 Z1165 88),(R Z5407 u86 86),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2276,Z6164,Z2276,Z2276⟩,⟨Z3201,(R (R Z6845 u68 68) u116 116),Z3201,Z3201⟩⟩,⟨⟨(R u65 Z449 65),Z4738,(R (R Z7681 u44 44) u92 92),(R u65 Z449 65)⟩,⟨Z1493,Z5662,Z1493,Z1493⟩,⟨(R u113 Z2535 113),(R (R Z6474 u44 44) u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3318,Z6969,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z646 79),Z4964,Z7768,(R u79 Z646 79)⟩,⟨Z1786,(R (R (R Z5849 u48 48) u106 106) u112 112),Z1786,Z1786⟩,⟨(R u63 Z2808 63),Z6607,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3531,Z7103,Z3531,Z3531⟩⟩,⟨⟨(R u79 Z751 79),Z5136,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1990,(R Z6039 u83 83),Z1990,Z1990⟩,⟨Z3018,(R Z6730 u68 68),Z3018,Z3018⟩,⟨Z3733,(R Z7349 u83 83),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3742,(R Z7354 u83 83),(R u1 Z4 1)⟩,⟨(R u79 Z757 79),Z5145,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 Z2007 104),(R Z6053 u92 92),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u63 Z3037 63),(R Z6737 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z255,Z4012,(R Z7583 u44 44),Z255⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R (R Z5414 u48 48) u86 86) u112 112),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z6244 u83 83),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3211,(R Z6854 u68 68),Z3211,Z3211⟩⟩,⟨⟨Z463,Z4749,(R (R Z7686 u92 92) u116 116),Z463⟩,⟨Z1499,Z5686,Z1499,Z1499⟩,⟨(R u49 Z2544 49),(R (R Z6482 u92 92) u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3324,(R Z6974 u92 92),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z658 79),Z4988,Z7786,(R u79 Z658 79)⟩,⟨Z1797,(R (R Z5857 u48 48) u112 112),Z1797,Z1797⟩,⟨(R u63 Z2821 63),Z6615,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3540,(R Z7110 u92 92),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3799,(R Z7394 u83 83),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5190,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2089,(R Z6083 u44 44),Z2089,Z2089⟩,⟨(R Z3092 u44 44),(R (R Z6781 u68 68) u92 92),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4256 u86 86),(R Z7620 u116 116),(R u15 Z305 15)⟩,⟨Z1280,(R (R Z5495 u48 48) u112 112),Z1280,Z1280⟩,⟨Z2328,(R (R Z6284 u83 83) u116 116),Z2328,Z2328⟩,⟨Z3227,(R (R Z6878 u68 68) u116 116),Z3227,Z3227⟩⟩,⟨⟨(R u15 Z513 15),Z4839,(R Z7709 u116 116),(R u15 Z513 15)⟩,⟨(R u90 Z1533 90),(R (R Z5728 u48 48) u112 112),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2653,(R Z6515 u44 44),Z2653,Z2653⟩,⟨Z3392,Z6993,Z3392,Z3392⟩⟩,⟨⟨Z695,Z5018,Z7817,Z695⟩,⟨Z1828,(R Z5942 u116 116),Z1828,Z1828⟩,⟨(R Z2880 u40 40),Z6668,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3589,Z7133,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z146,Z3842,(R Z7433 u92 92),Z146⟩,⟨Z1038,(R (R Z5356 u86 86) u106 106),Z1038,Z1038⟩,⟨Z2142,Z6112,Z2142,Z2142⟩,⟨(R u63 Z3136 63),(R Z6814 u68 68),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z354,Z4424,(R Z7641 u92 92),Z354⟩,⟨Z1366,Z5607,Z1366,Z1366⟩,⟨(R Z2373 u38 38),(R Z6340 u116 116),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3251 127),Z6899,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z562,(R (R Z4890 u48 48) u112 112),Z7733,Z562⟩,⟨(R Z1627 u24 24),Z5763,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2717 49),Z6546,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3437,(R (R Z7028 u44 44) u116 116),Z3437,Z3437⟩⟩,⟨⟨Z719,Z5054,(R Z7848 u44 44),Z719⟩,⟨(R u102 Z1900 102),(R Z5986 u68 68),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2940 113),(R Z6692 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3635,(R Z7165 u44 44),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3875,(R Z7481 u44 44),(R u1 Z206 1)⟩,⟨(R (R Z1097 u18 18) u24 24),(R Z5380 u86 86),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨Z2223,Z6148,Z2223,Z2223⟩,⟨Z3185,(R Z6831 u68 68),Z3185,Z3185⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4660 u48 48) u106 106) u112 112),(R Z7663 u92 92),(R u1 Z414 1)⟩,⟨Z1464,(R (R Z5647 u48 48) u112 112),Z1464,Z1464⟩,⟨(R u49 Z2511 49),Z6448,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3269 63),(R Z6934 u92 92),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R Z616 u68 68) u92 92),(R Z4939 u86 86),Z7757,(R (R Z616 u68 68) u92 92)⟩,⟨Z1712,(R (R Z5824 u48 48) u112 112),Z1712,Z1712⟩,⟨Z2768,Z6572,Z2768,Z2768⟩,⟨Z3501,(R (R Z7065 u83 83) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u15 Z739 15),Z5117,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R (R Z6019 u68 68) u116 116),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z2986,(R Z6718 u68 68),Z2986,Z2986⟩,⟨Z3680,(R (R Z7333 u83 83) u92 92),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3756,(R Z7360 u83 83),(R u1 Z8 1)⟩,⟨(R u15 Z761 15),(R (R Z5153 u48 48) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2029,Z6059,Z2029,Z2029⟩,⟨(R u127 Z3051 127),(R Z6742 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z264,(R Z4093 u106 106),Z7588,Z264⟩,⟨Z1235,(R Z5436 u106 106),Z1235,Z1235⟩,⟨(R (R Z2294 u106 106) u112 112),(R Z6254 u83 83),(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨Z3215,(R Z6859 u68 68),Z3215,Z3215⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4764 u48 48) u112 112),Z7691,(R Z480 u26 26)⟩,⟨Z1504,(R (R Z5694 u48 48) u112 112),Z1504,Z1504⟩,⟨Z2594,(R Z6488 u92 92),Z2594,Z2594⟩,⟨Z3328,(R (R Z6979 u92 92) u116 116),Z3328,Z3328⟩⟩,⟨⟨Z671,(R (R Z4998 u48 48) u112 112),(R Z7790 u44 44),Z671⟩,⟨Z1808,(R (R Z5864 u48 48) u112 112),Z1808,Z1808⟩,⟨(R u127 Z2837 127),Z6623,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3555,(R (R Z7115 u92 92) u116 116),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3813,(R Z7411 u92 92),(R u1 Z44 1)⟩,⟨Z936,(R (R (R Z5323 u48 48) u86 86) u112 112),Z936,Z936⟩,⟨Z2104,(R Z6090 u116 116),Z2104,Z2104⟩,⟨Z3109,(R Z6785 u68 68),Z3109,Z3109⟩⟩,⟨⟨(R u15 Z318 15),(R Z4276 u86 86),Z7628,(R u15 Z318 15)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R (R Z5505 u48 48) u112 112),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2343,(R Z6292 u83 83),Z2343,Z2343⟩,⟨(R u63 Z3234 63),(R (R Z6882 u68 68) u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4849,Z7721,(R u15 Z524 15)⟩,⟨(R u90 Z1545 90),(R Z5735 u106 106),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2668,(R Z6522 u116 116),Z2668,Z2668⟩,⟨Z3397,(R Z6998 u116 116),Z3397,Z3397⟩⟩,⟨⟨Z704,(R (R Z5032 u48 48) u112 112),(R Z7836 u44 44),Z704⟩,⟨Z1846,(R Z5958 u68 68),Z1846,Z1846⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6675 u44 44),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3595,Z7137,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z156,Z3849,Z7440,Z156⟩,⟨Z1064,(R Z5363 u86 86),Z1064,Z1064⟩,⟨Z2146,(R Z6124 u92 92),Z2146,Z2146⟩,⟨(R u127 Z3151 127),(R (R Z6818 u68 68) u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4468,(R Z7646 u92 92),(R (R Z376 u24 24) u40 40)⟩,⟨(R (R Z1392 u83 83) u92 92),Z5616,(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2384,(R Z6404 u92 92),Z2384,Z2384⟩,⟨(R u127 Z3255 127),(R (R Z6920 u83 83) u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z576,(R (R Z4900 u48 48) u112 112),(R Z7738 u116 116),Z576⟩,⟨(R Z1631 u24 24),(R Z5771 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2732 113),(R Z6552 u44 44),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3454,Z7032,Z3454,Z3454⟩⟩,⟨⟨Z723,(R Z5077 u86 86),(R Z7852 u116 116),Z723⟩,⟨(R u102 Z1907 102),(R Z5992 u68 68),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u113 Z2952 113),(R Z6702 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3642,(R Z7170 u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3879,(R Z7487 u116 116),(R u65 Z221 65)⟩,⟨Z1129,(R Z5396 u86 86),Z1129,Z1129⟩,⟨Z2231,Z6155,Z2231,Z2231⟩,⟨Z3194,(R (R Z6836 u68 68) u116 116),Z3194,Z3194⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4709 u48 48) u112 112),(R Z7674 u92 92),(R u1 Z424 1)⟩,⟨Z1470,Z5652,Z1470,Z1470⟩,⟨(R u49 Z2520 49),(R Z6455 u92 92),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3292 127),Z6945,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z620 15),(R (R (R Z4948 u48 48) u86 86) u112 112),(R Z7761 u44 44),(R u15 Z620 15)⟩,⟨Z1736,(R (R Z5834 u48 48) u112 112),Z1736,Z1736⟩,⟨(R Z2778 u38 38),(R Z6584 u44 44),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3517,Z7071,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z744 79),Z5125,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z6024 u68 68),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R Z2990 u26 26),(R Z6722 u68 68),(R Z2990 u26 26),(R Z2990 u26 26)⟩,⟨Z3697,(R (R (R Z7340 u83 83) u92 92) u116 116),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3769,(R Z7368 u83 83),(R u65 Z24 65)⟩,⟨(R u79 Z785 79),(R (R (R Z5174 u48 48) u106 106) u112 112),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 (R u102 Z2068 102) 104),Z6067,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u127 Z3062 127),(R Z6746 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z272 u38 38),Z4132,Z7593,(R Z272 u38 38)⟩,⟨(R Z1259 u26 26),(R (R Z5450 u48 48) u112 112),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2303,(R Z6259 u83 83),Z2303,Z2303⟩,⟨Z3219,(R (R Z6869 u44 44) u68 68),Z3219,Z3219⟩⟩,⟨⟨(R Z484 u26 26),(R (R (R Z4795 u48 48) u86 86) u112 112),Z7695,(R Z484 u26 26)⟩,⟨Z1514,(R (R Z5704 u48 48) u112 112),Z1514,Z1514⟩,⟨(R u49 Z2598 49),Z6495,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3357,Z6983,Z3357,Z3357⟩⟩,⟨⟨Z686,Z5004,(R Z7795 u116 116),Z686⟩,⟨Z1812,(R (R Z5870 u48 48) u112 112),Z1812,Z1812⟩,⟨(R u127 Z2847 127),(R Z6654 u44 44),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3561,(R Z7123 u44 44),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3823,Z7422,(R u1 Z91 1)⟩,⟨(R Z940 u20 20),(R Z5342 u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2122,Z6096,Z2122,Z2122⟩,⟨(R (R Z3121 u92 92) u116 116),(R (R Z6790 u68 68) u116 116),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4305 u86 86),Z7632,(R u79 Z335 79)⟩,⟨(R u90 (R u82 Z1332 82) 90),(R Z5591 u106 106),(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨Z2348,Z6310,Z2348,Z2348⟩,⟨(R u63 Z3239 63),Z6890,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4858,(R Z7725 u44 44),(R u79 Z543 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5743 u48 48) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2672 u20 20),Z6527,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3415,(R Z7006 u116 116),Z3415,Z3415⟩⟩,⟨⟨Z710,(R Z5040 u106 106),(R Z7840 u116 116),Z710⟩,⟨Z1871,(R (R Z5967 u68 68) u83 83),Z1871,Z1871⟩,⟨(R u104 (R u88 Z2905 88) 104),(R (R Z6680 u44 44) u116 116),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3615,Z7144,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3860,(R Z7448 u44 44),(R Z164 u20 20)⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R (R Z5369 u48 48) u86 86) u112 112),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2156,Z6130,Z2156,Z2156⟩,⟨(R u127 Z3162 127),(R (R Z6823 u68 68) u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4540 u48 48) u112 112),(R Z7650 u92 92),(R u88 Z382 88)⟩,⟨Z1413,(R Z5633 u106 106),Z1413,Z1413⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6420,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3259 127),(R Z6924 u83 83),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4905 u86 86),(R Z7743 u44 44),(R Z588 u44 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5779 u48 48) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2744 113),(R Z6559 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3460,Z7036,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z729 15),(R Z5085 u86 86),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z6007 u68 68),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u113 Z2958 113),(R Z6707 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3651,(R Z7297 u83 83),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3883,(R Z7570 u92 92),(R u65 Z232 65)⟩,⟨(R Z1154 u24 24),(R (R Z5402 u86 86) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2238,(R Z6160 u116 116),Z2238,Z2238⟩,⟨Z3198,(R Z6842 u68 68),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4719 u48 48) u112 112),(R (R Z7678 u44 44) u92 92),(R u65 Z441 65)⟩,⟨Z1482,(R (R Z5659 u48 48) u112 112),Z1482,Z1482⟩,⟨(R u113 Z2531 113),(R Z6470 u92 92),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3299 127),Z6962,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4954,Z7765,(R u15 Z632 15)⟩,⟨Z1770,(R Z5846 u106 106),Z1770,Z1770⟩,⟨(R u102 Z2793 102),Z6595,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3527,(R Z7079 u116 116),Z3527,Z3527⟩⟩,⟨⟨(R u79 Z748 79),(R Z5131 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1975 102),Z6031,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u90 Z2998 90),(R Z6727 u68 68),(R u90 Z2998 90),(R u90 Z2998 90)⟩,⟨Z3719,(R Z7344 u83 83),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3793,(R (R Z7388 u44 44) u83 83),(R u65 Z30 65)⟩,⟨(R u79 Z790 79),(R (R Z5183 u48 48) u112 112),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2083,Z6078,Z2083,Z2083⟩,⟨Z3073,(R (R Z6768 u68 68) u83 83),Z3073,Z3073⟩⟩,⟨⟨(R u102 Z288 102),(R Z4164 u106 106),(R Z7602 u116 116),(R u102 Z288 102)⟩,⟨(R u90 Z1265 90),(R (R Z5469 u48 48) u112 112),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2318,(R (R Z6274 u44 44) u83 83),Z2318,Z2318⟩,⟨Z3223,(R (R Z6874 u44 44) u68 68),Z3223,Z3223⟩⟩,⟨⟨(R u90 Z491 90),(R Z4831 u106 106),(R Z7700 u44 44),(R u90 Z491 90)⟩,⟨(R u90 Z1527 90),Z5714,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2632 113),Z6510,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3375,(R Z6989 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z691,Z5010,(R (R Z7809 u44 44) u116 116),Z691⟩,⟨Z1817,Z5922,Z1817,Z1817⟩,⟨Z2855,(R Z6662 u116 116),Z2855,Z2855⟩,⟨Z3581,Z7128,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3829,(R (R Z7429 u44 44) u92 92),(R u1 Z104 1)⟩,⟨Z1026,(R Z5350 u86 86),Z1026,Z1026⟩,⟨(R Z2133 u106 106),(R Z6106 u83 83),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3125 63),(R Z6808 u68 68),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4340,(R Z7637 u92 92),(R u79 Z344 79)⟩,⟨Z1350,Z5598,Z1350,Z1350⟩,⟨Z2367,Z6328,Z2367,Z2367⟩,⟨(R u63 Z3247 63),Z6895,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4867,Z7729,(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5749 u48 48) u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2705 49),Z6535,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3432,Z7023,Z3432,Z3432⟩⟩,⟨⟨Z715,Z5050,(R Z7844 u44 44),Z715⟩,⟨(R Z1894 u38 38),(R Z5979 u68 68),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2921 49),(R Z6686 u44 44),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3619,(R Z7160 u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z194,Z3866,(R Z7458 u116 116),Z194⟩,⟨Z1084,(R (R Z5375 u86 86) u106 106),Z1084,Z1084⟩,⟨(R Z2214 u44 44),Z6139,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3166 127),(R (R Z6827 u68 68) u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z4636 u48 48) u112 112),(R (R Z7657 u92 92) u116 116),(R u104 (R u88 Z399 88) 104)⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z5637 u106 106),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6440 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3264,(R (R Z6929 u83 83) u116 116),Z3264,Z3264⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),(R (R Z4917 u48 48) u112 112),Z7747,(R (R Z612 u68 68) u92 92)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5786,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2755,Z6566,Z2755,Z2755⟩,⟨Z3465,(R Z7058 u83 83),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5098 u48 48) u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 Z1958 102),(R (R Z6012 u44 44) u68 68),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2971,Z6712,Z2971,Z2971⟩,⟨Z3665,(R Z7322 u83 83),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z244,(R Z3988 u86 86),(R Z7576 u92 92),Z244⟩,⟨(R Z1181 u83 83),(R (R (R Z5408 u48 48) u86 86) u112 112),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2277,Z6166,Z2277,Z2277⟩,⟨Z3202,(R Z6846 u68 68),Z3202,Z3202⟩⟩,⟨⟨(R u65 Z450 65),Z4740,(R (R Z7682 u92 92) u116 116),(R u65 Z450 65)⟩,⟨Z1494,(R Z5665 u106 106),Z1494,Z1494⟩,⟨(R u113 Z2537 113),(R (R Z6475 u44 44) u92 92),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3319,Z6970,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z647 79),Z4979,Z7770,(R u79 Z647 79)⟩,⟨Z1787,(R Z5850 u106 106),Z1787,Z1787⟩,⟨(R u63 Z2811 63),Z6608,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3533,(R Z7104 u116 116),Z3533,Z3533⟩⟩,⟨⟨(R u79 Z752 79),Z5137,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z2001 u40 40),(R Z6040 u83 83),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z3019 63),(R (R Z6732 u68 68) u83 83),(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3735,(R (R Z7350 u83 83) u116 116),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3745,(R Z7356 u83 83),(R u1 Z5 1)⟩,⟨Z758,Z5146,Z758,Z758⟩,⟨(R u104 Z2009 104),(R Z6054 u92 92),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z3045 127),(R Z6738 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z258,(R (R Z4033 u48 48) u112 112),Z7584,Z258⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5417 u86 86),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R (R Z2291 u106 106) u112 112),(R (R Z6246 u83 83) u92 92),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨Z3212,(R Z6855 u68 68),Z3212,Z3212⟩⟩,⟨⟨Z466,Z4750,(R Z7687 u92 92),Z466⟩,⟨Z1500,(R (R (R Z5689 u48 48) u106 106) u112 112),Z1500,Z1500⟩,⟨(R u49 Z2546 49),(R (R Z6484 u92 92) u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3325,(R Z6976 u92 92),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z659 79),Z4990,(R Z7787 u44 44),(R u79 Z659 79)⟩,⟨Z1799,(R (R Z5858 u48 48) u112 112),Z1799,Z1799⟩,⟨(R u63 Z2826 63),Z6616,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3542,(R Z7112 u92 92),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3800,(R (R Z7395 u83 83) u116 116),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5191,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2095,(R Z6084 u44 44),Z2095,Z2095⟩,⟨(R Z3094 u44 44),(R Z6782 u68 68),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4263 u86 86),Z7622,(R u15 Z308 15)⟩,⟨(R Z1287 u81 81),(R (R Z5499 u48 48) u112 112),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2338,(R Z6286 u83 83),Z2338,Z2338⟩,⟨Z3228,(R Z6879 u68 68),Z3228,Z3228⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4845 u48 48) u112 112),Z7710,(R u15 Z517 15)⟩,⟨Z1536,Z5730,Z1536,Z1536⟩,⟨Z2655,Z6519,Z2655,Z2655⟩,⟨Z3393,Z6995,Z3393,Z3393⟩⟩,⟨⟨Z696,Z5019,(R Z7833 u44 44),Z696⟩,⟨Z1834,(R Z5954 u68 68),Z1834,Z1834⟩,⟨(R Z2881 u24 24),Z6670,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3591,(R Z7134 u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z148,Z3843,Z7434,Z148⟩,⟨Z1046,(R (R (R Z5359 u48 48) u86 86) u112 112),Z1046,Z1046⟩,⟨Z2143,Z6120,Z2143,Z2143⟩,⟨(R u63 Z3138 63),(R (R Z6815 u68 68) u116 116),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z364,Z4432,(R Z7642 u92 92),Z364⟩,⟨(R (R Z1388 u83 83) u92 92),(R (R Z5613 u48 48) u112 112),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨(R (R Z2374 u38 38) u48 48),Z6343,(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,⟨(R u127 Z3252 127),Z6900,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z565,(R (R Z4894 u48 48) u112 112),Z7735,Z565⟩,⟨(R Z1628 u24 24),(R (R Z5764 u48 48) u112 112),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2719 49),Z6547,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3439,(R Z7029 u44 44),Z3439,Z3439⟩⟩,⟨⟨Z720,Z5056,(R Z7849 u116 116),Z720⟩,⟨(R u102 Z1901 102),(R Z5987 u68 68),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2943 113),Z6695,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3637,(R Z7166 u44 44),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3876,(R Z7482 u44 44),(R u1 Z211 1)⟩,⟨(R (R Z1098 u18 18) u24 24),(R Z5381 u86 86),(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨Z2224,(R Z6150 u44 44),Z2224,Z2224⟩,⟨Z3186,(R Z6833 u68 68),Z3186,Z3186⟩⟩,⟨⟨(R u1 Z415 1),Z4676,(R Z7665 u92 92),(R u1 Z415 1)⟩,⟨Z1465,(R (R Z5648 u48 48) u112 112),Z1465,Z1465⟩,⟨(R u49 Z2514 49),(R Z6450 u92 92),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3271 63),Z6936,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R (R Z617 u68 68) u92 92),(R Z4940 u86 86),Z7758,(R (R Z617 u68 68) u92 92)⟩,⟨(R Z1733 u38 38),(R (R Z5828 u48 48) u112 112),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R Z2774 u38 38),Z6579,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3503,(R Z7066 u83 83),Z3503,Z3503⟩⟩,⟨⟨(R u15 Z741 15),(R Z5120 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R Z6020 u68 68) u116 116),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R Z2987 u26 26),(R (R Z6719 u68 68) u92 92),(R Z2987 u26 26),(R Z2987 u26 26)⟩,⟨Z3683,(R (R Z7334 u83 83) u92 92),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3763,(R Z7361 u83 83),(R u1 Z9 1)⟩,⟨(R u15 Z763 15),Z5156,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 (R u102 Z2057 102) 104),Z6062,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u127 Z3056 127),(R (R Z6743 u44 44) u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4105 u48 48) u112 112),Z7589,(R Z269 u38 38)⟩,⟨Z1254,(R (R Z5439 u48 48) u112 112),Z1254,Z1254⟩,⟨Z2295,(R Z6255 u83 83),Z2295,Z2295⟩,⟨Z3216,(R (R Z6860 u68 68) u116 116),Z3216,Z3216⟩⟩,⟨⟨Z481,Z4767,(R Z7692 u44 44),Z481⟩,⟨Z1508,(R (R Z5698 u48 48) u112 112),Z1508,Z1508⟩,⟨(R u49 Z2595 49),(R Z6490 u92 92),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3351,(R Z6980 u92 92),Z3351,Z3351⟩⟩,⟨⟨Z676,Z5000,(R Z7791 u116 116),Z676⟩,⟨Z1809,(R (R Z5865 u48 48) u112 112),Z1809,Z1809⟩,⟨(R u127 Z2840 127),Z6624,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3557,(R Z7116 u92 92),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z88,Z3816,Z7412,Z88⟩,⟨Z937,(R Z5326 u86 86),Z937,Z937⟩,⟨Z2107,(R Z6091 u116 116),Z2107,Z2107⟩,⟨(R Z3118 u116 116),(R Z6787 u68 68),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u15 Z320 15),(R (R (R Z4297 u48 48) u86 86) u112 112),Z7629,(R u15 Z320 15)⟩,⟨(R u90 (R u82 Z1323 82) 90),Z5507,(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨Z2344,(R Z6301 u92 92),Z2344,Z2344⟩,⟨(R u63 Z3235 63),(R Z6883 u68 68),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4852 u106 106),Z7722,(R u15 Z525 15)⟩,⟨(R Z1550 u86 86),(R Z5736 u106 106),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R Z2669 u20 20),(R Z6523 u116 116),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3399,Z6999,Z3399,Z3399⟩⟩,⟨⟨Z705,Z5034,(R Z7837 u116 116),Z705⟩,⟨(R u104 Z1849 104),(R Z5959 u68 68),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6676 u44 44),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3596,Z7141,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z159,Z3854,(R Z7441 u116 116),Z159⟩,⟨Z1065,(R (R Z5366 u86 86) u106 106),Z1065,Z1065⟩,⟨Z2153,Z6126,Z2153,Z2153⟩,⟨(R u127 Z3152 127),(R (R Z6819 u68 68) u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4476,(R (R Z7647 u44 44) u92 92),(R (R Z377 u24 24) u40 40)⟩,⟨Z1400,(R Z5625 u106 106),Z1400,Z1400⟩,⟨(R u102 Z2394 102),Z6406,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3256 127),(R Z6921 u83 83),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z579,Z4901,Z7739,Z579⟩,⟨(R u88 Z1646 88),(R Z5772 u106 106),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2733 113),Z6555,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3455,Z7033,Z3455,Z3455⟩⟩,⟨⟨(R u15 Z726 15),(R Z5078 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1911,(R Z5996 u68 68),Z1911,Z1911⟩,⟨(R u113 Z2953 113),(R Z6703 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3644,(R Z7171 u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3880,Z7488,(R u65 Z225 65)⟩,⟨Z1142,(R (R (R (R Z5399 u48 48) u86 86) u106 106) u112 112),Z1142,Z1142⟩,⟨Z2235,Z6156,Z2235,Z2235⟩,⟨Z3195,(R Z6837 u68 68),Z3195,Z3195⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4711 u48 48) u112 112),(R (R Z7675 u92 92) u116 116),(R u1 Z426 1)⟩,⟨Z1471,Z5653,Z1471,Z1471⟩,⟨(R u49 Z2522 49),(R Z6456 u92 92),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3294 127),(R Z6959 u92 92),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4950 u86 86),(R Z7762 u44 44),(R u15 Z621 15)⟩,⟨(R Z1737 u38 38),(R (R (R Z5839 u48 48) u106 106) u112 112),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2779 u38 38),Z6587,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3521,Z7072,Z3521,Z3521⟩⟩,⟨⟨(R u79 Z745 79),Z5126,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1967 102),(R Z6026 u68 68),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R Z2991 u26 26),(R Z6723 u68 68),(R Z2991 u26 26),(R Z2991 u26 26)⟩,⟨Z3701,(R (R Z7341 u83 83) u92 92),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3771,(R Z7371 u83 83),(R u65 Z25 65)⟩,⟨(R u79 Z786 79),(R Z5176 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 (R u102 Z2069 102) 104),Z6068,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u127 Z3063 127),(R Z6747 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z273 u38 38),Z4140,(R Z7594 u116 116),(R Z273 u38 38)⟩,⟨(R Z1260 u26 26),(R (R Z5460 u48 48) u112 112),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2304,(R Z6260 u83 83),Z2304,Z2304⟩,⟨Z3220,(R Z6870 u68 68),Z3220,Z3220⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z4809 u48 48) u112 112),Z7696,(R Z485 u26 26)⟩,⟨Z1515,Z5707,Z1515,Z1515⟩,⟨(R u49 Z2607 49),Z6496,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3359,Z6986,Z3359,Z3359⟩⟩,⟨⟨Z688,Z5007,Z7796,Z688⟩,⟨Z1813,(R (R Z5871 u48 48) u112 112),Z1813,Z1813⟩,⟨(R u127 Z2849 127),(R Z6656 u44 44),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3572,(R Z7125 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3826,(R Z7423 u92 92),(R u1 Z92 1)⟩,⟨(R Z941 u20 20),(R (R Z5345 u86 86) u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2125,Z6098,Z2125,Z2125⟩,⟨(R (R Z3122 u92 92) u116 116),(R Z6791 u68 68),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R u79 Z340 79),Z4320,(R Z7633 u92 92),(R u79 Z340 79)⟩,⟨(R u90 (R u82 Z1334 82) 90),(R (R Z5594 u48 48) u112 112),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨Z2354,Z6312,Z2354,Z2354⟩,⟨(R u63 Z3241 63),Z6891,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4861 u106 106),(R Z7726 u44 44),(R u79 Z544 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5746,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2673 u20 20),Z6528,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3417,Z7008,Z3417,Z3417⟩⟩,⟨⟨Z711,(R Z5041 u106 106),(R Z7841 u116 116),Z711⟩,⟨Z1885,(R (R Z5968 u68 68) u83 83),Z1885,Z1885⟩,⟨Z2912,(R Z6682 u44 44),Z2912,Z2912⟩,⟨Z3616,(R Z7149 u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3861,Z7449,(R Z165 u20 20)⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z5370 u86 86),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2189,Z6131,Z2189,Z2189⟩,⟨(R u127 Z3163 127),(R (R (R Z6824 u44 44) u68 68) u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z4576 u48 48) u112 112),(R Z7651 u92 92),(R u104 (R u88 Z389 88) 104)⟩,⟨(R (R Z1415 u20 20) u26 26),(R (R (R Z5634 u48 48) u106 106) u112 112),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6430 u44 44),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3260 127),(R Z6926 u83 83),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4908,Z7744,(R Z590 u44 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5783 u48 48) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2745 113),(R Z6560 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3462,(R Z7053 u83 83),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z730 15),(R Z5086 u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z6008 u68 68),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2961,(R Z6708 u116 116),Z2961,Z2961⟩,⟨Z3654,(R Z7298 u83 83),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3884,(R (R Z7573 u44 44) u92 92),(R u65 Z237 65)⟩,⟨(R u88 Z1158 88),(R (R (R Z5404 u48 48) u86 86) u112 112),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2240,Z6162,Z2240,Z2240⟩,⟨Z3199,(R (R Z6843 u44 44) u68 68),Z3199,Z3199⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4720 u48 48) u112 112),(R (R (R Z7679 u44 44) u92 92) u116 116),(R u65 Z446 65)⟩,⟨Z1490,Z5660,Z1490,Z1490⟩,⟨(R u113 Z2532 113),(R Z6472 u92 92),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R Z3316 u112 112),(R Z6966 u44 44),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u15 Z634 15),Z4955,(R Z7766 u116 116),(R u15 Z634 15)⟩,⟨Z1782,(R (R (R Z5847 u48 48) u106 106) u112 112),Z1782,Z1782⟩,⟨(R (R Z2801 u86 86) u114 114),Z6596,(R (R Z2801 u86 86) u114 114),(R (R Z2801 u86 86) u114 114)⟩,⟨Z3528,Z7097,Z3528,Z3528⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5134 u48 48) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1977,Z6032,Z1977,Z1977⟩,⟨(R u90 Z3004 90),(R (R Z6728 u68 68) u116 116),(R u90 Z3004 90),(R u90 Z3004 90)⟩,⟨Z3721,(R Z7347 u83 83),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3794,(R (R Z7390 u44 44) u83 83),(R u65 Z32 65)⟩,⟨(R u79 Z792 79),(R (R Z5187 u48 48) u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2084,Z6079,Z2084,Z2084⟩,⟨Z3082,(R (R Z6777 u68 68) u83 83),Z3082,Z3082⟩⟩,⟨⟨(R (R Z294 u66 66) u86 86),(R (R Z4173 u48 48) u112 112),Z7603,(R (R Z294 u66 66) u86 86)⟩,⟨(R u90 Z1267 90),(R (R Z5484 u48 48) u112 112),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2319,(R (R Z6276 u44 44) u83 83),Z2319,Z2319⟩,⟨Z3224,(R (R (R Z6875 u44 44) u68 68) u116 116),Z3224,Z3224⟩⟩,⟨⟨(R u90 Z497 90),(R (R Z4834 u48 48) u112 112),(R Z7702 u116 116),(R u90 Z497 90)⟩,⟨Z1529,Z5715,Z1529,Z1529⟩,⟨(R u113 Z2634 113),Z6511,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3376,Z6990,Z3376,Z3376⟩⟩,⟨⟨Z692,Z5011,Z7814,Z692⟩,⟨Z1818,Z5930,Z1818,Z1818⟩,⟨Z2859,(R Z6664 u116 116),Z2859,Z2859⟩,⟨Z3582,Z7129,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3830,(R Z7430 u92 92),(R u65 Z127 65)⟩,⟨Z1027,(R Z5351 u86 86),Z1027,Z1027⟩,⟨(R Z2134 u106 106),(R Z6108 u83 83),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3126 63),(R Z6809 u68 68),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4356 u48 48) u112 112),(R (R Z7638 u44 44) u92 92),(R u79 Z346 79)⟩,⟨Z1355,Z5600,Z1355,Z1355⟩,⟨(R (R Z2369 u38 38) u48 48),(R Z6330 u44 44),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨(R u127 Z3248 127),(R Z6896 u44 44),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4879 u48 48) u112 112),(R Z7730 u116 116),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5750,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2706 49),Z6538,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3433,(R Z7024 u116 116),Z3433,Z3433⟩⟩,⟨⟨Z716,(R (R Z5051 u48 48) u112 112),(R Z7845 u44 44),Z716⟩,⟨(R Z1896 u38 38),(R Z5980 u68 68),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2927 49),(R Z6687 u44 44),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3620,Z7162,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3868,Z7464,(R u1 Z195 1)⟩,⟨Z1085,(R Z5376 u86 86),Z1085,Z1085⟩,⟨Z2217,Z6140,Z2217,Z2217⟩,⟨Z3175,(R (R Z6828 u68 68) u92 92),Z3175,Z3175⟩⟩,⟨⟨Z406,Z4640,(R Z7658 u92 92),Z406⟩,⟨Z1447,(R (R Z5639 u48 48) u112 112),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6442,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3265 63),(R Z6930 u83 83),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z613 u68 68),Z4918,(R Z7754 u44 44),(R Z613 u68 68)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5817 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2757,Z6567,Z2757,Z2757⟩,⟨Z3467,(R Z7060 u83 83),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z735 15),Z5101,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1959 102),(R Z6015 u68 68),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2976,(R Z6713 u68 68),Z2976,Z2976⟩,⟨Z3666,(R Z7330 u83 83),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z247,Z3992,(R Z7577 u92 92),Z247⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5410 u86 86),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2278,Z6168,Z2278,Z2278⟩,⟨Z3203,(R Z6847 u68 68),Z3203,Z3203⟩⟩,⟨⟨(R u65 Z452 65),(R Z4744 u106 106),(R Z7683 u92 92),(R u65 Z452 65)⟩,⟨Z1495,(R (R Z5668 u48 48) u112 112),Z1495,Z1495⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R Z6476 u44 44) u92 92),(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨Z3320,(R Z6971 u92 92),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z648 79),Z4981,(R Z7782 u44 44),(R u79 Z648 79)⟩,⟨Z1788,(R Z5851 u106 106),Z1788,Z1788⟩,⟨(R u63 Z2814 63),(R Z6610 u44 44),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3536,Z7106,Z3536,Z3536⟩⟩,⟨⟨(R u79 Z753 79),Z5138,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z2002 u40 40),Z6043,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z3024 63),(R Z6733 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3737,(R Z7351 u83 83),Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3746,(R (R Z7357 u44 44) u83 83),(R u1 Z6 1)⟩,⟨(R u15 Z759 15),Z5147,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 Z2010 104),(R Z6056 u92 92),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z3049 127),(R Z6739 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z259,(R (R Z4035 u48 48) u112 112),(R Z7585 u116 116),Z259⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5431,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R Z2292 u106 106),(R (R Z6248 u83 83) u92 92),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3213,(R Z6857 u68 68),Z3213,Z3213⟩⟩,⟨⟨Z472,Z4757,Z7688,Z472⟩,⟨Z1502,(R Z5691 u106 106),Z1502,Z1502⟩,⟨(R u49 Z2547 49),(R Z6486 u92 92),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3326,(R (R Z6977 u44 44) u92 92),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z660 79),Z4991,(R (R Z7788 u44 44) u116 116),(R u79 Z660 79)⟩,⟨Z1800,(R (R Z5859 u48 48) u112 112),Z1800,Z1800⟩,⟨Z2829,(R Z6619 u116 116),Z2829,Z2829⟩,⟨Z3543,(R (R Z7113 u44 44) u92 92),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3810,(R (R Z7396 u83 83) u116 116),(R u1 Z40 1)⟩,⟨Z934,Z5192,Z934,Z934⟩,⟨Z2096,Z6087,Z2096,Z2096⟩,⟨(R Z3096 u44 44),(R Z6783 u68 68),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4264 u86 86),(R Z7623 u44 44),(R u15 Z309 15)⟩,⟨(R u90 (R u82 Z1319 82) 90),(R (R Z5503 u48 48) u112 112),(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨Z2339,(R Z6288 u83 83),Z2339,Z2339⟩,⟨Z3229,(R Z6880 u68 68),Z3229,Z3229⟩⟩,⟨⟨(R u15 Z518 15),Z4847,Z7719,(R u15 Z518 15)⟩,⟨(R u90 Z1538 90),Z5731,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2658,Z6520,Z2658,Z2658⟩,⟨Z3394,(R Z6996 u44 44),Z3394,Z3394⟩⟩,⟨⟨Z697,Z5020,(R (R Z7834 u44 44) u116 116),Z697⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z5955 u68 68),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6672,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3593,Z7135,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z152,Z3847,Z7436,Z152⟩,⟨Z1048,(R Z5360 u86 86),Z1048,Z1048⟩,⟨Z2144,(R Z6121 u92 92),Z2144,Z2144⟩,⟨(R u63 Z3139 63),(R Z6816 u68 68),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4456 u48 48) u112 112),(R Z7643 u92 92),(R Z374 u24 24)⟩,⟨(R (R Z1389 u83 83) u92 92),Z5614,(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R u102 Z2382 102),Z6348,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3253 127),(R Z6917 u83 83),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z567,(R (R Z4898 u48 48) u112 112),(R Z7736 u44 44),Z567⟩,⟨Z1629,(R Z5769 u106 106),Z1629,Z1629⟩,⟨(R u113 Z2727 113),Z6548,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3451,(R Z7030 u44 44),Z3451,Z3451⟩⟩,⟨⟨Z721,(R Z5075 u86 86),(R Z7850 u116 116),Z721⟩,⟨(R u102 Z1905 102),(R Z5990 u68 68),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2946 113),Z6696,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3639,(R Z7167 u116 116),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3877,(R Z7483 u116 116),(R u1 Z212 1)⟩,⟨(R Z1100 u24 24),(R (R Z5390 u86 86) u106 106),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2229,(R Z6151 u44 44),Z2229,Z2229⟩,⟨Z3188,(R (R Z6834 u44 44) u68 68),Z3188,Z3188⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4680 u48 48) u112 112),(R Z7666 u92 92),(R u1 Z421 1)⟩,⟨Z1466,(R (R Z5649 u48 48) u112 112),Z1466,Z1466⟩,⟨(R u49 Z2515 49),(R Z6452 u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3273 63),(R Z6941 u44 44),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z618,(R Z4941 u86 86),(R Z7759 u44 44),Z618⟩,⟨(R Z1734 u38 38),(R (R Z5832 u48 48) u112 112),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2776 u38 38),Z6580,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3505,(R Z7067 u83 83),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5123 u48 48) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z6022 u68 68),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R Z2988 u26 26),(R Z6720 u68 68),(R Z2988 u26 26),(R Z2988 u26 26)⟩,⟨Z3686,(R (R (R Z7338 u44 44) u83 83) u92 92),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3765,(R (R Z7365 u44 44) u83 83),(R u1 Z12 1)⟩,⟨(R u15 Z764 15),(R (R Z5168 u48 48) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z6063,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u127 Z3057 127),(R Z6744 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4108 u48 48) u112 112),Z7591,(R Z270 u38 38)⟩,⟨(R Z1256 u26 26),Z5442,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2300,(R Z6256 u83 83),Z2300,Z2300⟩,⟨Z3217,(R Z6861 u68 68),Z3217,Z3217⟩⟩,⟨⟨(R Z482 u26 26),(R Z4788 u86 86),Z7693,(R Z482 u26 26)⟩,⟨Z1509,(R (R Z5702 u48 48) u112 112),Z1509,Z1509⟩,⟨(R u49 Z2596 49),(R Z6492 u92 92),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3352,(R Z6981 u92 92),Z3352,Z3352⟩⟩,⟨⟨Z680,Z5001,Z7793,Z680⟩,⟨Z1810,Z5868,Z1810,Z1810⟩,⟨(R u127 Z2841 127),Z6627,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3559,(R Z7117 u92 92),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3817,Z7413,(R u1 Z89 1)⟩,⟨(R Z938 u20 20),(R Z5340 u86 86),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2108,(R Z6092 u116 116),Z2108,Z2108⟩,⟨(R (R Z3119 u92 92) u116 116),(R (R Z6788 u44 44) u68 68),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u79 Z328 79),(R (R (R Z4299 u48 48) u86 86) u112 112),(R Z7630 u116 116),(R u79 Z328 79)⟩,⟨(R u90 Z1324 90),Z5587,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2345,(R Z6302 u92 92),Z2345,Z2345⟩,⟨(R u63 Z3237 63),(R Z6885 u83 83),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4855 u48 48) u112 112),(R Z7723 u44 44),(R u15 Z531 15)⟩,⟨Z1553,(R Z5737 u106 106),Z1553,Z1553⟩,⟨(R Z2670 u20 20),(R Z6524 u116 116),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3412,Z7000,Z3412,Z3412⟩⟩,⟨⟨Z707,(R (R (R Z5038 u48 48) u106 106) u112 112),Z7838,Z707⟩,⟨(R u104 Z1855 104),(R Z5960 u68 68),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R (R Z6678 u44 44) u116 116),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3613,(R Z7142 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3858,Z7443,(R Z162 u20 20)⟩,⟨Z1069,(R Z5367 u86 86),Z1069,Z1069⟩,⟨Z2154,Z6127,Z2154,Z2154⟩,⟨(R u127 Z3153 127),(R (R Z6820 u68 68) u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4500 u48 48) u112 112),(R Z7648 u92 92),(R (R Z378 u24 24) u40 40)⟩,⟨Z1401,(R (R Z5628 u48 48) u112 112),Z1401,Z1401⟩,⟨(R (R Z2397 u106 106) u112 112),Z6410,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3257 127),(R Z6922 u83 83),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z582,Z4902,Z7740,Z582⟩,⟨(R u88 Z1647 88),(R Z5773 u106 106),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2739 113),Z6556,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3456,(R Z7034 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5081 u86 86) u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1923,(R Z5999 u68 68),Z1923,Z1923⟩,⟨(R u113 Z2955 113),(R Z6704 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3645,(R (R Z7295 u83 83) u92 92),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3881,(R Z7567 u92 92),(R u65 Z226 65)⟩,⟨Z1148,(R (R Z5400 u86 86) u106 106),Z1148,Z1148⟩,⟨Z2236,(R Z6158 u116 116),Z2236,Z2236⟩,⟨Z3196,(R Z6838 u68 68),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4712 u48 48) u112 112),(R Z7676 u92 92),(R u65 Z434 65)⟩,⟨Z1478,Z5655,Z1478,Z1478⟩,⟨(R u49 Z2524 49),(R Z6463 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3295 127),Z6960,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4951 u86 86),(R Z7763 u116 116),(R u15 Z622 15)⟩,⟨(R (R (R Z1762 u66 66) u106 106) u114 114),(R (R (R Z5843 u48 48) u106 106) u112 112),(R (R (R Z1762 u66 66) u106 106) u114 114),(R (R (R Z1762 u66 66) u106 106) u114 114)⟩,⟨Z2781,(R Z6591 u116 116),Z2781,Z2781⟩,⟨Z3524,(R Z7077 u44 44),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z746 79),Z5127,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1968 102),(R Z6027 u68 68),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2992,(R Z6725 u68 68),Z2992,Z2992⟩,⟨Z3703,(R (R Z7342 u83 83) u92 92),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3773,(R Z7386 u83 83),(R u65 Z27 65)⟩,⟨(R u79 Z787 79),(R Z5177 u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z6071,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨Z3068,(R (R Z6764 u68 68) u83 83),Z3068,Z3068⟩⟩,⟨⟨(R u102 Z277 102),Z4144,Z7595,(R u102 Z277 102)⟩,⟨(R u90 Z1262 90),Z5463,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2312,(R Z6264 u83 83),Z2312,Z2312⟩,⟨Z3221,(R Z6872 u68 68),Z3221,Z3221⟩⟩,⟨⟨Z486,Z4827,Z7697,Z486⟩,⟨Z1516,(R Z5710 u106 106),Z1516,Z1516⟩,⟨(R u49 Z2609 49),Z6503,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3372,(R Z6987 u44 44),Z3372,Z3372⟩⟩,⟨⟨Z689,(R (R Z5008 u48 48) u112 112),Z7804,Z689⟩,⟨Z1814,Z5872,Z1814,Z1814⟩,⟨(R u127 Z2850 127),Z6659,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3575,Z7126,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3827,(R Z7424 u92 92),(R u1 Z100 1)⟩,⟨Z1023,(R Z5346 u86 86),Z1023,Z1023⟩,⟨(R Z2130 u106 106),Z6099,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R (R Z3123 u92 92) u116 116),(R (R Z6806 u68 68) u92 92),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R u79 Z341 79),Z4324,(R Z7634 u92 92),(R u79 Z341 79)⟩,⟨(R (R u90 Z1337 90) u92 92),Z5596,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2355,Z6316,Z2355,Z2355⟩,⟨(R u63 Z3242 63),Z6892,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4864 u48 48) u112 112),(R Z7727 u116 116),(R u79 Z545 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5747 u48 48) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2700,Z6530,Z2700,Z2700⟩,⟨Z3418,(R Z7013 u116 116),Z3418,Z3418⟩⟩,⟨⟨Z713,(R (R Z5043 u48 48) u112 112),Z7842,Z713⟩,⟨(R Z1892 u38 38),(R Z5970 u68 68),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2914 49),(R Z6683 u44 44),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3617,(R Z7158 u44 44),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3863,(R Z7450 u116 116),(R Z166 u20 20)⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z5371 u86 86),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R Z2210 u44 44),Z6132,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3164 127),(R (R Z6825 u68 68) u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4633 u48 48) u112 112),(R (R Z7655 u44 44) u92 92),(R u88 Z393 88)⟩,⟨(R (R Z1416 u20 20) u26 26),(R Z5635 u106 106),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6436,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3261 127),(R (R Z6927 u44 44) u83 83),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z595,Z4910,(R Z7745 u116 116),Z595⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5784 u48 48) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2750,Z6563,Z2750,Z2750⟩,⟨Z3463,(R (R Z7056 u83 83) u92 92),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z731 15),(R Z5087 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R Z6010 u44 44) u68 68),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2965,Z6710,Z2965,Z2965⟩,⟨Z3661,(R Z7306 u83 83),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3885,(R Z7574 u92 92),(R u65 Z238 65)⟩,⟨(R u88 Z1159 88),(R Z5406 u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2241,Z6163,Z2241,Z2241⟩,⟨Z3200,(R Z6844 u68 68),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z447 65),Z4733,(R (R Z7680 u44 44) u92 92),(R u65 Z447 65)⟩,⟨Z1491,Z5661,Z1491,Z1491⟩,⟨(R u113 Z2534 113),(R (R Z6473 u44 44) u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3317,(R Z6968 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4962 u48 48) u112 112),(R Z7767 u116 116),(R u79 Z645 79)⟩,⟨Z1783,(R (R (R Z5848 u48 48) u106 106) u112 112),Z1783,Z1783⟩,⟨Z2806,Z6599,Z2806,Z2806⟩,⟨Z3530,Z7101,Z3530,Z3530⟩⟩,⟨⟨(R u79 Z750 79),Z5135,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1989,(R Z6038 u83 83),Z1989,Z1989⟩,⟨(R (R Z3012 u106 106) u114 114),(R Z6729 u68 68),(R (R Z3012 u106 106) u114 114),(R (R Z3012 u106 106) u114 114)⟩,⟨Z3722,(R (R Z7348 u44 44) u83 83),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3795,(R (R Z7392 u83 83) u116 116),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R Z810 u112 112),(R (R Z5188 u48 48) u112 112),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z2086,Z6080,Z2086,Z2086⟩,⟨Z3084,(R (R Z6778 u68 68) u83 83),Z3084,Z3084⟩⟩,⟨⟨Z300,(R (R Z4175 u48 48) u112 112),(R Z7609 u116 116),Z300⟩,⟨(R u90 Z1268 90),(R (R (R Z5490 u48 48) u106 106) u112 112),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2326,(R Z6280 u83 83),Z2326,Z2326⟩,⟨Z3225,(R (R Z6876 u44 44) u68 68),Z3225,Z3225⟩⟩,⟨⟨(R (R Z507 u66 66) u106 106),Z4836,Z7703,(R (R Z507 u66 66) u106 106)⟩,⟨Z1530,Z5716,Z1530,Z1530⟩,⟨(R (R Z2645 u83 83) u116 116),Z6512,(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3378,Z6991,Z3378,Z3378⟩⟩,⟨⟨Z693,(R Z5014 u106 106),(R Z7815 u116 116),Z693⟩,⟨Z1821,(R Z5935 u44 44),Z1821,Z1821⟩,⟨Z2860,Z6666,Z2860,Z2860⟩,⟨Z3585,Z7131,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3831,(R (R Z7431 u92 92) u116 116),(R u65 Z129 65)⟩,⟨Z1032,(R Z5352 u86 86),Z1032,Z1032⟩,⟨Z2135,Z6110,Z2135,Z2135⟩,⟨(R u63 Z3127 63),(R Z6812 u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z349,Z4360,(R Z7639 u92 92),Z349⟩,⟨Z1356,(R (R Z5604 u48 48) u112 112),Z1356,Z1356⟩,⟨(R (R Z2370 u38 38) u48 48),Z6336,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R u127 Z3249 127),Z6897,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4885 u48 48) u106 106) u112 112),(R Z7731 u116 116),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5751,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2707 49),Z6539,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3434,Z7026,Z3434,Z3434⟩⟩,⟨⟨Z717,(R (R Z5052 u48 48) u112 112),(R (R Z7846 u44 44) u116 116),Z717⟩,⟨Z1897,(R (R Z5981 u68 68) u92 92),Z1897,Z1897⟩,⟨(R u49 Z2930 49),(R Z6688 u44 44),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3632,(R Z7163 u44 44),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3873,(R Z7479 u44 44),(R u1 Z200 1)⟩,⟨Z1086,(R Z5377 u86 86),Z1086,Z1086⟩,⟨Z2218,Z6146,Z2218,Z2218⟩,⟨Z3177,(R Z6829 u68 68),Z3177,Z3177⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4657 u48 48) u106 106) u112 112),(R Z7659 u92 92),(R u1 Z408 1)⟩,⟨Z1452,(R (R Z5643 u48 48) u112 112),Z1452,Z1452⟩,⟨(R u49 Z2509 49),Z6444,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3266 63),(R Z6931 u83 83),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z614 u92 92),Z4919,Z7755,(R Z614 u92 92)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5819 u48 48) u106 106) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2764,Z6568,Z2764,Z2764⟩,⟨Z3498,(R Z7062 u83 83),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z737 15),Z5115,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u102 Z1960 102),(R Z6016 u68 68),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2977,(R (R Z6715 u68 68) u83 83),Z2977,Z2977⟩,⟨Z3668,(R Z7331 u83 83),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z249,Z4000,Z7578,Z249⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R (R Z5412 u48 48) u86 86) u112 112),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2288,(R Z6234 u83 83),Z2288,Z2288⟩,⟨Z3208,(R (R Z6851 u44 44) u68 68),Z3208,Z3208⟩⟩,⟨⟨Z455,(R (R Z4747 u48 48) u112 112),(R Z7684 u92 92),Z455⟩,⟨Z1496,Z5671,Z1496,Z1496⟩,⟨(R u49 Z2542 49),(R Z6480 u92 92),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3321,(R Z6972 u92 92),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z656 79),Z4983,Z7783,(R u79 Z656 79)⟩,⟨Z1789,(R Z5852 u106 106),Z1789,Z1789⟩,⟨(R u63 Z2815 63),(R Z6611 u44 44),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3538,(R Z7107 u92 92),Z3538,Z3538⟩⟩,⟨⟨(R u79 Z754 79),(R Z5141 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 Z2004 104),Z6051,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z3025 63),(R Z6735 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3739,(R Z7352 u83 83),Z3739,Z3739⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36737 ok36737)
