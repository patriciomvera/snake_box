import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s33461 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457359) (lf 7748542319452104507412) (lf 57349)) (node (lf 57727112241161) (lf 100066027552796) (lf 57727112241161) (lf 57727112241161)) (node (lf 63228026216531) (lf 963875879145537600) (lf 63228026216531) (lf 63228026216531)) (node (lf 16443662547) (lf 108858027065412) (lf 16443662547) (lf 16443662547))) (node (node (lf 900799099506311300) (lf 3449251) (lf 1044946171204288554) (lf 900799099506311300)) (node (lf 16443154581) (lf 136352327729216) (lf 16443154581) (lf 16443154581)) (node (lf 9224371956933029675210) (lf 9150548944137946316878) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905641238713) (lf 14966161496) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12013723795) (lf 16107724912) (lf 1098987168514752580) (lf 12013723795)) (node (lf 16980123805) (lf 7896107269240841109532) (lf 16980123805) (lf 16980123805)) (node (lf 1892547) (lf 122607492284428) (lf 1892547) (lf 1892547)) (node (lf 9445859000902036996286) (lf 828737104132898824) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 221199) (lf 1080987066810892384) (lf 221199) (lf 221199)) (node (lf 57729259986953) (lf 123151745384488) (lf 57729259986953) (lf 57729259986953)) (node (lf 1117024664621465800) (lf 945860936248999974) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3490079) (lf 120952453627916) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1335431) (lf 3391835) (lf 1098969576328478758) (lf 1335431)) (node (lf 11142328850567594852366) (lf 13825065000) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16443482261) (lf 9150666030031676768320) (lf 16443482261) (lf 16443482261)) (node (lf 139104933028083) (lf 14966161476) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 15944059559941) (lf 3539327) (lf 97862441009202) (lf 15944059559941)) (node (lf 9076653869361651925158) (lf 16912449612) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12839492374438441861196) (lf 122609640030271) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 16980599027) (lf 134155384815724) (lf 16980599027) (lf 16980599027))) (node (node (lf 12147990677) (lf 105557613084712) (lf 1099005860212703300) (lf 12147990677)) (node (lf 1441187619047669792) (lf 8855364982673246896156) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 7852564549) (lf 122610311200780) (lf 7852564549) (lf 7852564549)) (node (lf 17249018081) (lf 9002902895471056437256) (lf 17249018081) (lf 17249018081))) (node (node (lf 1564823) (lf 123154966773776) (lf 1564823) (lf 1564823)) (node (lf 99740291179273090748661770) (lf 864786791067549742) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129722662989) (lf 6375899178) (lf 62129722662989) (lf 62129722662989)) (node (lf 3408175) (lf 1098993765584617484) (lf 3408175) (lf 3408175)))) (node (node (node (lf 172037) (lf 3195235) (lf 990883183661187110) (lf 172037)) (node (lf 63225610018867) (lf 136351119769646) (lf 63225610018867) (lf 63225610018867)) (node (lf 135804116066455) (lf 8265105225299742343240) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986896983) (lf 108858899685446) (lf 7986896983) (lf 7986896983))) (node (node (lf 9731956875) (lf 1008895936393117712) (lf 1098976173398786098) (lf 9731956875)) (node (lf 94300641436780481776877608) (lf 136355548954736) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 778331) (lf 1004403881100640264) (lf 778331) (lf 778331)) (node (lf 14020102025499227553884) (lf 666607516205088776) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 3959644179) (lf 1008906383028650038) (lf 1044956066809086040) (lf 3959644179)) (node (lf 1728707) (lf 927837185984806952) (lf 1728707) (lf 1728707)) (node (lf 15638257863) (lf 81370236354580) (lf 15638257863) (lf 15638257863)) (node (lf 3408135) (lf 891794094777597964) (lf 3408135) (lf 3408135))) (node (node (lf 15101075617) (lf 7379562399781945344016) (lf 15101075617) (lf 15101075617)) (node (lf 51132458688525) (lf 864790089602433076) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175194287) (lf 97862910771250) (lf 16175194287) (lf 16175194287)) (node (lf 3440955) (lf 801722100888190996) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11208302727) (lf 3408241) (lf 1098976173398310954) (lf 11208302727)) (node (lf 3557187605) (lf 117659958689846) (lf 3557187605) (lf 3557187605)) (node (lf 1794139) (lf 1008923970718318668) (lf 1794139) (lf 1794139)) (node (lf 66528306077785) (lf 115455096979538) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1187977) (lf 12886237248) (lf 909828287046959160) (lf 1187977)) (node (lf 12550824091) (lf 7600869292068403839004) (lf 12550824091) (lf 12550824091)) (node (lf 843877) (lf 1004423672310235144) (lf 843877) (lf 843877)) (node (lf 974959) (lf 74771354435592) (lf 974959) (lf 974959))) (node (node (lf 85837127537679366701088780) (lf 1116998271643877440) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 118211393167559) (lf 1008908577555300392) (lf 118211393167559) (lf 118211393167559)) (node (lf 66527500509225) (lf 81371108990996) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490065) (lf 891810587452260364) (lf 3490065) (lf 3490065))) (node (node (lf 56628003266567) (lf 1116971880478769168) (lf 56628003266567) (lf 56628003266567)) (node (lf 16040714383) (lf 837769591349788726) (lf 16040714383) (lf 16040714383)) (node (lf 16175194345) (lf 122607895085112) (lf 16175194345) (lf 16175194345)) (node (lf 3293509) (lf 7305739396888977145876) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 155655) (lf 3195219) (lf 1098959680724205588) (lf 155655)) (node (lf 57728185999369) (lf 117658213859356) (lf 57728185999369) (lf 57728185999369)) (node (lf 12470404365078690807826) (lf 1116998268757835840) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16846315731) (lf 115461539381316) (lf 16846315731) (lf 16846315731))) (node (node (lf 109960827576452) (lf 3375485) (lf 127550328864810) (lf 109960827576452)) (node (lf 65424633258023) (lf 117661166649416) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956382669815962) (lf 8265123247394833252438) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153058410315284664) (lf 1044956066809110620) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14161436819) (lf 16912449603) (lf 1044946171204288580) (lf 14161436819)) (node (lf 2072733) (lf 9150485866255372320796) (lf 2072733) (lf 2072733)) (node (lf 1925283) (lf 6375899148) (lf 1925283) (lf 1925283)) (node (lf 8658067553) (lf 9002839845076273135624) (lf 8658067553) (lf 8658067553))) (node (node (lf 778255) (lf 85771570872336) (lf 778255) (lf 778255)) (node (lf 57730333745161) (lf 1008919572671741992) (lf 57730333745161) (lf 57730333745161)) (node (lf 8255283307) (lf 990896932522786854) (lf 8255283307) (lf 8255283307)) (node (lf 3227941) (lf 909835981346619404) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597579) (lf 3178845) (lf 8560090982201348735014) (lf 1597579)) (node (lf 1071961176664227982) (lf 16107044904) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16376283284) (lf 963880277192048712) (lf 16376283284) (lf 16376283284)) (node (lf 139104933028069) (lf 909835982755938374) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9887797112474236461066) (lf 13087408144) (lf 1098976173398458418) (lf 9887797112474236461066)) (node (lf 1515577) (lf 138552290541646) (lf 1515577) (lf 1515577)) (node (lf 139103322218715) (lf 74773166129160) (lf 139103322218715) (lf 139103322218715)) (node (lf 16846315707) (lf 828737101985054728) (lf 16846315707) (lf 16846315707))) (node (node (lf 3691175955) (lf 138546787147816) (lf 1044943972181147718) (lf 3691175955)) (node (lf 1581241) (lf 8265123215508996046876) (lf 1581241) (lf 1581241)) (node (lf 16376463589) (lf 7248535564) (lf 16376463589) (lf 16376463589)) (node (lf 9482761497348356702400) (lf 1044909887320686600) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 8191210140627507527822) (lf 7084252365015470014480) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 120410416439435) (lf 9298023799943902789678) (lf 120410416439435) (lf 120410416439435)) (node (lf 13429788193594314408012) (lf 122609103093802) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3277107) (lf 1044956066809085964) (lf 3277107) (lf 3277107)))) (node (node (node (lf 9933226117) (lf 3178857) (lf 8560181054193896308774) (lf 9933226117)) (node (lf 11289920813158069854226) (lf 109963242962996) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 1108007568553853078) (lf 8855419050058031251528) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712130775) (lf 945866978798223434) (lf 16712130775) (lf 16712130775))) (node (node (lf 13892706443) (lf 10940022812) (lf 101160975892536) (lf 13892706443)) (node (lf 105565532897460) (lf 810733698323644444) (lf 105565532897460) (lf 105565532897460)) (node (lf 1827035) (lf 891817738707189768) (lf 1827035) (lf 1827035)) (node (lf 17249050869) (lf 747672307753074696) (lf 17249050869) (lf 17249050869))) (node (node (lf 10537361555) (lf 1135007172595253302) (lf 134148204101720) (lf 10537361555)) (node (lf 11953940559313576148996) (lf 837768490630152232) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577781959) (lf 909808494965243924) (lf 16577781959) (lf 16577781959)) (node (lf 3227913) (lf 1098959680723648524) (lf 3227913) (lf 3227913))) (node (node (lf 3557105669) (lf 8855301925681393827856) (lf 3557105669) (lf 3557105669)) (node (lf 59928551661581) (lf 8855337974269622157364) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911023) (lf 1004413779524010034) (lf 16040911023) (lf 16040911023)) (node (lf 3350935) (lf 945837291111530516) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208417415) (lf 3506545) (lf 945857082320945194) (lf 11208417415)) (node (lf 7852204085) (lf 136351656640566) (lf 7852204085) (lf 7852204085)) (node (lf 104576584825608357357961242) (lf 1008926169741606988) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66527500640313) (lf 1044950569250971730) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1812111379) (lf 13423370312) (lf 101162318233656) (lf 1812111379)) (node (lf 1126004372998078618) (lf 9297969746852769595420) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 942183) (lf 74774039224328) (lf 942183) (lf 942183)) (node (lf 2105591) (lf 1098953083654062088) (lf 2105591) (lf 2105591))) (node (node (lf 121506572230805) (lf 1080973872671359048) (lf 121506572230805) (lf 121506572230805)) (node (lf 118211393151111) (lf 1008911876090232872) (lf 118211393151111) (lf 118211393151111)) (node (lf 108807751456828358694338600) (lf 105014500868134) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3195157) (lf 891813885987192844) (lf 3195157) (lf 3195157))) (node (node (lf 100617059360903) (lf 8855364976076177129488) (lf 100617059360903) (lf 100617059360903)) (node (lf 13893181585) (lf 1008906378532192310) (lf 13893181585) (lf 13893181585)) (node (lf 17248952553) (lf 101160975851576) (lf 17248952553) (lf 17248952553)) (node (lf 3260743) (lf 8560117993903508357140) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 9518817189505810874372) (lf 3342675) (lf 9003056024455457079316) (lf 9518817189505810874372)) (node (lf 1342104577880973322) (lf 138548935098396) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 16309215443) (lf 9298086860234290741312) (lf 16309215443) (lf 16309215443)) (node (lf 2007157) (lf 14965997636) (lf 2007157) (lf 2007157))) (node (node (lf 2885787659) (lf 3473789) (lf 828760193877082162) (lf 2885787659)) (node (lf 101717107957911) (lf 136352864600136) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332555816989) (lf 9150593986731289870426) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056315) (lf 1099000919389798492) (lf 2056315) (lf 2056315))) (node (node (lf 29139004465157) (lf 864780749122306076) (lf 115455969345604) (lf 29139004465157)) (node (lf 516155) (lf 981870486714155036) (lf 516155) (lf 516155)) (node (lf 1876069) (lf 111057050353676) (lf 1876069) (lf 1876069)) (node (lf 8658034753) (lf 990866690986770440) (lf 8658034753) (lf 8658034753))) (node (node (lf 1319055) (lf 100065222246416) (lf 1319055) (lf 1319055)) (node (lf 15638012041) (lf 1117015860944044072) (lf 15638012041) (lf 15638012041)) (node (lf 8255266891) (lf 122606687453222) (lf 8255266891) (lf 8255266891)) (node (lf 3162407) (lf 1098987168514752524) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1089541) (lf 3375457) (lf 7305739406784581795878) (lf 1089541)) (node (lf 12953444497) (lf 100067235512366) (lf 12953444497) (lf 12953444497)) (node (lf 65426915254343) (lf 1117002666804346952) (lf 65426915254343) (lf 65426915254343)) (node (lf 16980549861) (lf 108858027212870) (lf 16980549861) (lf 16980549861))) (node (node (lf 1140973579) (lf 810737552788455440) (lf 9002902918560800620594) (lf 1140973579)) (node (lf 35737953558569) (lf 136353804124246) (lf 35737953558569) (lf 35737953558569)) (node (lf 139103053766813) (lf 860278797419986952) (lf 139103053766813) (lf 139103053766813)) (node (lf 9298289549712696230074) (lf 74772696367112) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14429642899) (lf 819754099167117364) (lf 9003056051943247773766) (lf 14429642899)) (node (lf 12953526433) (lf 9150593952646429409308) (lf 12953526433) (lf 12953526433)) (node (lf 7047274567) (lf 134155384815628) (lf 7047274567) (lf 7047274567)) (node (lf 3219847) (lf 990866692060708872) (lf 3219847) (lf 3219847))) (node (node (lf 6509830173) (lf 810727101253877776) (lf 6509830173) (lf 6509830173)) (node (lf 981897982089117834) (lf 9298059828740921819182) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584211051) (lf 122610311200810) (lf 7584211051) (lf 7584211051)) (node (lf 3359031) (lf 747678904822841364) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4764803079) (lf 3178861) (lf 9003001991155533185062) (lf 4764803079)) (node (lf 6863008549520194945170) (lf 119858847760436) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 66526426882121) (lf 9298167929425630068808) (lf 66526426882121) (lf 66526426882121)) (node (lf 16577781975) (lf 990902975072010314) (lf 16577781975) (lf 16577781975))) (node (node (lf 1187857) (lf 11678277678) (lf 1098979471933341752) (lf 1187857)) (node (lf 136352328261814) (lf 927827290380107804) (lf 136352328261814) (lf 136352328261814)) (node (lf 12987084341976450695256) (lf 909801897895477256) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 1056891) (lf 7305658325498614562824) (lf 1056891) (lf 1056891))) (node (node (lf 14698111123) (lf 900825483422752832) (lf 14698111123) (lf 14698111123)) (node (lf 56630687948871) (lf 927840484519739432) (lf 56630687948871) (lf 56630687948871)) (node (lf 1908841) (lf 105013293285396) (lf 1908841) (lf 1908841)) (node (lf 3178765) (lf 990883183660941324) (lf 3178765) (lf 3178765))) (node (node (lf 160535408869380) (lf 7896107262643771342864) (lf 160535408869380) (lf 160535408869380)) (node (lf 43435743043599) (lf 1008905279020564532) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129856946281) (lf 990889780932476978) (lf 62129856946281) (lf 62129856946281)) (node (lf 3473729) (lf 801722102096216084) (lf 3473729) (lf 3473729)))) (node (node (node (lf 22541129293831) (lf 3195253) (lf 101162317971498) (lf 22541129293831)) (node (lf 101716973740181) (lf 12482871354) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510733439131) (lf 1080987063388209228) (lf 121510733439131) (lf 121510733439131)) (node (lf 113643491687329514818043960) (lf 1098993770618060882) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 3422773267) (lf 13825761358) (lf 9003002001051137835064) (lf 3422773267)) (node (lf 16980074677) (lf 864776895462899740) (lf 16980074677) (lf 16980074677)) (node (lf 13060808272824844976194) (lf 1099000913752653832) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 2056439) (lf 801715506368626696) (lf 2056439) (lf 2056439))) (node (node (lf 14832378013) (lf 1008919577168183374) (lf 14832378013) (lf 14832378013)) (node (lf 8486466154191170060422) (lf 109956263641128) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803301) (lf 860288695038050342) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326229) (lf 990893079265738764) (lf 3326229) (lf 3326229))) (node (node (lf 1035923583015338118) (lf 8855419019271705673744) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15101141137) (lf 900825483691229248) (lf 15101141137) (lf 15101141137)) (node (lf 7852679251) (lf 1044940129259290680) (lf 7852679251) (lf 7852679251)) (node (lf 3244363) (lf 909808493555908628) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1335429) (lf 3277145) (lf 91264028852262) (lf 1335429)) (node (lf 10994736881380318601226) (lf 12482723880) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 8929206034056095482002) (lf 9298140903429819285568) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727597867061) (lf 127550328922180) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13624270987) (lf 3383707) (lf 9002839868166017318962) (lf 13624270987)) (node (lf 100617327796375) (lf 14630469708) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057741) (lf 9298276029010826690656) (lf 68725987057741) (lf 68725987057741)) (node (lf 8389615675) (lf 1099005865245966440) (lf 8389615675) (lf 8389615675))) (node (node (lf 1243022086335799300) (lf 981891931620196380) (lf 134148203937860) (lf 1243022086335799300)) (node (lf 1564859) (lf 1134992876326453276) (lf 1564859) (lf 1564859)) (node (lf 860261) (lf 12818513932) (lf 860261) (lf 860261)) (node (lf 17249050873) (lf 7748524298456525225992) (lf 17249050873) (lf 17249050873))) (node (node (lf 1269903) (lf 9664299024) (lf 1269903) (lf 1269903)) (node (lf 58829979639883) (lf 810743595539005486) (lf 58829979639883) (lf 58829979639883)) (node (lf 137454927306954) (lf 101159298072618) (lf 137454927306954) (lf 137454927306954)) (node (lf 3260715) (lf 1044946171204288524) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4630585349) (lf 3490145) (lf 9002839861568947552294) (lf 4630585349)) (node (lf 1974417) (lf 113261375242286) (lf 1974417) (lf 1974417)) (node (lf 103367511432038939215052822) (lf 8855365006862502707272) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2023543) (lf 1044943978019749958) (lf 2023543) (lf 2023543))) (node (node (lf 5301723147) (lf 89619861962768) (lf 1098976173398622258) (lf 5301723147)) (node (lf 66524816023605) (lf 138553095848026) (lf 66524816023605) (lf 66524816023605)) (node (lf 16980353181) (lf 860285394489851912) (lf 16980353181) (lf 16980353181)) (node (lf 68727329366109) (lf 1098953083653816328) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 963870385950048390) (lf 864791194952532022) (lf 111057922883658) (lf 963870385950048390)) (node (lf 614467) (lf 837765192095219752) (lf 614467) (lf 614467)) (node (lf 7986798631) (lf 1004400583371014164) (lf 7986798631) (lf 7986798631)) (node (lf 3293443) (lf 747678904554258444) (lf 3293443) (lf 3293443))) (node (node (lf 10805813393) (lf 927820693310341136) (lf 10805813393) (lf 10805813393)) (node (lf 51132458688581) (lf 8855446057362144362542) (lf 51132458688581) (lf 51132458688581)) (node (lf 7449731119) (lf 134155384815658) (lf 7449731119) (lf 7449731119)) (node (lf 3522871) (lf 7748380189865518874644) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4765048839) (lf 3309933) (lf 828760191729549354) (lf 4765048839)) (node (lf 8929061901273685835922) (lf 138550545711156) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1549304248956297302) (lf 1008919572671742028) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 2039929) (lf 111057922941002) (lf 2039929) (lf 2039929))) (node (node (lf 1224996691971784716) (lf 12215148598) (lf 891813888537444408) (lf 1224996691971784716)) (node (lf 67623924949035) (lf 8264925057125391384604) (lf 67623924949035) (lf 67623924949035)) (node (lf 17248821469) (lf 1004418174752014344) (lf 17248821469) (lf 17248821469)) (node (lf 1007735) (lf 747672312182259720) (lf 1007735) (lf 1007735))) (node (node (lf 1286173) (lf 1008911880586788928) (lf 1286173) (lf 1286173)) (node (lf 98530627489893313900199942) (lf 100060658843688) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454227497) (lf 1004423673115541524) (lf 62129454227497) (lf 62129454227497)) (node (lf 3326221) (lf 101158828195852) (lf 3326221) (lf 3326221))) (node (node (lf 30239724216359) (lf 963849490866470928) (lf 30239724216359) (lf 30239724216359)) (node (lf 13893198023) (lf 8265069185507607035956) (lf 13893198023) (lf 13893198023)) (node (lf 1657386792662171752) (lf 122607492759602) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3178821) (lf 8560090972305744085012) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9740205138888510980100) (lf 3252619) (lf 127550328700970) (lf 9740205138888510980100)) (node (lf 134702322573461) (lf 117660629778496) (lf 134702322573461) (lf 134702322573461)) (node (lf 138003407855819) (lf 1135039055815114828) (lf 138003407855819) (lf 138003407855819)) (node (lf 136905775554745) (lf 127558314950744) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10134659219) (lf 14631329882) (lf 909835981346619460) (lf 10134659219)) (node (lf 1581237) (lf 8855301932278463594524) (lf 1581237) (lf 1581237)) (node (lf 1876163) (lf 105014500835340) (lf 1876163) (lf 1876163)) (node (lf 2023663) (lf 828737102790721544) (lf 2023663) (lf 2023663))) (node (node (lf 270359) (lf 1008923977362178134) (lf 270359) (lf 270359)) (node (lf 57729259987013) (lf 1080973869248479272) (lf 57729259987013) (lf 57729259987013)) (node (lf 9150666052579048063176) (lf 122606687125542) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3522845) (lf 108856349327372) (lf 3522845) (lf 3522845))) (node (node (lf 2751782921) (lf 9298167898639304491024) (lf 2751782921) (lf 2751782921)) (node (lf 131955221397648) (lf 8855337980866691924032) (lf 131955221397648) (lf 131955221397648)) (node (lf 7718199347) (lf 1098979471933300792) (lf 7718199347) (lf 7718199347)) (node (lf 3391821) (lf 81371108769812) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 90117) (lf 3490127) (lf 8117477200926966628372) (lf 90117)) (node (lf 3825541129) (lf 105563585773596) (lf 3825541129) (lf 3825541129)) (node (lf 50033618214931) (lf 981890277923455040) (lf 50033618214931) (lf 50033618214931)) (node (lf 16443662515) (lf 122608834625604) (lf 16443662515) (lf 16443662515))) (node (node (lf 900799099506311300) (lf 3539321) (lf 111057922768938) (lf 900799099506311300)) (node (lf 1098979476296319124) (lf 138551351017536) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8191345281055680184474) (lf 8265123242996786741326) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141303956185273) (lf 134153237332056) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14161207443) (lf 16644333688) (lf 945866977925742660) (lf 14161207443)) (node (lf 1482909) (lf 8043681221830785957916) (lf 1482909) (lf 1482909)) (node (lf 1892515) (lf 105015708942348) (lf 1892515) (lf 1892515)) (node (lf 2105473) (lf 8117396129536604045320) (lf 2105473) (lf 2105473))) (node (node (lf 778267) (lf 1117015863829921888) (lf 778267) (lf 778267)) (node (lf 57730333745221) (lf 131948912148520) (lf 57730333745221) (lf 57730333745221)) (node (lf 1117024664621449416) (lf 1004418176765280294) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3522847) (lf 127550328700940) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1597575) (lf 3473755) (lf 6789203551122010554406) (lf 1597575)) (node (lf 11142328850567594819598) (lf 14362001448) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16376365266) (lf 9298239982621621616704) (lf 16376365266) (lf 16376365266)) (node (lf 16712114419) (lf 134153237332036) (lf 16712114419) (lf 16712114419))) (node (node (lf 42333143965709) (lf 131952334995523) (lf 990889780730953778) (lf 42333143965709)) (node (lf 9076653869361651925142) (lf 117661569302606) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12839366271999406604316) (lf 14965997631) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 16980599019) (lf 666607512983797768) (lf 16980599019) (lf 16980599019))) (node (node (lf 12147925125) (lf 109955995164712) (lf 134148204101700) (lf 12147925125)) (node (lf 1441222253865320504) (lf 9298086840443081441308) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 958565) (lf 127556167467020) (lf 958565) (lf 958565)) (node (lf 17249018049) (lf 909801897425715208) (lf 17249018049) (lf 17249018049))) (node (node (lf 1826967) (lf 131951059927056) (lf 1826967) (lf 1826967)) (node (lf 99740291233316286277107722) (lf 7600923345159537033262) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 68727060930637) (lf 14965833770) (lf 68727060930637) (lf 68727060930637)) (node (lf 3506479) (lf 127550328864780) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4630683653) (lf 3228003) (lf 1044926379994939430) (lf 4630683653)) (node (lf 32439150206995) (lf 138550143057966) (lf 32439150206995) (lf 32439150206995)) (node (lf 1108007568553951430) (lf 8855401035659521736776) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7986667575) (lf 122608834936902) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731956871) (lf 1080953530431176720) (lf 891813885987291192) (lf 9731956871)) (node (lf 136901614297269) (lf 138554572243056) (lf 136901614297269) (lf 136901614297269)) (node (lf 778327) (lf 105012487815176) (lf 778327) (lf 778327)) (node (lf 14020102025498824900700) (lf 8559955857719852957704) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 6107127827) (lf 1080963977066709046) (lf 120953527566424) (lf 6107127827)) (node (lf 11953940561512800755778) (lf 1008901980485435432) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 15638257831) (lf 122605479165972) (lf 15638257831) (lf 15638257831)) (node (lf 3457287) (lf 909808493555515404) (lf 3457287) (lf 3457287))) (node (node (lf 1008911880453062800) (lf 864770298393133072) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 59928551710733) (lf 900818886621462580) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943823) (lf 122607492431922) (lf 16040943823) (lf 16040943823)) (node (lf 3473723) (lf 828743699055067156) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13355786375) (lf 3441009) (lf 101159633616938) (lf 13355786375)) (node (lf 7852171315) (lf 119858981978166) (lf 7852171315) (lf 7852171315)) (node (lf 51133398278219) (lf 1080981565829988428) (lf 51133398278219) (lf 51133398278219)) (node (lf 66528306077753) (lf 122609640079442) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1319057) (lf 12885450816) (lf 945857084065988664) (lf 1319057)) (node (lf 16845856947) (lf 8043591149838238384156) (lf 16845856947) (lf 16845856947)) (node (lf 876645) (lf 1044940126038065160) (lf 876645) (lf 876645)) (node (lf 909407) (lf 909801896485928968) (lf 909407) (lf 909407))) (node (node (lf 10478164982626875818004) (lf 1135012670153392192) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 127008023060679) (lf 900825483422728232) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807751488355205487820872) (lf 122605479493652) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3522833) (lf 97863783038988) (lf 3522833) (lf 3522833))) (node (node (lf 10847144912193109426215) (lf 1134986279256686608) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 8781650092016033906830) (lf 864791189114060854) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194345) (lf 1004411580903374904) (lf 16175194345) (lf 16175194345)) (node (lf 3342661) (lf 7453313349478921994260) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 548871) (lf 3227987) (lf 8560280123490093989908) (lf 548871)) (node (lf 10920940896786378440712) (lf 119857237147676) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 12470512451469747699730) (lf 1135012667535753280) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16846315699) (lf 115455096930372) (lf 16846315699) (lf 16846315699))) (node (node (lf 1138699) (lf 3391869) (lf 828760192534904882) (lf 1138699)) (node (lf 93696104730989123407855654) (lf 119860189937736) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810525) (lf 8855446079352376918102) (lf 1810525) (lf 1810525)) (node (lf 1121531563521933496) (lf 1044957723861254236) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 7748434236364146507923) (lf 16913031292) (lf 111057922768964) (lf 7748434236364146507923)) (node (lf 1135012671697354908) (lf 9298059818845317169180) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 1990851) (lf 14965833740) (lf 1990851) (lf 1990851)) (node (lf 8658067521) (lf 891787497708224520) (lf 8658067521) (lf 8658067521))) (node (node (lf 86441664369572614215221262) (lf 9664004112) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15638012103) (lf 1008926169741606952) (lf 15638012103) (lf 15638012103)) (node (lf 7315742795) (lf 1004423674323501094) (lf 7315742795) (lf 7315742795)) (node (lf 3260709) (lf 990900775847247884) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1335443) (lf 3244381) (lf 801732000385220646) (lf 1335443)) (node (lf 1581231) (lf 16643981352) (lf 1581231) (lf 1581231)) (node (lf 16376365204) (lf 981894675969966152) (lf 16376365204) (lf 16376365204)) (node (lf 16980582645) (lf 1004413780866187334) (lf 16980582645) (lf 16980582645))) (node (node (lf 9887797112474035109892) (lf 734172510832263184) (lf 7453376416366379712562) (lf 9887797112474035109892)) (node (lf 35737953558581) (lf 119861129461846) (lf 35737953558581) (lf 35737953558581)) (node (lf 123709890977949) (lf 122604673400840) (lf 123709890977949) (lf 123709890977949)) (node (lf 16846250203) (lf 74771354189832) (lf 16846250203) (lf 16846250203))) (node (node (lf 5838659591) (lf 138551552344104) (lf 108858899628102) (lf 5838659591)) (node (lf 17248559289) (lf 8855419025868775440412) (lf 17248559289) (lf 17248559289)) (node (lf 1892455) (lf 14966161420) (lf 1892455) (lf 1892455)) (node (lf 3162371) (lf 74774039166984) (lf 3162371) (lf 3162371))) (node (node (lf 1318945) (lf 702640711807500304) (lf 1318945) (lf 1318945)) (node (lf 129206509461643) (lf 7600959373956556062766) (lf 129206509461643) (lf 129206509461643)) (node (lf 13429788191944845590604) (lf 12818513962) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3375413) (lf 120953527566348) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1105927) (lf 3211625) (lf 1044926379995103270) (lf 1105927)) (node (lf 11289920815357227327506) (lf 12080218164) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 9076798001593970114710) (lf 9298140907827865796680) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130743) (lf 1004418179181199434) (lf 16712130743) (lf 16712130743))) (node (node (lf 11745222791) (lf 13087506460) (lf 990893079265837112) (lf 11745222791)) (node (lf 1116998273120780468) (lf 864776894657396764) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1827031) (lf 891787499385962504) (lf 1827031) (lf 1827031)) (node (lf 17249050845) (lf 6567788562548890320904) (lf 17249050845) (lf 17249050845))) (node (node (lf 10537361547) (lf 927843788759089210) (lf 1044956067077619804) (lf 10537361547)) (node (lf 11953940561512599404548) (lf 864790088797028392) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16577781927) (lf 1004413777510744084) (lf 16577781927) (lf 16577781927)) (node (lf 3260681) (lf 801731996492808204) (lf 3260681) (lf 3260681))) (node (node (lf 6778429481) (lf 9150449830861283524624) (lf 6778429481) (lf 6778429481)) (node (lf 59929625468941) (lf 9298059832039456702516) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040714415) (lf 1004418177570586674) (lf 16040714415) (lf 16040714415)) (node (lf 3375425) (lf 1044916484390076436) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13355901063) (lf 3539313) (lf 101160975794218) (lf 13355901063)) (node (lf 7852171285) (lf 138550679928886) (lf 7852171285) (lf 7852171285)) (node (lf 104576584825608357357895706) (lf 1080983764853276748) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 113643749955258445950943320) (lf 1044957723190165586) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 3422724115) (lf 1335372) (lf 1098979471933505592) (lf 3422724115)) (node (lf 1581243) (lf 7084369465202851627036) (lf 1581243) (lf 1581243)) (node (lf 843843) (lf 122604674187272) (lf 843843) (lf 843843)) (node (lf 2105583) (lf 6789203534629336137736) (lf 2105583) (lf 2105583))) (node (node (lf 14832345243) (lf 1117002669690388552) (lf 14832345243) (lf 14832345243)) (node (lf 8486466157489772093634) (lf 1080969471201902632) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136905372803303) (lf 122606686912550) (lf 136905372803303) (lf 136905372803303)) (node (lf 3227925) (lf 909828284765110284) (lf 3227925) (lf 3227925))) (node (node (lf 127005875364007) (lf 9298086833846011674640) (lf 127005875364007) (lf 127005875364007)) (node (lf 16175079631) (lf 1116992771199696950) (lf 16175079631) (lf 16175079631)) (node (lf 1974505) (lf 105015709204536) (lf 1974505) (lf 1974505)) (node (lf 3293511) (lf 828743702544842772) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1106053) (lf 3424599) (lf 1098959680724369428) (lf 1106053)) (node (lf 1342130966965370923) (lf 11677319208) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 14430134419) (lf 8265105220901695832128) (lf 14430134419) (lf 14430134419)) (node (lf 68727597867123) (lf 120952655151172) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5033271307) (lf 3506557) (lf 8117396152626348228658) (lf 5033271307)) (node (lf 135802102669491) (lf 138551887888456) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718605901) (lf 9298167939321234718810) (lf 68725718605901) (lf 68725718605901)) (node (lf 8389615731) (lf 127556167499880) (lf 8389615731) (lf 8389615731))) (node (node (lf 1243008891726479364) (lf 900809546141335580) (lf 1098993765584617540) (lf 1243008891726479364)) (node (lf 516151) (lf 1008892084881031196) (lf 516151) (lf 516151)) (node (lf 7315726437) (lf 115461539381260) (lf 7315726437) (lf 7315726437)) (node (lf 8657969249) (lf 1044909887320522760) (lf 8657969249) (lf 8657969249))) (node (node (lf 1564833) (lf 102264245534736) (lf 1564833) (lf 1564833)) (node (lf 127556839325832) (lf 1135030259721961512) (lf 127556839325832) (lf 127556839325832)) (node (lf 7181262891) (lf 1098983323579875366) (lf 7181262891) (lf 7181262891)) (node (lf 3326247) (lf 945866977925742604) (lf 3326247) (lf 3326247)))) (node (node (node (lf 872488965) (lf 3408225) (lf 828753596807315494) (lf 872488965)) (node (lf 16174669969) (lf 105564793733166) (lf 16174669969) (lf 16174669969)) (node (lf 48934106488855) (lf 1135017065582264392) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980549813) (lf 122608834773062) (lf 16980549813) (lf 16980549813))) (node (node (lf 1140973575) (lf 819744752043212816) (lf 8560199075189475590194) (lf 1140973575)) (node (lf 66524816023607) (lf 138552827412566) (lf 66524816023607) (lf 66524816023607)) (node (lf 16980386013) (lf 1004393985495842824) (lf 16980386013) (lf 16980386013)) (node (lf 2072701) (lf 990866690986311688) (lf 2072701) (lf 2072701))) (node (node (lf 12282159239) (lf 864790095440904244) (lf 945866979670638666) (lf 12282159239)) (node (lf 1597507) (lf 9298167905236374257692) (lf 1597507) (lf 1597507)) (node (lf 7047274535) (lf 860278798225293332) (lf 7047274535) (lf 7047274535)) (node (lf 3227907) (lf 1044909887589253128) (lf 3227907) (lf 3227907))) (node (node (lf 4362346513) (lf 864770297587630096) (lf 4362346513) (lf 4362346513)) (node (lf 1053955576127045770) (lf 1008901980485681198) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584211047) (lf 127556167467050) (lf 7584211047) (lf 7584211047)) (node (lf 3408183) (lf 6567788569145960087572) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4764852231) (lf 3195245) (lf 1044926380263669798) (lf 4764852231)) (node (lf 8929061901273753084066) (lf 123157382692916) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 66526963769417) (lf 9298239987019668127816) (lf 66526963769417) (lf 66526963769417)) (node (lf 16577781943) (lf 1004423676739420234) (lf 16577781943) (lf 16577781943))) (node (node (lf 9346855575561) (lf 13087653934) (lf 7453376419664914595896) (lf 9346855575561)) (node (lf 136352328261812) (lf 1008892084880736284) (lf 136352328261812) (lf 136352328261812)) (node (lf 106390194929471084095537184) (lf 1004413776705437704) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1056887) (lf 747672310840082440) (lf 1056887) (lf 1056887))) (node (node (lf 14698111115) (lf 105564055633984) (lf 14698111115) (lf 14698111115)) (node (lf 47834057990151) (lf 1008905279020367912) (lf 47834057990151) (lf 47834057990151)) (node (lf 66528037642343) (lf 81370236518420) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195149) (lf 1044926379994693644) (lf 3195149) (lf 3195149))) (node (node (lf 1315106070263562244) (lf 8043681215233716191248) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 12322848423038629232654) (lf 1080962874132234292) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 70926084186217) (lf 1004423675128807474) (lf 70926084186217) (lf 70926084186217)) (node (lf 3506497) (lf 7305712375291212873748) (lf 3506497) (lf 3506497)))) (node (node (node (lf 22541129293829) (lf 3277173) (lf 1098979471933243434) (lf 22541129293829)) (node (lf 134702591025331) (lf 109964048269376) (lf 134702591025331) (lf 134702591025331)) (node (lf 138003542139083) (lf 1117015860944044108) (lf 138003542139083) (lf 138003542139083)) (node (lf 113643749955258445145505848) (lf 1099000918718709842) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 5570256915) (lf 13826023502) (lf 1044936275868319800) (lf 5570256915)) (node (lf 1532061) (lf 7600923335263932383260) (lf 1532061) (lf 1532061)) (node (lf 1892581) (lf 105013292728332) (lf 1892581) (lf 1892581)) (node (lf 2056431) (lf 8560090965708674318344) (lf 2056431) (lf 2056431))) (node (node (lf 14832345237) (lf 1080977171206242382) (lf 14832345237) (lf 14832345237)) (node (lf 8486466157489704943750) (lf 927851479636181032) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789388489) (lf 1004403883113906214) (lf 132506789388489) (lf 132506789388489)) (node (lf 3391773) (lf 1044936275599491084) (lf 3391773) (lf 3391773))) (node (node (lf 1035927981061849222) (lf 9150566924451595370512) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16175079569) (lf 7600959383852160712768) (lf 16175079569) (lf 16175079569)) (node (lf 7852679219) (lf 1044957721445335096) (lf 7852679219) (lf 7852679219)) (node (lf 3260747) (lf 945837291111743508) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1597573) (lf 3293529) (lf 909818389160345638) (lf 1597573)) (node (lf 1433647) (lf 12885426216) (lf 1433647) (lf 1433647)) (node (lf 16443482323) (lf 8855446067257749012544) (lf 16443482323) (lf 16443482323)) (node (lf 13724936103172250681444) (lf 127558314950724) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13624369291) (lf 3441023) (lf 891810587452407858) (lf 13624369291)) (node (lf 135801968418983) (lf 15033172044) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555702301) (lf 9298276037806919712880) (lf 53332555702301) (lf 53332555702301)) (node (lf 8255332443) (lf 1099005860212703327) (lf 8255332443) (lf 8255332443))) (node (node (lf 10537312403) (lf 1008892084880957468) (lf 1044956066809086020) (lf 10537312403)) (node (lf 1564855) (lf 7896134290838605381660) (lf 1564855) (lf 1564855)) (node (lf 7852630117) (lf 6376062988) (lf 7852630117) (lf 7852630117)) (node (lf 17249050865) (lf 891787498916200456) (lf 17249050865) (lf 17249050865))) (node (node (lf 1564827) (lf 113259361976336) (lf 1564827) (lf 1564827)) (node (lf 50033081278475) (lf 7600869301964008489006) (lf 50033081278475) (lf 50033081278475)) (node (lf 68727060930667) (lf 105015708942378) (lf 68727060930667) (lf 68727060930667)) (node (lf 3309867) (lf 111057922768908) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1409392645) (lf 3514795) (lf 909818389160558630) (lf 1409392645)) (node (lf 131954281660560) (lf 117659421818926) (lf 131954281660560) (lf 131954281660560)) (node (lf 135804116164807) (lf 9150512912042392404040) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147507) (lf 1044943972181205062) (lf 8121147507) (lf 8121147507))) (node (node (lf 3154239495) (lf 927831143100301328) (lf 8560280139982768406578) (lf 3154239495)) (node (lf 66524279119913) (lf 131956428636256) (lf 66524279119913) (lf 66524279119913)) (node (lf 1135030266232520860) (lf 1004400582565707784) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 114852675792889672658419804) (lf 666607514460258312) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1269787) (lf 900819991971561526) (lf 990902975944425546) (lf 1269787)) (node (lf 680003) (lf 864786790262095912) (lf 680003) (lf 680003)) (node (lf 6912794663) (lf 828743699524943892) (lf 6912794663) (lf 6912794663)) (node (lf 3318163) (lf 801722100888010764) (lf 3318163) (lf 3318163))) (node (node (lf 12953329821) (lf 1008885487810969616) (lf 12953329821) (lf 12953329821)) (node (lf 59928551710789) (lf 9298167915131978907694) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175194347) (lf 1004403883919212594) (lf 16175194347) (lf 16175194347)) (node (lf 3277113) (lf 8560036929110215540756) (lf 3277113) (lf 3277113)))) (node (node (node (lf 79187223900077411688054791) (lf 3342701) (lf 97861098684458) (lf 79187223900077411688054791)) (node (lf 1482805) (lf 105565330604086) (lf 1482805) (lf 1482805)) (node (lf 1549304248486510664) (lf 1117005965339246668) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 66528440393833) (lf 122609103372362) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1224996691971784712) (lf 13087719478) (lf 7748542339243313807416) (lf 1224996691971784712)) (node (lf 11585104751532957909034) (lf 6715425576528734748700) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101304993) (lf 122604674023432) (lf 15101304993) (lf 15101304993)) (node (lf 1007727) (lf 9002758780282980319240) (lf 1007727) (lf 1007727))) (node (node (lf 15944730714125) (lf 1008911876090257472) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217785703672605851654) (lf 864793387331960872) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642313) (lf 1044940126843371540) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375377) (lf 111055640805388) (lf 3375377) (lf 3375377))) (node (node (lf 25841275035655) (lf 981863889644388368) (lf 25841275035655) (lf 25841275035655)) (node (lf 16040714443) (lf 8855364995867386429492) (lf 16040714443) (lf 16040714443)) (node (lf 1657395039200723052) (lf 1099000916571226162) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3195205) (lf 801722104780570644) (lf 3195205) (lf 3195205)))) (node (node (node (lf 79791760605864921497911300) (lf 3375481) (lf 909835981346619434) (lf 79791760605864921497911300)) (node (lf 12416622741) (lf 119859653066816) (lf 12416622741) (lf 12416622741)) (node (lf 120410684874907) (lf 1135043453861691468) (lf 120410684874907) (lf 120410684874907)) (node (lf 136905775456441) (lf 7248478271) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10403094675) (lf 15033720928) (lf 108857557303364) (lf 10403094675)) (node (lf 12953493661) (lf 9150449837458353291292) (lf 12953493661) (lf 12953493661)) (node (lf 1876131) (lf 91265840758796) (lf 1876131) (lf 1876131)) (node (lf 2023647) (lf 7305739390291907379208) (lf 2023647) (lf 2023647))) (node (node (lf 270351) (lf 1008926176385433690) (lf 270351) (lf 270351)) (node (lf 40136939708425) (lf 1117002666804314152) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117024664621465828) (lf 891817740720455718) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3359007) (lf 111055641018380) (lf 3359007) (lf 3359007))) (node (node (lf 7046766631) (lf 10469310492) (lf 7046766631) (lf 7046766631)) (node (lf 131956429406352) (lf 9150485886046581620800) (lf 131956429406352) (lf 131956429406352)) (node (lf 111830139851395719213236274) (lf 1098979471933562936) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3359055) (lf 1098959680724041748) (lf 3359055) (lf 3359055)))))) (node (node (node (node (node (lf 155653) (lf 3539279) (lf 8560199058696801173524) (lf 155653)) (node (lf 7046897705) (lf 109961632350236) (lf 7046897705) (lf 7046897705)) (node (lf 63227757748243) (lf 1008911876090331200) (lf 63227757748243) (lf 63227757748243)) (node (lf 16577880275) (lf 111057050353732) (lf 16577880275) (lf 16577880275))) (node (node (lf 109960357789828) (lf 3187075) (lf 1098989367538040874) (lf 109960357789828)) (node (lf 1499191) (lf 13422395464) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675162) (lf 8855419053356566134862) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153058410315284712) (lf 134148203995224) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12013756563) (lf 16644595832) (lf 111056580591684) (lf 12013756563)) (node (lf 2072757) (lf 8265042150715703230492) (lf 2072757) (lf 2072757)) (node (lf 1990891) (lf 122607894986764) (lf 1990891) (lf 1990891)) (node (lf 8658067577) (lf 8560117987306438590472) (lf 8658067577) (lf 8658067577))) (node (node (lf 188431) (lf 1117024659922944112) (lf 188431) (lf 188431)) (node (lf 48933166948361) (lf 136347495530536) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925227) (lf 105014501244966) (lf 1925227) (lf 1925227)) (node (lf 3178789) (lf 7248314380) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1204363) (lf 3490139) (lf 801731997700866086) (lf 1204363)) (node (lf 11745419407) (lf 14630469672) (lf 11745419407) (lf 11745419407)) (node (lf 14765670548) (lf 9298276011418640646208) (lf 14765670548) (lf 14765670548)) (node (lf 16980549875) (lf 134148203995204) (lf 16980549875) (lf 16980549875))) (node (node (lf 9887580933094851559428) (lf 138549404860483) (lf 1044932977064706098) (lf 9887580933094851559428)) (node (lf 9076653869361651826838) (lf 123159127523406) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12839492372788972978204) (lf 12818571352) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 16980599003) (lf 747672307484426248) (lf 16980599003) (lf 16980599003))) (node (node (lf 810733704834072708) (lf 13086851112) (lf 909835983628353606) (lf 810733704834072708)) (node (lf 11806492703664705568800) (lf 8043744272225569259548) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 827461) (lf 127550328922124) (lf 827461) (lf 827461)) (node (lf 17248952545) (lf 8560199052099731406856) (lf 17248952545) (lf 17248952545))) (node (node (lf 1564815) (lf 136349106503696) (lf 1564815) (lf 1564815)) (node (lf 99740291233317385788735498) (lf 8855301942174068244526) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13429788193594314408036) (lf 108864469516330) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3522863) (lf 7248478220) (lf 3522863) (lf 3522863)))) (node (node (node (lf 565253) (lf 3309923) (lf 91266713419814) (lf 565253)) (node (lf 63225878454323) (lf 100067638165556) (lf 63225878454323) (lf 63225878454323)) (node (lf 999917328870719638) (lf 9150548940839411433544) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16712130803) (lf 1098987168514957382) (lf 16712130803) (lf 16712130803))) (node (node (lf 13892722831) (lf 1116982327450206224) (lf 909828284765208632) (lf 13892722831)) (node (lf 136902151184567) (lf 138555109113976) (lf 136902151184567) (lf 136902151184567)) (node (lf 778319) (lf 74773166587912) (lf 778319) (lf 778319)) (node (lf 16980599029) (lf 666607518889443336) (lf 16980599029) (lf 16980599029))) (node (node (lf 3959644171) (lf 1116992774085738550) (lf 127550597431384) (lf 3959644171)) (node (lf 11953832472922519257092) (lf 1135002771930857512) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16040911047) (lf 891794096455729172) (lf 16040911047) (lf 16040911047)) (node (lf 3178761) (lf 945837291111350284) (lf 3178761) (lf 3178761))) (node (node (lf 1368227) (lf 7600923328666862616592) (lf 1368227) (lf 1368227)) (node (lf 59929625468997) (lf 8043681235024925491252) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040943791) (lf 891817741525762098) (lf 16040943791) (lf 16040943791)) (node (lf 3506491) (lf 891794094777778196) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11208351879) (lf 3457393) (lf 891813885987192874) (lf 11208351879)) (node (lf 64324987412501) (lf 123157516910646) (lf 64324987412501) (lf 64324987412501)) (node (lf 67626072694859) (lf 1117010363385823308) (lf 67626072694859) (lf 67626072694859)) (node (lf 66528305946681) (lf 990907373118521426) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1204243) (lf 13087801408) (lf 990893079266000952) (lf 1204243)) (node (lf 16845856923) (lf 8264952078723155656732) (lf 16845856923) (lf 16845856923)) (node (lf 942181) (lf 1044909887320743944) (lf 942181) (lf 942181)) (node (lf 115457138689183988937637950) (lf 74772696612872) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10478164982626875817996) (lf 109962102145096) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 118210990497927) (lf 105558217064488) (lf 118210990497927) (lf 118210990497927)) (node (lf 108807751488355205487820840) (lf 1098983322371915796) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3424531) (lf 1098976173398310924) (lf 3424531) (lf 3424531))) (node (node (lf 10847144907794660253702) (lf 7896134284241535614992) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 15101190345) (lf 9298023804341949300790) (lf 15101190345) (lf 15101190345)) (node (lf 1974511) (lf 1004413779926663224) (lf 1974511) (lf 1974511)) (node (lf 3162439) (lf 828743701202665492) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 155659) (lf 3277139) (lf 990873289130475540) (lf 155659)) (node (lf 32438747488267) (lf 123155772080156) (lf 32438747488267) (lf 32438747488267)) (node (lf 12470512453668770955282) (lf 8855365002464456196160) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16309182643) (lf 122609640030276) (lf 16309182643) (lf 16309182643))) (node (node (lf 1006739467) (lf 3416479) (lf 7305739413381651562546) (lf 1006739467)) (node (lf 93696104730989123407855638) (lf 123158724870216) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555817037) (lf 9298167937122211463254) (lf 53332555817037) (lf 53332555817037)) (node (lf 1153058410315186360) (lf 120953527591004) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1220629) (lf 85766403588124) (lf 1098989367538040900) (lf 1220629)) (node (lf 1564735) (lf 927827290380402716) (lf 1564735) (lf 1564735)) (node (lf 1990819) (lf 108858027065356) (lf 1990819) (lf 1990819)) (node (lf 8658034801) (lf 909801896486141960) (lf 8658034801) (lf 8658034801))) (node (node (lf 1319067) (lf 95667175669776) (lf 1319067) (lf 1319067)) (node (lf 13490512009) (lf 1135026961187029032) (lf 13490512009) (lf 13490512009)) (node (lf 7315742763) (lf 1044940128051331110) (lf 7315742763) (lf 7315742763)) (node (lf 3309861) (lf 1044943972181000204) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597587) (lf 3277149) (lf 9002812839971183280166) (lf 1597587)) (node (lf 1433745) (lf 16912449576) (lf 1433745) (lf 1433745)) (node (lf 1761367) (lf 1008916274136842312) (lf 1761367) (lf 1761367)) (node (lf 16712114405) (lf 945864779774967878) (lf 16712114405) (lf 16712114405))) (node (node (lf 9887797112474236461060) (lf 107212047712272) (lf 7748524321546269409330) (lf 9887797112474236461060)) (node (lf 31339772813353) (lf 123159664394326) (lf 31339772813353) (lf 31339772813353)) (node (lf 16980353243) (lf 666607518017028104) (lf 16980353243) (lf 16980353243)) (node (lf 16846250171) (lf 891787497707765768) (lf 16846250171) (lf 16846250171))) (node (node (lf 5838921751) (lf 107214061273134) (lf 1098987168514900038) (lf 5838921751)) (node (lf 1581217) (lf 9298140883638609985564) (lf 1581217) (lf 1581217)) (node (lf 7449944167) (lf 134153237331980) (lf 7449944167) (lf 7449944167)) (node (lf 3187075) (lf 1098953083654438920) (lf 3187075) (lf 3187075))) (node (node (lf 2214830097) (lf 9150287701274697891856) (lf 2214830097) (lf 2214830097)) (node (lf 129207314768011) (lf 8265042160611307880494) (lf 129207314768011) (lf 129207314768011)) (node (lf 13429788193594314358860) (lf 14965997610) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3391797) (lf 127550597431308) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1543577607) (lf 3309929) (lf 91266713583654) (lf 1543577607)) (node (lf 102816619585683) (lf 113261777895476) (lf 102816619585683) (lf 102816619585683)) (node (lf 53332287348809) (lf 8855446071655795523656) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577880279) (lf 111057050468426) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892968591) (lf 1335336) (lf 1044936275599589432) (lf 13892968591)) (node (lf 1116998273120780468) (lf 900805692213231644) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1827023) (lf 1004411577682149384) (lf 1827023) (lf 1827023)) (node (lf 16980549853) (lf 6789149491433807593480) (lf 16980549853) (lf 16980549853))) (node (node (lf 14698127515) (lf 1116999922454822970) (lf 1099005860212736104) (lf 14698127515)) (node (lf 1630279) (lf 900818886352863272) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 945837291984273428) (lf 15503777959) (lf 15503777959)) (node (lf 3293449) (lf 828753594659684364) (lf 3293449) (lf 3293449))) (node (node (lf 160532187643908) (lf 9298023783451228373008) (lf 160532187643908) (lf 160532187643908)) (node (lf 12249124504285601153036) (lf 927840484519936052) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 8855513644349823500462) (lf 105015306551346) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3408193) (lf 1098959680723828756) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13356032135) (lf 3539315) (lf 990893079265738794) (lf 13356032135)) (node (lf 11363716797751741530132) (lf 105565599039546) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 121510733439179) (lf 1117012562409111628) (lf 121510733439179) (lf 121510733439179)) (node (lf 113643749955258445950943288) (lf 115455969452114) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5570207763) (lf 622659) (lf 8560280143281303289912) (lf 5570207763)) (node (lf 12953542813) (lf 7084387479601361141788) (lf 12953542813) (lf 12953542813)) (node (lf 942187) (lf 1098983321566609416) (lf 942187) (lf 942187)) (node (lf 2105567) (lf 801715505026449416) (lf 2105567) (lf 2105567))) (node (node (lf 10805813397) (lf 136350381572172) (lf 10805813397) (lf 10805813397)) (node (lf 7896134315035445444742) (lf 1116998268757737512) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132506789404873) (lf 860285396503117862) (lf 132506789404873) (lf 132506789404873)) (node (lf 3277077) (lf 945857082320945164) (lf 3277077) (lf 3277077))) (node (node (lf 819750800901554310) (lf 8265105194513416765456) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15101190289) (lf 1008908577555447866) (lf 15101190289) (lf 15101190289)) (node (lf 2105585) (lf 122607895248952) (lf 2105585) (lf 2105585)) (node (lf 3342663) (lf 9002839851673342902292) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1138821) (lf 3178841) (lf 801731996492840998) (lf 1138821)) (node (lf 1342130966160039946) (lf 12080021544) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 16309248211) (lf 8855419045659984740416) (lf 16309248211) (lf 16309248211)) (node (lf 68727329415221) (lf 122610311200836) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 2885902347) (lf 3539325) (lf 8560118010396182773810) (lf 2885902347)) (node (lf 101717107859607) (lf 13825065036) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398229021) (lf 9150666047623862812768) (lf 51133398229021) (lf 51133398229021)) (node (lf 8389615723) (lf 127550597431391) (lf 8389615723) (lf 8389615723))) (node (node (lf 1243022085866012676) (lf 927831143905607708) (lf 127550328864836) (lf 1243022085866012676)) (node (lf 516143) (lf 1080949679992700956) (lf 516143) (lf 516143)) (node (lf 7852597349) (lf 115455096930316) (lf 7852597349) (lf 7852597349)) (node (lf 8657969217) (lf 74774039003144) (lf 8657969217) (lf 8657969217))) (node (node (lf 1826977) (lf 105562780467216) (lf 1826977) (lf 1826977)) (node (lf 1663051) (lf 6715425586424339398702) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 1098969576328912934) (lf 16040943819) (lf 16040943819)) (node (lf 3424553) (lf 111056580591628) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1409359877) (lf 3440993) (lf 8560118003799113007142) (lf 1409359877)) (node (lf 1581201) (lf 109962840309806) (lf 1581201) (lf 1581201)) (node (lf 47834326425623) (lf 7896134315027861192776) (lf 47834326425623) (lf 47834326425623)) (node (lf 16443547829) (lf 990900776048754758) (lf 16443547829) (lf 16443547829))) (node (node (lf 3154255887) (lf 837759150552727568) (lf 9002920932959310135346) (lf 3154255887)) (node (lf 66524279136297) (lf 123159932829786) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101304989) (lf 105012487602184) (lf 15101304989) (lf 15101304989)) (node (lf 68727732019293) (lf 1044909887320064008) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14429642887) (lf 1135006073083625524) (lf 9002956974950468698186) (lf 14429642887)) (node (lf 565315) (lf 9298275991627431346204) (lf 565315) (lf 565315)) (node (lf 7449927751) (lf 1004393986301149204) (lf 7449927751) (lf 7449927751)) (node (lf 3260675) (lf 9003056017858387312648) (lf 3260675) (lf 3260675))) (node (node (lf 6509830161) (lf 900799095143464976) (lf 6509830161) (lf 6509830161)) (node (lf 1053962173196812426) (lf 1116988373153185838) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584211023) (lf 127558314950698) (lf 7584211023) (lf 7584211023)) (node (lf 3424567) (lf 6789149498030877360148) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2617434119) (lf 3244397) (lf 9003056034351061729318) (lf 2617434119)) (node (lf 8929043885775664726162) (lf 131953475846196) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12691900407449987498056) (lf 963883575726948428) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16577650871) (lf 1044946171204460618) (lf 16577650871) (lf 16577650871))) (node (node (lf 18143082815497) (lf 12080930868) (lf 891813887195267128) (lf 18143082815497)) (node (lf 1531963) (lf 1134992876326158364) (lf 1531963) (lf 1531963)) (node (lf 12987084341976450695200) (lf 945860934235734024) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056879) (lf 8117315064743311228936) (lf 1056879) (lf 1056879))) (node (node (lf 14698373275) (lf 927847087293972544) (lf 14698373275) (lf 14698373275)) (node (lf 56630687883271) (lf 1080962874132037672) (lf 56630687883271) (lf 56630687883271)) (node (lf 62129454243881) (lf 122605479329812) (lf 62129454243881) (lf 62129454243881)) (node (lf 3244301) (lf 91266713174028) (lf 3244301) (lf 3244301))) (node (node (lf 160535408967684) (lf 8265042144118633463824) (lf 160535408967684) (lf 160535408967684)) (node (lf 12322920488879339945998) (lf 1135006070465986612) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13577380161132323242088) (lf 1044940128856637490) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3522881) (lf 7748434233061047418900) (lf 3522881) (lf 3522881)))) (node (node (node (lf 40134926016521) (lf 3309941) (lf 108856349327402) (lf 40134926016521)) (node (lf 12148170901) (lf 12885524544) (lf 12148170901) (lf 12148170901)) (node (lf 121510733373595) (lf 1135030259721961548) (lf 121510733373595) (lf 121510733373595)) (node (lf 113643749955257345633878072) (lf 120952655151192) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 5570453523) (lf 14362632278) (lf 9003056044246666379320) (lf 5570453523)) (node (lf 2072763) (lf 8043645193033766928412) (lf 2072763) (lf 2072763)) (node (lf 1925349) (lf 81370235961356) (lf 1925349) (lf 1925349)) (node (lf 2056415) (lf 801715507710803976) (lf 2056415) (lf 2056415))) (node (node (lf 990879889489084564) (lf 1135020366734786638) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1646665) (lf 981894675969933352) (lf 1646665) (lf 1646665)) (node (lf 136904835899593) (lf 105014501081126) (lf 136904835899593) (lf 136904835899593)) (node (lf 3473693) (lf 101162317971468) (lf 3473693) (lf 3473693))) (node (node (lf 8486322024707295297670) (lf 9298140877041540218896) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131956429406408) (lf 8043681241621995257920) (lf 131956429406408) (lf 131956429406408)) (node (lf 7986896947) (lf 105015709368376) (lf 7986896947) (lf 7986896947)) (node (lf 3293515) (lf 990873288056537108) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1138823) (lf 3342681) (lf 990883183660974118) (lf 1138823)) (node (lf 25841409253391) (lf 13422362664) (lf 25841409253391) (lf 25841409253391)) (node (lf 14832787605) (lf 9150593972437638709312) (lf 14832787605) (lf 14832787605)) (node (lf 13724918087124272316468) (lf 12818677828) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 111061010333835) (lf 3473791) (lf 909824986230325298) (lf 111061010333835)) (node (lf 135801968320663) (lf 16107044940) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725987057693) (lf 122605479125012) (lf 68725987057693) (lf 68725987057693)) (node (lf 8255332411) (lf 1099005867393450088) (lf 8255332411) (lf 8255332411))) (node (node (lf 12147925139) (lf 1080953531236483100) (lf 120953527566404) (lf 12147925139)) (node (lf 1564847) (lf 8043708243428550230044) (lf 1564847) (lf 1564847)) (node (lf 7315693637) (lf 14965997580) (lf 7315693637) (lf 7315693637)) (node (lf 17249050849) (lf 8560181037701221892104) (lf 17249050849) (lf 17249050849))) (node (node (lf 1826971) (lf 117657408552976) (lf 1826971) (lf 1826971)) (node (lf 99740291233317385855918146) (lf 9297969756748374245422) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 62129722712141) (lf 122607894986794) (lf 62129722712141) (lf 62129722712141)) (node (lf 3326251) (lf 1098989367538040844) (lf 3326251) (lf 3326251)))) (node (node (node (lf 106501) (lf 3539297) (lf 945847186716393510) (lf 106501)) (node (lf 1466419) (lf 123156980039726) (lf 1466419) (lf 1466419)) (node (lf 118211661586583) (lf 9298086864632337252424) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147479) (lf 1044957722384859206) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301723143) (lf 963859940119330832) (lf 9003001997752602951730) (lf 5301723143)) (node (lf 66524816023593) (lf 136354475212896) (lf 66524816023593) (lf 66524816023593)) (node (lf 1826911) (lf 828737102455177224) (lf 1826911) (lf 1826911)) (node (lf 14020102025499227619436) (lf 6567707497755597504520) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 3959660571) (lf 100066497495094) (lf 1044946171472969802) (lf 3959660571)) (node (lf 1630403) (lf 900815587817930792) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 1004403881905946644) (lf 16040927463) (lf 16040927463)) (node (lf 3326211) (lf 828743699054886924) (lf 3326211) (lf 3326211))) (node (node (lf 15100813469) (lf 7600869285471334072336) (lf 15100813469) (lf 15100813469)) (node (lf 42336231399437) (lf 6863008549512073887796) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194343) (lf 97861098790962) (lf 16175194343) (lf 16175194343)) (node (lf 3359035) (lf 747678909252026388) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9597689991) (lf 3285391) (lf 909824986230177834) (lf 9597689991)) (node (lf 3825639475) (lf 109963377180726) (lf 3825639475) (lf 3825639475)) (node (lf 12691900407449987498056) (lf 1135020364117164108) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 66528440295513) (lf 1098989367538212938) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1224996691971768328) (lf 12483584058) (lf 909828285704781880) (lf 1224996691971768328)) (node (lf 11585104751532957909018) (lf 7379508363183486566428) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 17248821409) (lf 990896930509520904) (lf 17248821409) (lf 17248821409)) (node (lf 1007711) (lf 801715503818424328) (lf 1007711) (lf 1007711))) (node (node (lf 18143888187405) (lf 1080969474624847936) (lf 18143888187405) (lf 18143888187405)) (node (lf 98531217821732469624815622) (lf 900822184887795752) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642281) (lf 1044916484390510612) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408145) (lf 828760191729549324) (lf 3408145) (lf 3408145))) (node (node (lf 56628003282983) (lf 1008885487811264528) (lf 56628003282983) (lf 56628003282983)) (node (lf 13893197967) (lf 9298167918430513791028) (lf 13893197967) (lf 13893197967)) (node (lf 1657395039200723048) (lf 105015709040696) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3227973) (lf 9002812830075578630164) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9740205152082650513412) (lf 3408249) (lf 1098987168514752554) (lf 9740205152082650513412)) (node (lf 16443187381) (lf 123158187999296) (lf 16443187381) (lf 16443187381)) (node (lf 138003407855771) (lf 8043744299713359953998) (lf 138003407855771) (lf 138003407855771)) (node (lf 141303956283625) (lf 12818677848) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12013707411) (lf 15033983072) (lf 1044943972181000260) (lf 12013707411)) (node (lf 1581213) (lf 9298023790048298139676) (lf 1581213) (lf 1581213)) (node (lf 1925351) (lf 122606686879756) (lf 1925351) (lf 1925351)) (node (lf 2023615) (lf 7453313342881852227592) (lf 2023615) (lf 2023615))) (node (node (lf 778273) (lf 1080983768276009050) (lf 778273) (lf 778273)) (node (lf 57730333745223) (lf 1135017065582231592) (lf 57730333745223) (lf 57730333745223)) (node (lf 1080992019110461640) (lf 1004411579695415334) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3408159) (lf 115454224400396) (lf 3408159) (lf 3408159))) (node (node (lf 31338833174537) (lf 95667980976156) (lf 31338833174537) (lf 31338833174537)) (node (lf 131956429357200) (lf 9298059838636526469184) (lf 131956429357200) (lf 131956429357200)) (node (lf 16577896691) (lf 1099000916973879352) (lf 16577896691) (lf 16577896691)) (node (lf 3408207) (lf 7453376399873705295892) (lf 3408207) (lf 3408207)))))) (node (node (node (node (node (lf 90119) (lf 3162451) (lf 909808495837659156) (lf 90119)) (node (lf 7046766601) (lf 10469605404) (lf 7046766601) (lf 7046766601)) (node (lf 12470512453668972421186) (lf 1080969471202000960) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577880243) (lf 122609103093828) (lf 16577880243) (lf 16577880243))) (node (node (lf 109960827576454) (lf 3219847) (lf 1098993765584617514) (lf 109960827576454)) (node (lf 31339772796967) (lf 113263120072776) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029609626) (lf 9298140911126400680014) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445854497302812360888) (lf 134155384815704) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14161240211) (lf 16912769148) (lf 990902974870536260) (lf 14161240211)) (node (lf 16980025501) (lf 8855337961075482624028) (lf 16980025501) (lf 16980025501)) (node (lf 1925315) (lf 12818350092) (lf 1925315) (lf 1925315)) (node (lf 8658067569) (lf 828737105475076104) (lf 8658067569) (lf 8658067569))) (node (node (lf 778263) (lf 1135039058432458864) (lf 778263) (lf 778263)) (node (lf 57729259970569) (lf 138546787221544) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449976939) (lf 122606687289382) (lf 7449976939) (lf 7449976939)) (node (lf 3195173) (lf 134148203773964) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335435) (lf 3539291) (lf 8117369124431514189862) (lf 1335435)) (node (lf 16040452263) (lf 15033172008) (lf 16040452263) (lf 16040452263)) (node (lf 134155184259220) (lf 927851479636213832) (lf 134155184259220) (lf 134155184259220)) (node (lf 16443662517) (lf 134155384815684) (lf 16443662517) (lf 16443662517))) (node (node (lf 9887797105876965343236) (lf 10939924496) (lf 97863783186482) (lf 9887797105876965343236)) (node (lf 9076653868811560468630) (lf 136353267253326) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305051) (lf 134155384815679) (lf 15101305051) (lf 15101305051)) (node (lf 16846315739) (lf 801715503818178568) (lf 16846315739) (lf 16846315739))) (node (node (lf 1237015) (lf 131952334995496) (lf 9002920943954426413126) (lf 1237015)) (node (lf 1441222253865320480) (lf 8265105201110486532124) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16443580645) (lf 127558314950668) (lf 16443580645) (lf 16443580645)) (node (lf 17248821441) (lf 909801898767892488) (lf 17248821441) (lf 17248821441))) (node (node (lf 1826959) (lf 138548129792016) (lf 1826959) (lf 1826959)) (node (lf 129207314800843) (lf 9150449847353957941294) (lf 129207314800843) (lf 129207314800843)) (node (lf 13429734148749317144652) (lf 122608834625578) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3162419) (lf 134148203937804) (lf 3162419) (lf 3162419)))) (node (node (node (lf 10000343173) (lf 3342691) (lf 1098969576328691750) (lf 10000343173)) (node (lf 63225878470707) (lf 105565196386356) (lf 63225878470707) (lf 63225878470707)) (node (lf 1108007568553951382) (lf 8265123239698251857992) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712130791) (lf 1099000917913403462) (lf 16712130791) (lf 16712130791))) (node (node (lf 11745222795) (lf 1134996725959720976) (lf 945857082321043512) (lf 11745222795)) (node (lf 136902151184565) (lf 783712100156768284) (lf 136902151184565) (lf 136902151184565)) (node (lf 1843423) (lf 122604673859592) (lf 1843423) (lf 1843423)) (node (lf 16980599005) (lf 9002677715489687502856) (lf 16980599005) (lf 16980599005))) (node (node (lf 6107389979) (lf 1116999922186387510) (lf 1099005860212703320) (lf 6107389979)) (node (lf 97926681079912863791333380) (lf 819754091852234792) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911015) (lf 1004411578487455764) (lf 16040911015) (lf 16040911015)) (node (lf 3211529) (lf 81371108376588) (lf 3211529) (lf 3211529))) (node (node (lf 1466531) (lf 8043645186436697161744) (lf 1466531) (lf 1466531)) (node (lf 51132458639373) (lf 8265042163909842763828) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040911055) (lf 1004411580500721714) (lf 16040911055) (lf 16040911055)) (node (lf 3522875) (lf 909808493555695636) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13355835527) (lf 3482023) (lf 909828284765110314) (lf 13355835527)) (node (lf 3825639445) (lf 131953610063926) (lf 3825639445) (lf 3825639445)) (node (lf 104575551798932480008470554) (lf 1135024762163740748) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 70926621024345) (lf 1004423677276291154) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 1543675923) (lf 13423108168) (lf 1044936275599753272) (lf 1543675923)) (node (lf 138001260109979) (lf 8855247889082935050268) (lf 138001260109979) (lf 138001260109979)) (node (lf 876647) (lf 105012488142856) (lf 876647) (lf 876647)) (node (lf 2105595) (lf 1044909887320309768) (lf 2105595) (lf 2105595))) (node (node (lf 10537361557) (lf 1008916278633300040) (lf 10537361557) (lf 10537361557)) (node (lf 127008023109831) (lf 963875879145439272) (lf 127008023109831) (lf 127008023109831)) (node (lf 108807456308923179341512744) (lf 1099000914557960212) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3178773) (lf 101159633616908) (lf 3178773) (lf 3178773))) (node (node (lf 10847144912192706764806) (lf 8265069165716397735952) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 16174932169) (lf 8265042165009354391606) (lf 16174932169) (lf 16174932169)) (node (lf 17248952553) (lf 1004418177973239864) (lf 17248952553) (lf 17248952553)) (node (lf 3211591) (lf 8117396136133673811988) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548883) (lf 3293523) (lf 9003001981259928535060) (lf 548883)) (node (lf 58827831894059) (lf 136349911810076) (lf 58827831894059) (lf 58827831894059)) (node (lf 14698602707) (lf 9150512907644345892928) (lf 14698602707) (lf 14698602707)) (node (lf 9224480056519836713138) (lf 6376063044) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1812045835) (lf 3441021) (lf 7748461271151486107698) (lf 1812045835)) (node (lf 101717107957927) (lf 131954818023496) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057755) (lf 8855446081551400173658) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153058410180968632) (lf 122610311331932) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 29139004465171) (lf 819744752848519196) (lf 1044950569250865220) (lf 29139004465171)) (node (lf 532543) (lf 963856087936237596) (lf 532543) (lf 532543)) (node (lf 8929278100447367282850) (lf 122608834625548) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658034785) (lf 74772696825864) (lf 8658034785) (lf 8658034785))) (node (node (lf 1319063) (lf 98965710602256) (lf 1319063) (lf 1319063)) (node (lf 128106595147913) (lf 1080987063388209192) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449960523) (lf 105014501408806) (lf 7449960523) (lf 7449960523)) (node (lf 3326245) (lf 108858899480588) (lf 3326245) (lf 3326245)))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 828753595465138214) (lf 7158066364012550996100)) (node (lf 1974447) (lf 98967723868206) (lf 1974447) (lf 1974447)) (node (lf 48934106587207) (lf 1080973869248512072) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712114357) (lf 1004418178912763974) (lf 16712114357) (lf 16712114357))) (node (node (lf 1171471) (lf 878297594512916496) (lf 891810588660383794) (lf 1171471)) (node (lf 66524279136309) (lf 131955757547606) (lf 66524279136309) (lf 66524279136309)) (node (lf 14832853149) (lf 1004384089891045384) (lf 14832853149) (lf 14832853149)) (node (lf 16846119099) (lf 909801896485683208) (lf 16846119099) (lf 16846119099))) (node (node (lf 12282159251) (lf 927848737299611694) (lf 1044943972449714246) (lf 12282159251)) (node (lf 2105537) (lf 8855446047466539712540) (lf 2105537) (lf 2105537)) (node (lf 7986815079) (lf 134148203995148) (lf 7986815079) (lf 7986815079)) (node (lf 3195139) (lf 8560280116893024223240) (lf 3195139) (lf 3195139))) (node (node (lf 4362346525) (lf 783705503087001616) (lf 4362346525) (lf 4362346525)) (node (lf 1053962173398212802) (lf 8855337970971087274030) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1957999) (lf 120952655151146) (lf 1957999) (lf 1957999)) (node (lf 3424565) (lf 134148204101644) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2617319431) (lf 3342697) (lf 8560280133385698639910) (lf 2617319431)) (node (lf 133603213631667) (lf 117659824472116) (lf 133603213631667) (lf 133603213631667)) (node (lf 66526963769431) (lf 9150593976835685220424) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577880247) (lf 122609103208522) (lf 16577880247) (lf 16577880247))) (node (node (lf 7600842263877932630150) (lf 1597480) (lf 101162318069816) (lf 7600842263877932630150)) (node (lf 136351858475188) (lf 85767007567900) (lf 136351858475188) (lf 136351858475188)) (node (lf 1843297) (lf 909832137216704520) (lf 1843297) (lf 1843297)) (node (lf 1153060609606975708) (lf 747672309497905160) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12550627475) (lf 900825489529700416) (lf 12550627475) (lf 12550627475)) (node (lf 47834058006599) (lf 98961147199528) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076870068535266164902) (lf 1004418175557320724) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326217) (lf 91264028819468) (lf 3326217) (lf 3326217))) (node (node (lf 160535408967720) (lf 900799095412162576) (lf 160535408967720) (lf 160535408967720)) (node (lf 1695823) (lf 981883680853688372) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 122607492595762) (lf 1974385) (lf 1974385)) (node (lf 3440961) (lf 6789203541226405904404) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1122313) (lf 3178869) (lf 1044936275599491114) (lf 1122313)) (node (lf 12416622771) (lf 109963645616186) (lf 12416622771) (lf 12416622771)) (node (lf 138003542139091) (lf 1135026961187029068) (lf 138003542139091) (lf 138003542139091)) (node (lf 113643749955258445950812216) (lf 122609640243282) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 3422740499) (lf 1597516) (lf 990893080339775544) (lf 3422740499)) (node (lf 1532085) (lf 7379562406379015110684) (lf 1532085) (lf 1532085)) (node (lf 942147) (lf 1098953083654496264) (lf 942147) (lf 942147)) (node (lf 2105535) (lf 7305712368694143107080) (lf 2105535) (lf 2105535))) (node (node (lf 121506840682645) (lf 981897979403911246) (lf 121506840682645) (lf 121506840682645)) (node (lf 8486430125394151096454) (lf 1135012667535654952) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835915977) (lf 1004400584578973734) (lf 136904835915977) (lf 136904835915977)) (node (lf 3293461) (lf 101160975794188) (lf 3293461) (lf 3293461))) (node (node (lf 1035927981531652258) (lf 8265123208911926280208) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 16175079625) (lf 8265123232001670463546) (lf 16175079625) (lf 16175079625)) (node (lf 1990771) (lf 1004423675531460664) (lf 1990771) (lf 1990771)) (node (lf 3162443) (lf 891794094777991188) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1204357) (lf 3211609) (lf 828753594659717158) (lf 1204357)) (node (lf 1342130966965346314) (lf 12214255656) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 14698569875) (lf 9150566950839874437184) (lf 14698569875) (lf 14698569875)) (node (lf 68727597867109) (lf 127556167467076) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5033517067) (lf 3359103) (lf 828760195219259442) (lf 5033517067)) (node (lf 135802102669479) (lf 14362001484) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718605853) (lf 9298240000213807661152) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389615707) (lf 127558314983528) (lf 8389615707) (lf 8389615707))) (node (node (lf 10182836931262867980292) (lf 981874339434151964) (lf 7248478276) (lf 10182836931262867980292)) (node (lf 1581247) (lf 1116978477548535836) (lf 1581247) (lf 1581247)) (node (lf 7047258181) (lf 122609640030220) (lf 7047258181) (lf 7047258181)) (node (lf 8657838145) (lf 1098953083654275080) (lf 8657838145) (lf 8657838145))) (node (node (lf 1269911) (lf 109960827043856) (lf 1269911) (lf 1269911)) (node (lf 50033081294923) (lf 7379508373079091216430) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846250187) (lf 1099000915765919782) (lf 16846250187) (lf 16846250187)) (node (lf 3162411) (lf 990902974870536204) (lf 3162411) (lf 3162411)))) (node (node (node (lf 73733) (lf 3473761) (lf 828753598149492774) (lf 73733)) (node (lf 1974465) (lf 11677564974) (lf 1974465) (lf 1974465)) (node (lf 103367511432038939215151126) (lf 8043708267617806041160) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9298276040563618513076) (lf 1004423676470984774) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5301739535) (lf 864780748316999696) (lf 9002956961756329164850) (lf 5301739535)) (node (lf 35737953542185) (lf 136354072559706) (lf 35737953542185) (lf 35737953542185)) (node (lf 139103322218653) (lf 122604673646600) (lf 139103322218653) (lf 139103322218653)) (node (lf 70926889558125) (lf 74774038544392) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14429905047) (lf 837769597188259894) (lf 1044946171204403274) (lf 14429905047)) (node (lf 581699) (lf 810743593928343592) (lf 581699) (lf 581699)) (node (lf 7986798663) (lf 122605478952980) (lf 7986798663) (lf 7986798663)) (node (lf 3285391) (lf 1098953083654602760) (lf 3285391) (lf 3285391))) (node (node (lf 6510092321) (lf 79169937801232) (lf 6510092321) (lf 6510092321)) (node (lf 8634058124478159274122) (lf 9150512897748741242926) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584210991) (lf 14966161450) (lf 7584210991) (lf 7584210991)) (node (lf 3473719) (lf 747678906567671828) (lf 3473719) (lf 3473719)))) (node (node (node (lf 4764917767) (lf 3260781) (lf 1098969576329019430) (lf 4764917767)) (node (lf 8929061900174174208146) (lf 136351522422836) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1549291054346977352) (lf 981897974504865868) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 9150697582724241866934) (lf 1044957722653294666) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1224988445433233416) (lf 13087703092) (lf 8560181064089500958776) (lf 1224988445433233416)) (node (lf 32439015923739) (lf 7084333436405832597532) (lf 32439015923739) (lf 32439015923739)) (node (lf 12987084341976450662432) (lf 945830694914506760) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1056863) (lf 8560036922513145774088) (lf 1056863) (lf 1056863))) (node (node (lf 8043618171440365453450) (lf 981890282822516800) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 98531217821735768226848834) (lf 1135006070465789992) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 66528037642341) (lf 990873288258060308) (lf 66528037642341) (lf 66528037642341)) (node (lf 3293453) (lf 1098969576328445964) (lf 3293453) (lf 3293453))) (node (node (lf 1368103) (lf 9150485859658302554128) (lf 1368103) (lf 1368103)) (node (lf 12322920488879339913230) (lf 8043708256622689763380) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13577380161132323242088) (lf 1044957721042681906) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3547567) (lf 801722103438393364) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740061023700435124228) (lf 3342709) (lf 111055641018410) (lf 9740061023700435124228)) (node (lf 16443154611) (lf 113262583201856) (lf 16443154611) (lf 16443154611)) (node (lf 138003542139035) (lf 1117024657037197388) (lf 138003542139035) (lf 138003542139035)) (node (lf 136905775554793) (lf 122610311200856) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 82814444134824463330082835) (lf 14362894422) (lf 1098979471933669432) (lf 82814444134824463330082835)) (node (lf 16980074653) (lf 8265006121918684200988) (lf 16980074653) (lf 16980074653)) (node (lf 1990885) (lf 122605478772748) (lf 1990885) (lf 1990885)) (node (lf 2056383) (lf 9002812823478508863496) (lf 2056383) (lf 2056383))) (node (node (lf 270363) (lf 981902379597906006) (lf 270363) (lf 270363)) (node (lf 48933166964805) (lf 1008916274136809512) (lf 48933166964805) (lf 48933166964805)) (node (lf 136905372803273) (lf 91265841004582) (lf 136905372803273) (lf 136905372803273)) (node (lf 3490077) (lf 1098979471933243404) (lf 3490077) (lf 3490077))) (node (node (lf 3825541159) (lf 8855446040869469945872) (lf 3825541159) (lf 3825541159)) (node (lf 123159128375440) (lf 8265042170506912530496) (lf 123159128375440) (lf 123159128375440)) (node (lf 8255332435) (lf 122607895412792) (lf 8255332435) (lf 8255332435)) (node (lf 3342667) (lf 1044916484390289428) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1204359) (lf 3359067) (lf 1044926379994726438) (lf 1204359)) (node (lf 61026049810471) (lf 622632) (lf 61026049810471) (lf 61026049810471)) (node (lf 16443400341) (lf 9298167925027583557696) (lf 16443400341) (lf 16443400341)) (node (lf 13724936101522781798452) (lf 7248535620) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 15944059559947) (lf 3506559) (lf 945853783786160178) (lf 15944059559947)) (node (lf 7010591510958326464662) (lf 16643981388) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718491165) (lf 12818571332) (lf 68725718491165) (lf 68725718491165)) (node (lf 8255135803) (lf 134148204101727) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537312389) (lf 1134996726765027356) (lf 127550597431364) (lf 10537312389)) (node (lf 1581121) (lf 8265069172313467502620) (lf 1581121) (lf 1581121)) (node (lf 893029) (lf 120952655151116) (lf 893029) (lf 893029)) (node (lf 17249018097) (lf 891787500258377736) (lf 17249018097) (lf 17249018097))) (node (node (lf 1237135) (lf 119856431841296) (lf 1237135) (lf 1237135)) (node (lf 99739700883462732043010058) (lf 7379562416274619760686) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 68727060930661) (lf 12818350122) (lf 68727060930661) (lf 68727060930661)) (node (lf 3359023) (lf 115455969345548) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630618117) (lf 3162467) (lf 91265371242534) (lf 4630618117)) (node (lf 32439284441139) (lf 131953073193006) (lf 32439284441139) (lf 32439284441139)) (node (lf 135804116164759) (lf 8043744296414825070664) (lf 135804116164759) (lf 135804116164759)) (node (lf 8121147447) (lf 108864469827654) (lf 8121147447) (lf 8121147447))) (node (node (lf 5301985295) (lf 981874338628845584) (lf 9003056040948131495986) (lf 5301985295)) (node (lf 11511056563710617616424) (lf 138553498501216) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 794719) (lf 860288693024784392) (lf 794719) (lf 794719)) (node (lf 14020102025499227619420) (lf 6789068426640514777096) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 6107144219) (lf 981891933365026870) (lf 1098989367538319434) (lf 6107144219)) (node (lf 1663171) (lf 95662612267048) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 105013293121556) (lf 16577798375) (lf 16577798375)) (node (lf 3350935) (lf 81368424022028) (lf 3350935) (lf 3350935))) (node (node (lf 15100813457) (lf 7379535378184181071888) (lf 15100813457) (lf 15100813457)) (node (lf 59929625469003) (lf 7379562419573154644020) (lf 59929625469003) (lf 59929625469003)) (node (lf 16175194319) (lf 105015306387506) (lf 16175194319) (lf 16175194319)) (node (lf 3391803) (lf 9002758786880050085908) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10134560903) (lf 3375473) (lf 1044932977064558634) (lf 10134560903)) (node (lf 31339638579221) (lf 12214435894) (lf 31339638579221) (lf 31339638579221)) (node (lf 1549304248956297288) (lf 981902372551442508) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 70926621122649) (lf 1099000918181838922) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 1187983) (lf 13087752250) (lf 8117477220718175928376) (lf 1187983)) (node (lf 11585104751532957843482) (lf 810733699934355484) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1153045214564941984) (lf 990866691188293640) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1007679) (lf 828737101985300488) (lf 1007679) (lf 1007679))) (node (node (lf 51129237020685) (lf 1080969471201927232) (lf 51129237020685) (lf 51129237020685)) (node (lf 98531217821735768159698950) (lf 102259682132008) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129453998121) (lf 1044957719029415956) (lf 62129453998121) (lf 62129453998121)) (node (lf 3457297) (lf 97861098684428) (lf 3457297) (lf 3457297))) (node (node (lf 30239724199943) (lf 1080943082922934288) (lf 30239724199943) (lf 30239724199943)) (node (lf 16040714439) (lf 9298239976024551850036) (lf 16040714439) (lf 16040714439)) (node (lf 1657395039200706664) (lf 101161445654584) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3260741) (lf 828743699860488212) (lf 3260741) (lf 3260741)))) (node (node (node (lf 79174032212100) (lf 3424633) (lf 111056580591658) (lf 79174032212100)) (node (lf 134702591025301) (lf 131954281152576) (lf 134702591025301) (lf 134702591025301)) (node (lf 138003407790235) (lf 8265105228598277226574) (lf 138003407790235) (lf 138003407790235)) (node (lf 141303956283577) (lf 7248535640) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14161191059) (lf 16107462768) (lf 108858899480644) (lf 14161191059)) (node (lf 2072769) (lf 900805692481929244) (lf 2072769) (lf 2072769)) (node (lf 1990887) (lf 97862910623756) (lf 1990887) (lf 1990887)) (node (lf 1827007) (lf 7748461248061741924360) (lf 1827007) (lf 1827007))) (node (node (lf 221207) (lf 1135026965952036954) (lf 221207) (lf 221207)) (node (lf 48933166964745) (lf 119852807847976) (lf 48933166964745) (lf 48933166964745)) (node (lf 1117020816129425608) (lf 1004413778718703654) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3473695) (lf 5906137100) (lf 3473695) (lf 3473695))) (node (node (lf 57728185999399) (lf 98966515908636) (lf 57728185999399) (lf 57728185999399)) (node (lf 1728595) (lf 927847081589702720) (lf 1728595) (lf 1728595)) (node (lf 16846332147) (lf 108864469516356) (lf 16846332147) (lf 16846332147)) (node (lf 3440975) (lf 9002902902068126203924) (lf 3440975) (lf 3440975)))))))
set_option maxRecDepth 524288 in
private def p33461 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a460218348a51f03b4932528d8a4e15ec945c4ff0c6d1e5644087948f6b22043da5287a50e1872944c61d06924a1e3f08874a50b03ac93252838a96150c343528180c201b41c940cb80da15341b940c78196031c0174349866a0d2293fc501004607c293ec4bf0e2e134a93dc4b309bd49469288a1ca4f30ac45005277835e04f40b15275836220f40b187798fae1de226bc4bf09ad49ce2de85bb0a1d49c641a887f910221fa937d26f14360acc50b526f856a0af452d526d8a8615ea935c06124d3011c03f4f9d87760f247ce52678dd21bc43675265866a010c08a92350691498e1a08428a4c3132c32883630891497e1c983d906e549762c6809109e20854423879d8f921e7292dca6914560ac454052598036008c03f5257803e01fa92ac06103e5494e2a585470e01494652e82b114e5493e29880510ad2213603e884d0e9b20bc3a65185838a150c0f7479fa30a1e7a926c0b504451cfe29c85f5051213c40f3873f108d492e38286190d7d49269218f9aa48f145c2b451298b9217142874fab885e116a7cdc091042d3e5e1c983df06e53e167c29115070243ea7c2c38706f644a27c0cf971f0a3e041dd8faa9f0b3e5c7cd83b91f0949161c3851706913e6e1df8f979f363e5c1e28f7aa48745fc3a85163a2c6295c52282b3148d490637886e70d1948fe1e083bd223948f601f834aa477025c10b434b8a3a0d2a8dbc3c90a3a163419a8091007e46da3f0c82f0fc148e6076804104d6468491bd19302291dbe417876ea46b1f8c3b8c7c90ee148ce1e283c71d6d48c627e84ff0d61459e2a69166a45f1bdc37986f103d60a9c0cf8228a45b16dc18a80b5044148ae2ed92299116223443052278e160c92912c4bf0e261352911c51f0b1a02448dd8215244345fc3c2521f8be603ac08a8249243b1e9c3b3521ba3ee1c643805219867a13342658372a42f19ec3418700a42b08a404c80cd0765484e04b82148f4f22143d35211840607e4817520f8a46147c891520d82121062146c3130519482e3a387daa29f0c3c8a7520980720d1a903c28f22cd48160a6814b07614786187871323c247a4901c7cb240322643cf4161897e13540b091ff906647f64468772a3f717748fcd1850ff547de35186a10a1d47d62ca85cc83e307140f85167838a459a8f9c59707660ebc01386a70a1d47c629386810af547be0c080d8a3db04fc23551eb8b6e17728f4c5b703b2088a8f3c6a7082a12128f2c4bf036e453c26a91e38fa620e641d8838a3c30c4c158914ea3bf1a7c0a382dca3bb0c6435685bb0e01476e26384b509bd476626483190d5e1c028ebc60d021209528eac51903a5474e29d805906b947460fc91cf83a2473603d91cb8f0e1d1e44387469fcb0e44041472d8e5a439c29390e921923f947b7468f8fb20d22345c68f0dd21a2a8e4c71b0d9d471e39d8788a38b056409251c3840e07428e0c6b9079616aa8dfc7e50fb146f61e38f6e86870cd41a1472d8e5a154429451bb807a07528dcc58b0b4d46d619a834a90ab16342d347ef868e16ac3cbc7dd0e7721e442a472da1d21cec3f790c9008a0cd4874851109f613cc0e881fb040e40cc780806103e241ac10d858d06921f643968f6f0f2e024410a51a7a34e1e5a3f7d0c9008a0cd4874851109f213cc1ba8379070e4354780806306de0f3c1ec90dd07761cec835858b012e0e840e887ef0abe1cb442885a6a3670f247b7473b8f1a1cec3f090c9008a0cd428891b321ba0eec1a551b3a192011419a852721ce144427c84f306920dd41bc838721aa3c041ec806306dd3f9601e90eb0a2213ec27b8335079214a48da91b3234207548488fe504b603f412b82d520d602442c691b7842e1e5c39687d9069546d61e483350a221e3439d87e1069546ce288852721d6098c0ea51b18caa04dc15151af81c2020a8d6c03f1edd46ae0e8855f0b4d46a63f791a7910a1f628d2c5cf07f1468e3f788850f094686291826b03a9467e32a8137088d467619d85f101da10328cdc0b70b56169c38391998d7e465e06d888b111a1d728cac11723271e2c3b6c85d0ed946460c58821111a1df28c7c7ef110a1d422d6c6770cfa1c02044c6a50909021e0448013010d16a62a1829500d207ca271c5ad09c616a28c6c0fb0249462e2c583bf0b55460628785cd0bfe1c0207dc0fb01f206a23c8c56923021e428c4c4cd0b960f8a8b0c1c704f245823c9c8490ad11cfe39f87928fd720bc3f551878dca177444b91859132217a8c1c8850fdd1f9639687e4a3032214424517f910a1e5a8bec32905a520362c6858b20ed1cde39b880c909714c41ad47318e62212a3d4c7370f511f9e39887e6a2f716ac3f7888510a145e638385dca2ef17ac2be47f58e761fd28bac8850f2145ce06e9171906e1d7e433875ea2df04c409a802ea2db04cc097802ea2d7132406280c3005e105c24284830b2e0eca8b4c0b501b5459e03681f2a2cb1ef444c8888864f0c3c1935163a2c645941578a5aa2cb2a048b1c2b9055629a28b0c0fd0c0609528afd15f21960ef486f515f87820f1c862515d829605341da50e1a2ba43841e490c4a2bb0f0c1de90cea2b71bbc376816902de06a278dc379070e0e0c78d5159851e0b328abc1c509fe093c0fa51558dde1bb48a9c06500d206a21a2c3350689454601b8041007a3a8a8a7c1b70649) (ReplayFast.packedGroup 6 0xc9c9a5c16526931ddc3e95347816e03629a2c5cf04754d0e9828348a63b168c98e414b8292052c01753418bda476a99fc55f00ea17643b180dca67b0a6412a533b83520a6411447658ebe1d923fec8210ff94ce639384dea66f157c03a929ea66b16ac42dc75910b54cce1cb87fb07a94cc63268700a65f0e5c996c5b907a9181e3038700844316e4110532b8ad24ca63988786a64f45741f153258fa620e426b5323807e02aa990c1c1112d4c7e395878503a9225e38e8896a63b02d42db9212a63704f40b25319a556036298bc0b501b14c5624e870909a94c4e41b88650ebe20c490080b50b6e47ac442820101b54c4609e869905bd4c3e385930d864e1b04985c85d0f991d4e05585690e621d4a984c1b72489497e389925f25354bd638a92f4a60f060497c53058f1e1f8a981d2010eb54c0634f839708d54bfe05f83d6a5df06bc97752fd8d5e1222965c5b525954bee05b83d70702177297cc327259e036297bc5b725eb4b4c979d2c10bb54b662d18707093e04fc34b83970d824b6423552f18d821de63bc8894a5df127492252ed80c207c2975d25f09a947be8f78164a5d3150c0f852e78e160c9a972c14d090d4b8e2da83d4a5c301d406d52df8a9a0dc296ec13f092e4b6e34b846aa5b31f2444952d7a52e4b568e385aa8bbf055435784868bb3177c36a85d8a5a706bc968c715064d4b3e3b087d2a59b1c5c19352458e2e4912965c0b707a94b26293857ea58f21942ee52c582ca47fc26a52c38d4a121a960c7d510d54afe0df84dea57b06fc44b52bb821a05d295cc1bd09bd4ade91e8082a56b075c15352b38abe4ac62da85dca55f1354956c83910d14aae3fd875aa55308d404352a781c2021a952c55f23d54a8e2dc8222a543150c92a529f81b61d8c2ee47758ebe1dd2949c7370fbd49ee34b8468a4bf1b0492dc85d1065493e94d924da2e2036a91fd23f06494916193923f8fa620e426a523d80ba017c0d452278e721dea8b9d173253548560c58842a42703642ed87638ec621aa904c01d00fd47ce2909288a3db1a5c43351e5816e036a8e8c8650bb520f63e3883ca383042430682568d1f1484347516b818245aa8d0c33f24bd1fbe19a87eea2d3071494948a18702493a0b0c1b102c1227e19f9214913b00dc8e8489b8a36470244cc30f23c9225e263927a911b0f0c91f488b879248f2443c0392489221618a924c910349bc92d4879861e489a1a5c335069521ce19a920890db164c9094867898247b2425c337109520ee02091a0905f0cfc8f94221862a08821d2c339074920960d9916889ab12fc26a4357866e0d5a1aec33706b9088e18a822287430ce41d0428b86260a2a16dc31105b50c96187832486470c3c1914321861e0c821a3c335068d1f5e021834488170cec2054359866e0d621adc33706b50d7e19b835e880f0cec203440986761022233c4c108cd11ae260846a87ab13141ea47438fae1d0a3eac7d70fa91f1e3eb87c68f731f5c3dc47a58fae1e923b1c7d70ec5062e41d818a8eef20ec3bb48039076200a3e4c83b10491d8641d876080231f24008478f8f921e3a3acc7c90eb11d3e3e4874e8e7320bc39c481b905e206a3abc82f0ead203e417880e8e7b219c39e486590ce2192400c867100103de44080f68f5f22043d748139102204a42ec88d1115208644688208ff322343fc47bf911a1efa3d6c88d0f5920fe44c883e8e8322643a0481f9132207a3fdc8990ff51ef644c87bc8f6322643d8484790ba21ca416c85d1059206642e88188f7721743dd482b90f220aa3f8c8790fe11d5643c8754902f221c40b4781910a1e02395c8850e55201e44288068dcb2274372484591421b92421c89f0dc9210644d86e4907f225c37245fb90da17ea278c84309e11e0e42084f08f0320fc278477f908e13c23bdc84509e1062e3c0818a8ecb1dfc0c547438f06062a3a0c77b031503de3b280f680b71d0402d473d8e86016a008c73d00211ce639c80108e6b1cd400847338e660042397c72f00211cae39580108ee706c425f84d5106622343b9813d02c6222c34c86bf10624a7644c87bd04ca0b7618882dc85bf0c4416f4469898211a221bc4c3086d10e6261843887a713141e943d7898a0f5a1cfc339073d0e8e19c83a2873b0ce41ce440d86761032269c4bf09a5134625f84d0a4fb06dc93e40898992022292ac1c524a9481e2a69206a53706d491252998e2e453a91dc5932475481619f9204a41b183490652978a3e46ea8edc1bd23b5477e18891dea3a70cdc8e951e78992479a114c31d04510f8e26683e28903132424043b7867e0eda1d8c33f07610ebe19f83ae85430c6c15042a586360a92153c31b054d0ba618c82e883e707140f941ef838a07ba0fac1c503e909460e3825084ab071c12a4419868210620f6c1c503d90dc619e83708897132c225444989961122223c4cb088d0a7e18d829e85470c6c1514259838e0962129c1c704a5095e0e3825686e70cf41b9436f867a0dba1b5c33d06d50db619e836c87670cfc1d943b5867e0ed2221c4cb08851116265844489bf131c26f448989921222242c4c90909120e2648482890f1324243515d867e4572065c33d0195467e265919ea3af071c8eb51b1863646c22d4c1c50b514a562938636a43b03ac124921d022d4a4e8b381f30a860e4a3bec77d0315)) (q (ReplayFast.packedGroup 6 0x11466e4cb59c7217cc6e28207278e46ac2c68cb49c73363471c8e93278e338c1bd8d2307924a5c98288729b6736cca0b8dd49b67505c6d944f1808a13c2a0bc31906360c74a0b81ec9b8b01141bc84f1a686074a120c31906360c7412084f11b663714a0bc01f04b213fc0f74dc586360c740f64db39b1a0c6c18e8dbf19cf37140f6804500c232e466ec2072815335618c831b063a094c12884ff003e07d2667c3190636388c9f48dbe89e30c6418d8e171d323a4c6ea8335008a180c129825b03aa1e343f0888b1a4509066c6831b063a13c470b8e391d260cd49e38ce306f6348c1e488730fb21f8c3c79297048207bc29587810b1a36ca664c091014d13c6a0b84f1278e330a278c4f117c34f1c67344f189e21634a0c44f189e233248d585f917c133269e38cce97c301146c6831b063a07b40f793c717c2007427e8cc919aa1f941da83790fb211b41a383c519b946ae278833528361e0c3f38be19b1a0c6c18e81ed03de4f1c025801d09fa332466783b306f20f3c42544f1808a0cd4a0d83bb0b162f84120877b0efe13c43f0878f0e7646ac1a3541b9b1a0c6c18e852b0a6207d40308cc897c30eec0228d8d03aa1e343f0834706f24f1c664424186320c6c122824117c150669e38cb4a82f081c6c6940f1bfe50561c39413808a50469a181d0a81b00e4a06540f870201449fcc03727f150361c0940980a25022a05c38700a24fe2a04c78d0e9a01f2a03d3290acd50162c68780a8072a5ca00ca9f089e2a6a9ffc7370fd14cae28c932b23a94f4e377831b0dfa0c5c9e953fd8fce1cba9fcc07d0e8e1e1c0e853d385a20b243178684a32703ac1309192a34b0f3c06891a4a67b203c3c64d8f8e721e326c6c31b063a153403681f49b130c6c18e91849b0b010413391929aeb15dc3424cb181264cf4055420f9aea32c46c48d8f008a1494107825b1af746d49e987e29963083c12d8d750a4a01140ea878d0fc232c46bd80450a4a3614699c377069132c669993f91b1a35d42a0838b196135b62f583f49963083c12d81a10dfa36142238d6d06e2018c6584d6d806e14941c28d6ca7f7024c3c6875701554fe6107825b1b0a35d49fbc519008a0e0c6b6d34303a934ce6b6841d1a654fd62988356a7e7025c2c983a2a7e3024c0554d6d9ada4fc4107825b008248da9f8c041041e096c0ea85251ae9363e1e28d8e9b03198430e4d6d81da03ac6c08d6d27df0c6418d93ed8212183412c53eba7c6029a9f4c60304a54f9e04880aaa7cb16347cd53e38eaa1e229f0c38506914f7e3308a56a32704548c991d4a7bb196416653d9870214c4028835ca797010408a919303a5364e02293949ae315041b84d698bf203d42054cf994a629442478a58977b2ef40e9420f86320c6c1078d6d04a6475c9b786031b0234cc91c8d92977b18745cac8470f15083e18d831727960c6c6b8831d172a0c645de93d919f2363c6b4803d252e083c106878d0f121d5c39d93dd079235d29eec319062e16ac05593db8d66056418553d99ae20c6c50b81cb148935c618d8317059235c29ebc5230be64f5630e887727a71e3c0ea534581a24d129e8c31d062e03849e4c5eb047535c69e483171ae24f3e50a82b1148d4f3618d831705914f269e48d6d06360c5c9e5c25d059235c29e4c3190636094c9b786031a6609ac6c953c786360c7403081eca78b16dc2ed53c386221a6441f53c18f621f2a9dfc71525f306cc97c53bd808a0d0c9ddd30503a1181e30586068d831a6436053b9808207329dbc63d08a219aa9dac55b0bb14d8e2a8936307254cb605f932ca62b20e43e484d502ee11aa92dc48f0d2e1c240d8925b2629491e1c19246a76700dc101852304d24ec603e91cb03a54ebe027803900fa482c1a253ad82aa1abc24253ab8e3218ac34444d38e12134a9d4c7210d114e9e25a93a58e424ae29d1d2cf06494e8609e939f8d320b729cec653054d4e6e384848f09a94e660da84d6a72f1ed43e052f1893e4bc29cac52506914e4e2478c6ca72316d42ed538fa71e43cc332914ca71f198433490f6a7132af4546845115592ac65589388a71b114c50752b18aba4ac2225c137089528462478a10a7171a5c9755389951244ee2278a909563114c2268ab0a20f3e044469107079244ea081c107020606a29c3c417097544e62278a089f4b44e47d283bd222d2cb624c849b091a2cb29c2c40f08854e069c093838932127450353819542126c508533d892e0e8a8abcac5091e2ada321d157267904b60968642a63b1efc3e652cd836e4b328e8c49f0b461c1c0d8931523a24baa2c1c1ad0e0e028c98e45818b0213cc2c151ef835a1d843bb91eea6ff028c0d6931522e345c406c47658eca03629bec40f088d4dee02781e6a6f306c498a53778d2e1b023e2c7c502c52cc69ba8b31093e31ca9bac49d09322c5a9b9c801106d05260a4811b02e94dc611f91dea6df03f4128536d826e1122269c4d324b7496c35f52eb8e124baa9b5c341067e120a321c64305194da600f8124a6cf1d0c40253658eee058a9b1c06f01b54d8695580da8eeb036c3ba81628f8b1ddc3e247a18f7e1e82978c13d0d324bc40b251d1906e1b6c8e84773893a1dca9afc40f233d4d76053935b8eb21f8a9acc7390f354d5e39887daa6ab48f403f53538e3a4af29a8c81310694d3e4108832a69b) (ReplayFast.packedGroup 6 0x3f413c82569963368c6d48db10a2e00fc1de8dd70fb21f8c3ee91830eb21cec6588db688cb394c733809307920cd444587d92306162c1d1846528861f7439d87e30eb200fc2898611277a51240558207229f06b48cd4e9d8992396c7478e6f1c420ef42318a989d2f4a4ca144e8b8fc61d640554e79a7ce4d6c1a54e6b80b214ec1ad47358e6e1cd272bd2710ce538f60319218979f2f4456f8491179d386ea4884229baf0ef48da4db58996132426683b1075e00946afc50508312426301825685f736d435982fb2926131c26484bb02b2375c54d8e7912121134210841b1c36357c73580430fae03b4a454a63898e13345314db59b6a375ea418e1a9b6b0bec55094930d9a2422693c0b9017a1caa531caa5089e2a9a484c6ed098e1bec73c868528010bee53182fb098e2afc74584c922ae2ae217dce8b098e13245318a11032a06740ba8e971d16131c2648a6314220bf46da870b05f6242413e94950c220aa40868d271bae123c8a787cf083e1ebc7358e1b04da50a428e803f252629426ebce8b098e349c74b83cb153536d626384c914fa123c53d4aa9a6161af2484ce8b1d3a242435c8e9692134aec6af8e8b098e13245318a111a4e525ca4a8e9d02b2524c2668ab912122aa455f848d0236098c01e8dd7292239ac20184631cae526412b84ff0a0a0edc045801d243236d471e93e706a61ccaa4cce8b14c6131c26482f31421525e95d8d5f1d16131c2648a630242284295dc1951d16131c2648a631422067495d5495898e132467c549189961324a324a6385f6298c37a86ed0d9e0bfc31582d29be701149dd91b494a30f1c8da4a0b941a29445054a6385f61bd4376827d0d9d29462468a0685f70bec52894911d39294674584c70dda1bec17d86871d3a37cc531949514a22af2a4ac48f22af12345504a6389921bb437d82fb0d0e3a746f98ab714a3199473c42fb9d16131c264949514a20bec3198a119422298c55a849d1571298e2488497157d0beea4a8a511be63a2c0d186fb09920c1c13b82fb0546455c5318a7b056618bc55b5157898e13248ab8a7d14ca0acc3178abca2af123c5418a6b056618bc8ab4a519d16524c26384c914a629442478a590c56295c2278e789987180c6615495a92637cc0d184cb0df61334133825d1abe375c8b08e79083e0a940658e6b085e38f2a49ce1b0996520c54b4221817e0882633c4cb0992317c2478c66a9231bd437686110d9d523e0d8948da8f21352a45d2350225522622b9487902e1f6aa42c0ed0be2489aa41cd2707923a5aa40c7550e9151fe38a85b5036651f69638324a8f71c4c94d9479a55a1772399c7550e6551de38a8322a58f4b1c3e85475836e1c5c34b848f10f251ce98586bea8e30e1c708546f80c251b6023946b81c201faa34c0ff0831519e14782c8a8cb0d049065463846a0b4aa30c3290599343e68780cb19f94d36031836c896f1c7425b92b8a60f127c05181ad0e0e4c1c9a6545f89c20d22986c70b0d2e4c329f7c58b0a3a4fbaa2ec26523bd4b7e03692dea8b749c43374a119416284450654598e3e1a32a2bd3570acd515633481ff0ad14f3e02c81e486ab150ca22412b81260f049e7405b8f0202448bf8f9b042a0cec403872b081a102c09580bb03c20d548ef87bf00b5514e3df82dc9d7b098c1358ebca8a315041b753ffa7fe101aa27c66108a9513630d85a30ac5512e3308562a6534ca40e851a58b160f0ca219449234a169aa24c0930786029aa21c0930b16510aa23c531070201441ad5445851e07ca9bdc53326f5510e1e183a0a8830a3c12a5237a46e4a5aa1fc377287b0f241a3444b8caa112aa1dc4f509e60f641b79439803a0eca8bdc0930b160f0c8bd83a0a86f00f401b8eaaa86b13940ea54338e2e1352a18c525008a0752a17c0eb246d50b612487a70f0950ae0d7934ca85303d42fc840ca84f0eec2c585aa91071f5444154258e220c92a11c3c5069539c61c5857899e708f41078cf30a4a148c6678e2304b609cc13c8ddd1a7e07dc0208e71246e4ee2a10c4ff09ee15fa9f7d1b50f2e169a696c3492526102a689c60304ee094a679d41b19e634b46898d069ce303947384d13841e01140fb826703a61e343b793ef022a344a696cd07283634b2a0fc4c3081534b6679804527de344c681941f1a5a09aca0e883aa83f0c6418d860304e6094aa0ec0ed246d506e18c831b04ea4dba909c5a3242550662f58578a82f005c00f91aea3171cec8c554158b1a226a9e7c4630745471e8e385a6a78f0e0467353458e7632c28c5c3a30156125c8c54cb1a316162c65851e18a62159a8d5c79b0eae4f9a120c0bf23c104560768114841f083c6c482409ce303b418c831b27de09643018e709c7f02446cf4e3980720d24905807a9c2f1fac3bd4dff8fca1f641a44dc5a34e0d1a6d9d17f042d090612085190a4a385a120c241041d369631786869b1b4f3c5a34ce780a201f266ec04104064ec266ac65922c60b346ee4cc38d1a18da5f0c5050c6d09061208be104b633546618cdd04c6375266ec25b19aa363418d831d04c6339a661c2631b7d2f866c6831d062e2f846ff8e170a624f1c66180510702081c01b81d30f1a1e1c3a6873100f64d142b34cb5a65215925f0c2411b6617cc71c8be1196a081ca0a4cb59b1a38fc8d5858d1b492f8671c8cb517c2))) (q (q (ReplayFast.packedGroup 6 0x1fbc3598bbc99630e0c9239357068d294619a94150f2e222a095c12b05f629446588d631afe32dc6da8e6e9aff132c26685330a6246ea65bcd7f0a3213242668cb70b0a0eba6bfc091007a146426484cd0ea21e140e88d7f1ca607ec12d8ceb1b22011c93580d1014a05641d88d37804a049265bc33b22fe1e047cd85f90be20b546ec8da91d4132c609582fb196e386c01e8519098e132426683b1075e007427e8d370b9e08e411783f703e20dd469a81fb196134de26384cd07f60fd406880e1045a0dd40f88caf1a6a2276027889c996f29442c6812b007a0bec28c84c7099213346da83b1075e005400e802509fa486469b8da303a24a5c72981fb04b632dc72585a70b9e157c1fd834701a236de3f187591991368e2c684c7099a1e343c487570e76332474e85a69a6f0f2401e85191c06164470683371a6e1e140e88e5303f6392a69bc58d22fe1e049f285f90be20b546e18da91c4d32de42c8757238a4f9a528c12b1a6e36dc17d8e5f1d0200f428c8e8b1b6232dc3c687e114a2368a745c2fb0a32131c26484cd075e12ec2c286b31b4636b41c187ee9d030f246d14e5f82b200f426484cd02e636c41e58cb70f1a1d5c055808b076132de01e851903a2394c0fd8cb728de35aa72dc06128d532c6a0381d0990303f40924c45a6ae0d225dec4c7099212ec0ac87759d1646d21d0ccb10fb507960d68774825704ac0f28bbd1cb61bec37686850742162c01e82fb0a26107426584cd1cbe07447298c8103f633646788cb3198e336c0658661070633341c9842f1889397e19c87850f1a1f846eb8e0d1c4e16442f88780990301bc1d083c30b16024c19c803d05f6144c20e848b03a24a5c0fd8e4b19024fbc3ec87e30fba157c2aa91830f021d6439d87ef28860e8ca2480ab0d2e18548a74e5b825610840f24e4b998e51bc6bc4bbd807a0e84210841d1c960bec2898bbd0dda1bec13d83290d0a0b4a5dece5f0be20bec6f282050cc609a45de4e538a32470a1d0c3a11cb5356628c81d087430bec37686fb0842388475086851d020ef41d04d4b89961334028804f2375334e1348a5699030bec26384cd1bae0d246408375193b03841fb4c819c96381c669833b110d1a6e0db8717064a478c93e4465a6b60d1a0f2c12b1a9607946aa8d4305f60ef41bc834d099611943308d670836353c2178a9688cb350c01f82fb0a2e0d1c3ed87311c36131c26685630b9e0fd41fd80e107250e863308a9e83cb350c6a584651ac6352c6408d4705f6386c1de803f0a2e46d43f083390ef61a6c0f284cb099a0dd41c3836d00c632ba0f2ce1b077a00fc28b91b50fc20ce43bd87d92306024c1d093ef099a132c6a380cb1a6a386c64e84bd0ba2174c0fd87db0e621f648ba85690c76210c40183d7017a02fc0f24c819a860bec6aa80930a2e00fc1de8383068e1f648c183a308cb162c6b1412b832a0674232812b1ab2352c0ba8c809c37132c26685330a6234d40658d4699030f046b382fb0dda131c37d8d550d0a19846408b17962e12446394c81899231b2531d36707a91e9640183d48b23132c26685330a62118e6bc80cb1c0504ae729846505f61bb426586fb099a1a140958e071c4e384433087a51af216442318a631c1a0dd41be919b1c0613fc1b54a638a66198428a833908c638348cd8a630bde1e0c3988ab783f615a23d2ce271c22198428a83390996132426680cb1c0614c42c884631c1a0d04906919b1b86298c2f7878110de098c30e459189922ada095c4651ca60bec28b803f14a21f8c3c7812b0b2219843d281fb23aa098c70d8dce8f4b0bec26584cd1b0e032c3d2858f1b0e4aec66d820700a20de428b84c7099a0fdc0688e388b234a24640458f899613346c380cb1c6504ae17d812b0a6614c48ab412b85f63a1c1c1803f0a2e29443ec91831cbe04ac3ed87310fc61d3c3f283351902199c32e8423233613fc2c7834d0f0216446cb87a5257633c41038ce6a577011c653c06101091e96a3783928b23131c26491d31cd6113c1cc8ab48b1f329c8ba82fb099612f426691571c8e1e042c9858f0b2221143d2836b24320e340258cf10402159c03d922d03c94a2628b84e90a6614c48ab803f0996133452887df108e186c35c91bb9b22032c7215157899613346cb80cb1c8d320601f8517066a455c72f8a510fb2460c09587810b163a82531c4cb099a0e645318c80a337132c26494688257132c26484ed0bde04aca348e72a2af00fc28b8a510fbe211c8ab8422a31703f412b51578a2e132c2648341241a03fc20c85ef0c36187435c82631bb1394e23282fb0996132474885151ca638548ab8e67068248346e98e770be60e0c33082632511455e23283ff08453a7606885cf07f5394e01f8e149b934ab42ed47f581aa1d0a232c4651ab2352c3fa8d629aff14648dd4cb18e62158a3fac09307820bec289858b1a8600fc8da87d90fc61f748c187592315119617d841f19623a742c684651b520b547cd91b70f3638347038e150fea04aa232c58d0a26024420f84650796394c7258e071b9217e401f91b50fb21f8c4038d7e9ca7394c706846302561fcc39b94291b85394e1e5803f236a1f643f187dd23061d649a244659cee38541c184649aff107c725833b1c9e132c26680f508160044217804b1c560db40658d7f009e0e346694da98c06) (ReplayFast.packedGroup 6 0x4dea9a2c045286d4b9e0d792e691170cd44454d7b8a4a35ea99cc09125f7163410a52bb8a424f82948c46d07694a2632a936ca4b714f429f8700a44312bc91052478c7e0a32910c40f2433053424249278ac2156c493520d80d60db28e1c197031e05d28ddc54506dd466e03381a8a3230c849018884a2e745cc85f826b1fb145ce13182612021455e88082632135453e303825691ef133406281a891eb23d447b850ea27706bc0d989889cc71964a014e53836e2af2727c23f04d9390e2da80b70fa61f443b0880310ca4bec06d4e2f8b86143a715c0b522e24a6a44cc717113136b605b85b507ad369e0e093389b03026c23a83b49af701146bd4d2d8dd61bcc3674d278e321a1267ec62f0d1533762da947a994704fc0b24ca18362058a592c1b5273505960d8816494170acc55e49f58be609224f9c37925211d9626584c91a4d1b7e26384cb09922c3c592848d164d04662478aa0813f154404f812b1a3a04642a8809f19ee107c0958cdd0a2e163c6da8d011a2e17e407a842f008a34b225ec42f1ad104662a8809f19ee163c6da812b19ba282c8b0828f1a3a145c2708d05008a08143348c45248d027e08c809e84e709cc12a409f99ba145c2c78db5013e27cc6e7409f9416027c0308cdd0b1e36d428b804306921f648bf84c9099a52443018e6301da499412d82671bda0a3ca2281ed04aa13f410d8025076e36b44368e4e8233282c04f806100de33742c78db50a2e010c1a487df10321f8c3b887d90fca0384651842f023212f422f86590cd21b7c67e87651b9627ce075826124c91d9667e841b19420394932825b04c2374c0af8d808dbf379c03f8017194112f65058cdd0086163c6da851706921f8c3b8842f023210cc22784bc82330464089825b01ca03ac6508dcb0c060954133828f1bcd12f666e858f1b6a145c02183490fb61cc427085630e26027c3ec87e5141613240d884bd0302014c42583d1016e1b7c24e849113ea18ac4f946df89aa369c418881f08cd12f60d8806f097a1d9426a8831106e207c3af80db1b4e04fc23486df0e81369e264899e8ecb043424584250eca3282651c58f09c2132c264835d08b6115c00480530cce044c0d88ca31a4f126c2488c5e9947132c26a88370ebe036c4ce4ca189961324544c60108311d9600b8e5a813f163c1a68551072633746da851700860d243f1874f0ee21f6450586ed098e132c37d84c9099a2a245458a87151a369c715809f01ca03b40758e631b9644ec301868d0c5e510204fc353066e12f40898d270e5606c409f839b1942328c66d8e6300f210d404f8764994312f4219842f194246442334e2b898e2a342648a8b09962a2402183490fc61dc4308841b0c02106473b80e52276044c315925b1525369e08684cb0992122c248842502261804072841899bb163c6da834d098e132c26485511c2233741c98a8915162a34217913b1c1a18ac20d8a93091e385266ec4cb0992337470686010832005c72d8a0a99bb369c66e8d0b01da010491b8e209b4f15440958d0a9b23180c31b4d819b0234026b5c26703a533f61398d80977b09f48be4a0b9b0e163c1be8551141636442898d6b1b22163467e8091025600ec6bc83c91779282e2a88cfd025604346c584c7032a06742648cfd02ea057c5054d85907648844364d81851e518266ec6ed0df6154412d826b04ce098466e8d971bfa376c147868528c13376130826704b635e46f08dc3051e180c12a801700c20a3c03f81ed04620b22658c7eb0f1921de19494668b1f15442c7917288c7132c26684628b1f21dc2c74887806e394a43bc87719660e2465888871d3932c6103851904ce36140048cdc910f21dc65982070aa20aa419486ed098e132c37d84c9144e28945118a1b089e28ac34286110c5651d451648778992133444384fd09fe21dc6588d7d00c2146468783751c0601148dd83490fb21f8c8bf878f1b02081474e827d03aa09848a7828f03da095410d80251b4e0edc4368e2a9b0332c46878e03008a0dd428c94109a1f038426384cd07ed32c61c68e8a90ef221c280915710ee132c26485f10be638bc906914e90ef15448b9915704d614542c78d8110ee1e3c41d91ba910f466c8a791c31d3a38f46be84e10aa214641028d0f110e09a467b91570842380c71b8e43008a0f142c786691961343e687919b229e470c74e82050a3252447178551025600f4a0e81d2a38b1dbc08a519b9c7a35f403081a30df608f48cd82a303e5466e71e8d7d24aa4bb48dd804104c2146410d8d7d1a1e369c04881d50f0a45fc3d3821509da4862270c5510a5614cc29884e1196638f48cd9172a38738f48e2519b8a6614c42708cb3233614ac6be888784c2099c8a791c31d39138610384e08b23032c1c944eb851e095400f944489c300dc27584e1110e1642270c4e12775453e26584cd229d466e29885332336163a93ec20703a54866142828f1b8e03ac12451c59afa470e0309444a37715448b9519ba7ee16428b9c12b1a1d453e6e380cb1add38be26584cd1b06032c7174cb38996133466680cb19653a7626584cd1bc6032c6b94d0f899613346874e8b899613349a64e81809e4ec272fc4c70996392e529844f149d33de0958cf69c37353ca328d389b6b0df41bc8e109b47168c30d4d7f836a45ca6b1c513280932de2cd8562977b)) (q (ReplayFast.packedGroup 6 0x1c4c6e484d09dab3b5410381f9209d561e2a381eea55f1c4c95785daab0b28ac2278a22aad355a4a8a55838b161634833558196c622645bb557f9d6a07fc752557d970a2d941598b589db355f410181f71db155f678381f9206d55ee79481fb1da555e61e487eea46f03ac91b4ee5a4463b92abbcee724463ad2abad57520a607e47995575840e07ec76c5573aad24b42ab8c1b703622b2aab7cead06f23ad2ab6c5610abe2b02ab5c899143555a696095389dab3b540fd8f2eaacf07e47a95039840607e481c556580b2489aab1cea503f63ad29a1d4310a4a01149a15305a8624c149b3555b806e01e48e581d49daf5584aad820503ee3b5aaadd55b1e095586101820703f240d2aafc5190a3e149488f555d8a8e07c2aadc1fb1d994cae0fd932aaab35004810461f8be6187aaabcee703f63b22338c55d0ce155562af92c6aaa73c040fc9032a91b1c4ca465551a066439c1008f00aa9f289c2298a2a98ef15842af8c76aa9b081c0fc901eaa97144c28e9114aa93010c8f9552f8a4a52a299ac58d01224cd40535503aa5e540aaa3c71328f14b1e38a92c725a54dce9b9932caa8b04f4a154a019402283aa81d50314f919c638886710649550e7c2855b28f155062ad85dcaa7f06dc546553d836e23ea505ca0b14c9328609f8491194154ee29293bcaa731c542ed52ada55a1762a9bc37b1f19478e0db871709ae478c96655358e2a175ca99d2c125a154c619e8392aa5f540c0d78a0caa5b1a5c09f849708d120f69bc883d2621516e9be84baa8a71c3ca2d48458b2a0f6c1d747c7a8a6491a188c3110c7e0abc11f88450f721f1c962d247221705fc16e5107895a1b3a7c0c1b5258922367c09107111a0f2c1e3910a828f20840a347a58f4a1f4a962c0a309364b12338c8830ce154ae8e0844aaa5301640f35453a8a61ecaa93c4a71b4d1b062d186c0aa4b063c26f55238ee2213a60fc711183d53d6a7a8c0aaa4306dc26b523f8e2e48fa054c70f0c7a113c054551f89521b3aa8ec98f132a0ae44d254b980b252e2896c37b2259546e8e0919ea93706bca4d40ff81fe108aa8cd1c11b521092500ca030566280260fc705183d19d601e8674a177435487383792191402e80582612175545e8798f7307924332a8ac7150649544e2568a7a817702ec39555118a0614242e6550f8922300a557cac11576113c557550d877a3fe29c5c5a32715542e2d192eaaa13180c12a4c1b8e1e1c4460d550784c63f6aa4dc7112935473e01b91ceaa0b168c6045503836e06c45015501a5122ac2a7fc54506d54e2627994fe95632ac49c454f98c0653e27cbcf970a8a0e4aa7fc4f50b99507628e941ca9fb16541d954fb847e04b2a7cd4d7085153de1c38eb097df1a5c5f747798d2e125c09f8778a9eb125c60154dd895e5372a79c6eb0df235d2a78c8030fa514f629e857ca9df06bc19254ed89fe14142e6477982c61de492554eba7861f2aa74c2a3054204cc0f854e5a9ca0a9a208c411088d539e0cb8088a9cb065c17454e3838a071c15054e191121afaa6fc53d0af51f169d0813d0f8938be29e85788b8f171c71754dd882a48628d9d0e923664322a6dc447088604d41b754d986820cf422154d7838e0d04306850e8da701ac15346758a3e0742338c6750da619c2a6ac411088548fe0db923ea9a7051c980c7fd2601534634c82da8e671ccc05554cf804a007c06754cd826e0a9aa65c6eb0df21a1293ad27509a953260c68484a98f06e447b469b893a1a6aa62c4b3085548fe24d923e90fb217443e4f858e26135a268c71309a13c6e7c28f1aa98701148da54c18c6a14a2a5fc105035152f68708f751ece0eec7b54f259e663c941e18eb4a9770ef489254b98a760d7aa5bc3bb0695473601b8887070201448e654b5826e0a92a59cf33223e0dec89753cf8a764f3aa58d13d1f5a0ef488f54af9f66098c7df5499820a5262a56c1af10f152ae8a28fa307924452410c8210f9952a601e8cc927c60742895d12b1e563c7c1bb8f14a25744ac87f837f222d44ae1bd838522553af675e8ec704c23bda8d1d1a307453d8e1318f62a94f09ac6bd47738e121dcaa52c06903e5528e8e082a6815b1c3c05654a198ee113c631549f82aa0ba2a4ec06d03e1526e19288830ce5511637986eb2889516e30c945b09ad3c6e7948f1b1e1d526617082568cdf1c1430c866ea92f018402f82a6a9270eec439545787860f529adc1b728ad020600a80808007000c9ad8342a90703f412a547b87020e1c87f54578e2e4c9494c544589661b3aa1fc663229150de25a83fa9caf040c20c40ad88a602a672b84d6800702b400180a8a83b00e4a0e438f871e018ca2854278722021aa0ec07b241621caa08c87f10c5501e43285d481030074040513fa24644fc1de8faea80b515c1a3540181d627d29fbc87b0cdd4fbe27b84f3051e511400f82588d1f0cd4347516b833245aa91bc03d246d1fbe28e87eea32306cc8c84dd78086375a9ddc03f287d4ec61dd93eea717123c9c551938082464a321c0690c854bde38a92f6a43f099490f489f863a227a715c1b51c55328e2488ca2a4fb146493e539b807a07426b5c0411ad54dee01f8dd693e7145c4f9536d84fe4f32997c51d284d4c0605f932e828f051c980531783664c5a922c1b5248947a618a91e8a6cf14941a153578402) (q (ReplayFast.packedGroup 6 0x4db46ee47ab8ed2083c18d93cd1bba07dc1438b468ed707ec8c9476986320c6c18b8dbf199e33cc9b78253007a34fc2f7826b19aa4f5239ec0e506320c6c9f6825104ea38240768d3e8cdf17d490a45fb87b20e3a296c51f238e19d223ec1b313410c462c685aa8517216c9f3418781221caa0c1cd21007a061c670828b03060e440c38d0f19c10a2e70a8d21007a14940e8878d0fc2222c74741879a4200f41458e910a460c440e8878d0fc238540c38348862338546d880910a4600f40c38311081a0f24747440da6ba21ca188c4cd007a060c26380d10bd60fea145cd2105163a3c1e48e1485b710bc9ec428b9a42385401e8525030e4ef40c181f90406362c6f785430bd647c20c3c375099613341c3837b05f6054c71b418385f607ec04f8e910306061c13593d50cc239da0c3c12b1a41060e2f985f11ba65244733417f8be210320bbc525070a4ef20a0c47d08ee1092094c2af047e18fc34c87050c32442c96281770f5621ec44488791c9e19bc33686bf0d7a0104289848b02521f049d082dd05b606040bf8183028205142c6924706221edc3dc85d10a5a061c2b0820703f6044c3b3876b0ed21cec40b85a70932115c14587810e5617ec217873c85170a2c48d82fd12b50a2e6d3895107de257a0c3c04103a21e343b781128253186434c8705047e0abc96288890d7a1afc245863f10f619b428987ab1c9e19bc020910b02ee21e43da828b248e07ec299818702520c442e89523144e369c50d5523893a114c08995230acd05de157823f02ed4b163d887bd2589134e24e81b109a5175e35e86db0bad59063248442ac7f17ac346563d8c5a188c287563b863a1724380563984ee46c20a9c54106d505460a98150ac6f20ac251542f8d4e143c1d38486a7734ee4020942eac6b22543ea8326ac67220c33645fdabb218042fe96318342111a0a8c151005d58be20794d5270a11143788651032e45bc28783ad091158b60238084ac574d2419256298332122297ec15525f91a9e35386ab0a1d589e2078c68a67b4cf40ea560d8a425832b12c5a31c3d588e29f864d0a1d5886116949cac3f1e3c40e561d881e315ab0dc03f073e46a41a35619898a130404b85930749585e38f95d2ac2b1c84ae956138fca4fd4718544f8f1a206c70784c3097e513ab08c349290e11521cfc4c509820e7ab07c41d1a2958361a492932c11582e2f88406ac1317c426084c3080d128626084bf0941581e40896058f1e20ea1a5c4c1098617c4b02834a89431ae42505605a526101ab01c7372bf5580626184bf102b115cafd8807102957fe40c87e8873b1314260858b07394fd626284c327e957f640c8456873f024c1cf434580860d1494995fb8982130c0768408abf301441ac55f784b64d0a04ad17f012a085c0a0872aabeb17e412455f38b160e8aaf8c03300f557be3c28886a6a31fb43c7888688733e149a88438ab4702fcad155ed8636192c38055eb8e2a570247bc43d11ed579e03695e68ad715c42b5850ea2a7454c0fa55e984d6098c7e855e78a9a0dbaaf2c075131d578e3288448abc313f427a857eabbf181c12953d58a464f52778cef11dde0ddc776500da01a3fe41dc90068c0b18243028700abbb150c0f955db835a266243ec87d249557662ff85fd0e014b860d992e0a547046c08f80c69bdb02fc9514deb9bda37ac0d455d78c8e191428753a383664e8aaeac64b026e52d422382a705864702ae9c6490d0957462bb9458ab9f51248c79442a7474e8c06d55cb8ade572a9ccc713273157361d483e2ab9715d48fb55c98e321b3a3cfd1eb0f3e47a2335c70d273220d441b887f10ca19acae3c6e10bb95716848826321d5570e32484489cf30f2473c55c18b6e02d499b55bf86d653fcadec5490e0156ee92d8578a25b44648968f2cab731c8426f55b78ab62d52adac1c5045156ce0d99572951310ac5448424ab63019c1b653b783660c9a3e3c55b0b6e1f1c9db55418e1a5502ad1c5b9265a568c1115195a74603620e9c041232a074aad7c5b52ae556b62ae947e8f8f50442ee4671857a19c20bcc597075d05de0bc81770f8d442e3e787cb0f6a1ef4885828cab571b9c3788688aa37546c8d855438e1a550aa51c1372512467ca4e94a2ab530b4c8d855a78c56349a992c711036e4a642299324ab4b15c42b591f6ab47200c3d1409f813e0bea979c71525e60c8a6c7c1f9009e363c0e6548f8e26523a2eac3970b6a1c1c2d184930d2e175443487c9100611acad0c18107a9567e07680eb213d55f63898709184554c62af85d8a7c300d49f053bb8a3a4eea321c1010c85307e3878c1e882319342084c1b8e1a306aa6ac64d29a94bfe2dc92fea57700e495d527d806e49f2a6ec6a729b952d632a94b4a93b1534a4e4a63898a298a99dc31d26753e5ea988f9697d755f45f5959f18112fae15882bd17d5567e15a8be2aa8f551c7c2559da1ce07ec81951bb87be46eaacdc20503ee412aaccca1f153e0af453a4db78f2e0d0a636cdb7068d2c5e58b8c6cab2f10f420c48fb920623ec22788f4ab2b082c3cac7950f9d564e2ca83aeab2300640108084ab1f0d84944555d80c25572ac6c197090920ae41587dc88f7026c23d8156a7fb01649fe558ba24207ec82355899f6e07ec7fb5041a08207ec88d554faa9e2872827c2bd157937260d7956889a3) (ReplayFast.packedGroup 6 0x174c2e886690cba01f43a2917f22ea4f949ab812d0f6a2104491869d1ac521361e492a71dda03a48508389080a4094100804f0066213265bc3c9254e3bb407490a1080a40941e1909d196e32941ec8ccf87ee08e41fa4cb787960f2485190a1254e3bb41e1909d01d210148128ca507b2129c1d84ca587920e24100803321364f643f6874f19cd327e2168418880b0f241e1909d0e5e426c0eb83cb21461df4074800f1b86327c27e92531b020ecc26c85ed079e0f741fe80d101c603840d491551dda0e040289447080a1fb43cd874f125257c40f68209052a422a64fc0e907920f0c84e872f2136075c64f879b080a4a9c77644058fd614c419b851307960f2485183c3213a00cc028944727b20f3cad183b120b611b4048925d213e101439c4c9f83ae0f2449492ed1dda05fc1e483c3213a1cbc84d80e918874d44a234b47a51210620bfc3c30792568c0bf492987922d1a0bfd33920b503a61e483cb21460f0c84e90a512523f4407490250a8617ac2be84f5061a20ec3c2917f100e2f941da929108c2567c0bf909e97cb0f2400e81f1168f416c10d93388efb165c23983b48e5f0f64af340e987920f0c84e80e907ba2f9406f83f881d30f2482d83c9214a17ac1e48c43079e2d1c84d80590a7603a43cd87eb0ef903a61e483cb214624a47e8803b168e426c62183cf01220f0c84e872f27ca4ce410e80e88e5f016429d83370e5e1f9c3bec35b254e1df477640e987b6567c23692a72b3e03941e780590a76003c6e18eed01d20ff426784d9214218141bf841906b610b43dfd5fd0fd103a677683cf00b214ec01d80d107da03a405287510fca0d6c3bec37f214103a607380e91b7a37040ac810f02ba12ec3be87bf2142477c1bf83051789310e1e48b472136016429d833712523f4401d8dbd0786416c048858d21422f941fc80d101c23bb41bf80790e8a1d248bf87e5012a1cac3aa933906b6039c052821d043e05745314be5879217ac8524b47879242940078dc30796428c1e1909d07b2514400e806b076211d40d484db1ad927d604c83dd076115e627f84f70af124a61e489292149257e239817892a317ac2c049298792003c6e183cb21460f0c84e89291dda011c4af917709ea25424afc3c9078642740078dc30796428c27e89519b0203842f583fd09b64ada494c3c90796428c20e842121520f0c84e89511252426c1ec854106d6536c324941892530f2c1e490a3083a1084854895121420dfc1e4892903f2256c81249518792427c2f8851b21420f0c84e84f52876426c217805106fe2544494886f03f2080c812908b0b5217ac2228581188619646d1495b8a8645da4a8c7e5100e0d6420383cf08c20eba494c03d281219d230dc42f0a620cdc33085f1125200241ae87e90fca1f9c42388490f0632dc30d49298be214c428d842f0cc2102c40488070e6221bca2646c387b20dba186c52721510b6696780d683c3186436141a5aa5646c20c9c2072399002e0078e7d06320c6c4948e830016373467986030792094c12d8d7a801736ac2c6851d066a083c68c83c9007e0244005815927ce1d443ab917f0f1a4f9499c81e103a9002e6d58d19012200fc1e4858d12523a0c28e8335194a083c0d08319034a0c340c9819b062e25448bf93e526720b5c16c821d043e078494b92d70f1a1e2435987570fc21cec18580ab014e0d1c2d3827d035a1c1c99b8deb050e002a0f0c24504861e040f0872a92a30c6418b878510a20754188825b0d660c2a494cd1907920c6418d8d7b04b609ac1318d5126de373248dc4cb266109663038258921b1c1c909487b88564a44214417b844a07c206ec44106e5035e06b817b01b91f0638687cf0fa221fc43295c70ce5185e30b859f0d751eee385813f092e50aa3dcc0b7277d1ede05b93611b5911ae26a934f08d51b0638386c08f570e1c71c477fa55a4a6a3b4c2c50e7f192c346473d8e2651e49cc46b789fa141412b94e88cdf23bc475802e8b4b2a7c15c8a4a8a7303d4afa44ef8a0613ec2bc42c1abd242a41308ffa857f149428c90cc8513147428b85212299092601e81d527c602920f3c2bd14fd077e27e84f50af5074e28184fb0af507368cf916681df4a24a4e94b480b70c6c09794bf00ab192c151400b807a07343c2917f267208742c6851f0f121cec3d391750f1e52a442a81ad0e0e016c0f3800b00aa19bc3bf405b89d214e4124884301de062a007c31706360c341078c9f0ed2096c18183051b3e341c70e8e3f007a163494b92230f0a1e3410f917f0f4e085c0e98e2300b6003c6ee827b1a7e03ac4fa828903be076439c890d124224a40ae83210d6e53aa007c58d252e1e148bf82170f121cec3c587bb0f1a1d5c3d39223043a087c28f803d03ee003a02dc1d31c46341c3b4825b1c3a4a5c3c2851f1b3e163401e8e3f041e0c6418d8dbf27da1cf4704833b0be2363c02d400f8b1a0b5c16c85f3050e0924007800901de1cfc16084ef035e0afa277c0a503662baa0e9cd9f1c3a16346838e3f0ed2096c94b878522fe085c3c4873b0f161eec3d3820f2446087410f851f007a0c1464f830d06360c5c13b828104fa36fc69f8ddd05ae0b6407581f7050e092427785f50e560154160815d03a50b060c587d310860b045f292d10b490b06385870505811da63b487ab04c2098c12e8d3f1c46))))) (q (q (q (ReplayFast.packedGroup 6 0x3341f14d0f829a4daa683c0cd231133ce32582a1250653a2670c5a3255d335615e8a82996f43441338ffa994b0ae49ad4c9f8362124493a4c439d260f246914be5893a06c49754be1807a01147bd49298a4a504a491d00904c63f5a450c64b2755213627a8be0909304c418648418df21bac346480fa87e45123b4c7230ed11ffeac28a268feb222c01f935c8fd713f41db47938c960a9a3aac46d09751d3e25d846d08511d2613d812489e3024c053443f980a113c6004435818a03041d94433807e145c2999404880b04dc1b943f78a4a13c2186c649088d08760d8849109a907368df936682ff1cb42bd90e681ef1954a6640e9a3564f9204ac23f26e24e5c096407b809e0fda03cc17f01ee0f24074807b1dda0e3484d90a1012a427c2178079214a14c41ba83c3213a0ecc1e783570fda1e3c0e6902503f619d20e6c0e906ea0f2403d8eed071a426c03c90a50a62428404a909f085e0f0c84e80f707660f3c1ab87ed0f3a003c6e183e907ce0f2c851877d125208ec976832f24a503de1e480e906ea01ec77690a100f242941c6909b012a427c217853109fa416c07b8461039a4094976821b26721e6c3f5880f06ba002420441cd87860f2484e80f7075a0e9c074837500f63bb48508079214a0e3484d83cb21460384253840481ef0f0c1e4909d01ee0ec40bfc0150792003c420807b1dda370c0bf923d28d503de1e4905b09fa01ec77680e9071a426c8508095213e10bc03c90a50a62144c1ba80f682ff0f24074837500f63bb48508079214a144c1c6909b012a427c21785310796428c1e1909d08ea026c6c083b109fa416c07bc3cf07ce0fa41ab87ed0fca1e74424933904364bb4812945501ed02561e48079214a03a403d8eed071a426c29890a110820dd40078dc30796428c1e1909d08da27d4081841b2152198404a809b1b020ec428283cf083210b41ab87e91032116a04ac3c9078642741e590a31b86003c420846d01d201ec776923d012a0ed41d7801507d201fa04ac3c9001e210403d8eed1b860f0c84e83cb214611b44fa81a902062114074838d09fa14142cb8419251210fc92a8701045203842f6832f047501ee03c884101d20f240078dc30796428c1e1909d00de01ec84f846d13ea040c1c983d907620ebc04d85052b2e06a203dc07900de03a41c983c900f642a419d83ff006601e485283cb21460f0c84e83d920b602540489025009e57bc395959f08423f4203dc33b07fe0f2403c90a50a2603a41ba83c3213a17c403d909b07b2428482d8661012a409429982011ac61e4a04ac1cd019501ee2f883c900f2429403d80510a620cec01985130792416c048858d0f061dec3f3873908064f6203dc3c900f2429402885310be20cec019851301d20dd46de8dc10786025421a817f288e416c048858d1ac649743bd87452b46087499687390402201407987f500f505fe2f8833b0a261fac3bd858d20b502569ff93d880f30f24074838b21360cdc1c88eed00a200cc4208375001e370c1e590a30786427482d858d0bd601e40688095204a14ec0bf846d108a27d411481030476106c854851b0652422c1fb87450fca1e048e985ef193d05fe1e480e90716426c82d8095204a14ec03c80d10bd60e447768051006642841ba909f085e0d743f6879d0e9e4ce41fb821b01ef422c052c329047502561e485eb012203a41c5909b066e0e44776805100664284420800f1b860f2c85183c3213a02543cd87eb101e1d3439c80e5014a089c07b846108da11cc84f830d085e582a07bc5430bd60e2c84d83911dda0144850837501ee45a4a52801d07620ed41e7850503be0d64ae1842f0832427a07bcdc3001e17ac0528227044a0e2c84d83911dda01441ba80f70b52422c101807c81ef06a404d8d810efa077c90b8054814b150c8c281f1003a01a4032877d035211d46c0884503be57b43418054812b150c03c80d1079217ac420800f1b860f2c85183c3213a4f944948be505aa08ec0f8801f00d201940d4847505fa055a03cc58d01220f24074838b21360cdc1c88eed00a200cc85083751b7a0f2c85183c3213a01e43a2874922fe1f9404a872b0eaa4ce49f280e5014a086c16a815901ee40940bf8543230a22841ac928929d210bc327884d213d03de73591d3043a087c9968433085e298c3ff815d01ed228642083c9001e370c1e590a3078642742a185a917ca22840f84079879203a41c5909b07223bb4028803306ea01e2450c065035211d40ab484d88da1062420c3c901c60f2c85184db02e20cb40e1430d801e370c854830d0b5a49b2202c3fb0762173c236909f0a2610bc8e987e5109207ec8f043f783fa01f2074c3c90796428c1e1909d01d2210426d884d2136038c1fb83cf080a310c77644059082038c0408404909b136c1ec80e307ed21061e483c3213a101404c809b003a003c6e183cb214606a4420909b07b246ec3da836f088213f41d784730e0213642f683f490830f24426902510823bb485080e90796428c1a688a10cc242a420d909f085e3292450c2010066144c450484d879203a44208eed078642740eb872f21364d44af7944722fe05fa420c3c907864274202809b001e370c00a80e1256d1ed61ec920c880b03a41e48405204a4a9c7768201009e00cc82d85330a2636f46e090a1071232dc42685670ad2) (ReplayFast.packedGroup 6 0x214016801b0682108c212802985020492011c0850566367c1598085068223f40118423084a18cc4924023810a369c472802d004600a400d89051216232c22888e907de0fc448088a9260e19ba159c085056623f425b8d8a85674e9c47e412d810a0d0421186111cfa04b46cf862b0c5e343c48588d711f20bf44729475056e233a096c44f120903161fa83fd018a0f8a05cc70b2745021604280b9112902f638a85dc81730cf41a080bd017204b41e182b31ef902f619e8341017a1ec41de8f9f085e3e3a159c42f1ef104b619e833f06821d9a05cc3c9077602e205ec33d0682444421790fe81730cf419f83411f1210bc7c94085912a0cf473e94d90df20cfc1a08445033e0f8c0cb86f1091204b418981271a7e021424580b90e6a0aca05cc93f1cfa02e419e94d90df20cfc1a08445033e0f8c0cb86f1091223e4479890125b212cc48540b9867a39f4a6c86f9067e0d04222819f07c6065c3788489025a0c4c09380850916234c05e83f311f223cc45481ad067e0e5c5f0813f09820ccc05c88270e8602dc45440bd810a39f4469833d29b21be419f8341088a067c1f181970de212240968313024e34fc2458734817304fc43384670db603d46b48a63102202e405e80108e6b0ccc19f88fd120a23e44798dbd0e1e06c409f8397043a2f84418881f0e82119c05c80bd01ea1cd46b448d3927e0ace19e94d90df20cfc1a08445033e0f8c0cb86f1091204b418986391a7e122c47e88cb120a23e44798dbd0e1e12e41cb890b0d2e4c543e988430b72234c6d181b705660c9249fc4b51195246697e84ba912b00b40118029003619ba3d8c33d067e0d04899842f22491d9e881842f21f1142e0518e2a89f30e5c8f6412d867a0d0422588da810b0d04042825b025a34fc3b384f90d9a10a227cc50b09f20d0431b84288b27192c344412d810a096c016801b1c6e04b2280c1af027e058a096c5930552021412d850b09f2498c30886cd0c6e36cc280832911ca35fc4bb897f127e04b43d887cb253252b44bd84b51231141e34b870b0d7d1406042859324c61844366825b0a1613e431b8db30552141c28088f51216236c44a809511ca0bac46f4db38552096c16288e51afe23e444a890a9aff0cfc1a092fd095e0c2a44ac48b08c251d444a84b511f9225648588950d2e23e244ac70b0d7e232c44a87d52959164e042850b09f2141c2808e3f11ea142c12d802d04ae0b5419e8d7f084236cc7338e8f1d22164c7b482671e813a4619e833f1ffa099c8694e8fa0ca099c7e24e67867a430c1338fee9b6710bc733833f0682099c7a28ff32002164c7e44d7f8a16096c016825705aa0cfc1a08d7f1b6610bc89a8fa1210e164c8894db3867a0cfc8938f91220241f42c9c093077a00f429285931b6646d26bfc33d067e3a3c291826921a63da48328d7f218536ce6d987d89d1f10bc1348e669aff4dec6bf87d89ccf0cfc1a090db1eda41a48638093077a164c10b8377234e4d9a71fc085067a0d0473e8e3f08423a3c1348e669d1f0cf41a090b7085e42c2741c1ad0f8938fe19e83411c7e099c733d08d085e423a71fc33d06823f542178fd28ecf00b400d8e36810b1d9c71f81731cce021473ec5070a0213e428588f4810b38fc3b38173124a09ec13a8085268634fc84590a90cca2412042c02300360dd4042837706fe46bc776408586ea0cf4011801b21360e140428eee9ccf006c7338275190139de32593a89ccf399c9a18e67067a0cfc1a0845106ee42ac8568f61216214942f8928726f5399e19e8341213e10bc84d4e3f8ece498a6ebd31d27411d9e21088d704ee0d047338dd7085e38fc7af8fd1007a567c08a87670eda201c3c59435081538fe7338e3f1baf0cf419f90ab21363f4c7b080450a4a375c91a81149ccf0cf41a0909f215a38fe1bb93429c7306743804e3782e60492711c64b054138768c187d926f5385601e8093263d37ce2928df29bdf3e946f7910507863dfa704d3a70c6d37be1dd8dee915b382407088ac9c1349644564def87923e52495c58b0776169a456c8ad09f2140419e892b22ee3c6a6bfd17f247534660fc904a925f371499c492d88521b34212492b915a23a2492c02d00360492477c51d292522be28e85a70f2e21ca456c8cf115a23944978da324fe22bc1949552915f00b4011802900360bfc6f788af0cde080c49648af924a168c49548ad925e22bc1f883e5067a0e4c2a888ad115251fc47948ad867a0e4c4978715115e0fc41f2855111e616d42ee88690ec2200c477892d040622b40d980b701b20f546bf83c3222d24be19e83930bd62402496c33f1e1e3c8c1dd8f2a915f0cf41c985eb120223f438988af2a424e644728235115122be389833d072615442f588370ebe21942ee85d90b5e16dc2da88af07d208b449748af867a0cfc1fd8d1907c624b445780af0b42168c0da80d922f60f24882453b8a7654a26f7c33f209a3cac7d281f91249377624694d29ba705cc2144dcd836a45c426a4dbf8e1a02dc2da855d253d36f626288f29b63081cab34dab84c242f26c5c50b09f20d042128d8b0845368e11588e49b3f00b400d8341084a108c31781248ffb4b8c3fe88669b1f1c9495c4d8b824218da6bfc0b7077a0f2497191f92721354622995429a7f1924a6c4d238ec2035a690c0a31afd34662e5833d067e)) (q (ReplayFast.packedGroup 6 0x87c0a381d911460aa416883f1114f23cc4c088e09147229446c421f828e086c0ed82f904760c0c18281d909f6140c10f857b11b622944a0893912924bbc487421f828e086c0ed82f91afe08ea0eec8a3118a076c0a381d90436071c01081c50a060c0c17c823b01c23b5caba8d0f118609ec13e809122a2087c49c894f01ee0b0c1b881dc843f051c687821f038a3b5c13e827b03b2229c16180210a0607140e3814703b2343c10f88a701ee0dc40ee896912d6244c2ae92c683bb343c2c6814703ba24040fc88c0914f24ec48795551285228e46281db038a228c76b88fb060608e415488e122760c843e98761028e229c47380751049231627d850322ed23060e38ef31e6a3b0c78e851f0be603ac19b9564914b071c0e282c31c45228e01080190472020a0edc021038a230448f832903b6051c10d823b11a200ac0138509003217ac1f583b32aea230c33783c9078607ec88447399172254c4b288c712d9076e46088db037e08e406884c7038a071c6c5891f0652051c0ed821b05a6192c39083f12b220fb4aba8d0f1186544404895ed09be1a14363842108360f54185915105aa46dc9f295890f36567c3ab87391992228c2d188a49183247c19488e1123e0ca447f8970917b230446288bd089e478a4b8c2a9028e24fc19087d30ec2229c0fc882491ff08e447f891f05520ca449f83210fa221940a380bd0aa2157c473891f05520ca449f83210fa6200c07089708113022418549718056008401381c50032230caba83e90cde051c1e583c311324cb44b84981a3c626044c194770aba1f026c5cab7123d35d60a380a3262d247e0a381d91aea24c448f88b31b1e0adc49c82fd046e0bfc4878d8b1285363e6ba814703b2247c45981c51b1e55846cf890f028e07640e28987014624f26d1c1fb1fd1367e0a388b3016a0bf41848939017225226c7c14703b217ac4598147043608ec4a182fd05fe243c6c5c9490b0624f248fcd75028e076411a893912620adc0e28d3f046a24e411c89430e2a0c8c3e88865028e16dc48f4d7f838a34fa6bac1c7038a388c4938d698472074c69fc0e11dad249e0e381c50032008403f8ed709f6388c4934d0f838a2f86aa69556956f0ca416448f791ee5142531d01703f641ba4c3cf4d03f63dca0cdc19b1c711e4e0e381c50f2525ce27b8972930b06cc19248a9857a22a227cc49309f102f62db80bc92ff0ef4b0d45fd899617f24bec6a5220d25ee0d995ea92f302dc97040dd8a92037223ec1b708f925de38b957c818f006c10d8147018d25d60d8927492e713fca7c468f808a1a3a4b7c2b929351b560d9875b0ebe48043e888850daa0c924abc7d30ec24c5a4aac64b2b4d219e2488866929b098c9eb494b922212744ac48ab8e164edc97388aa928f087c41f493faa7a238246dc23909f6140c1f8857c91a3008400c88da828f23441168146924f140c492c5eb0af524762ae85dc91f707141948ed691e714340e384fb0a12071428180f711e60b0c47d48f3838e071407b850d09f614242818e2311f5051e0a388d111e624741fd491f8aa2177248ec22f11a1245e05b93a2922b40dc0fd90f2880706cc38a8402921702dc456490583665452480c9270abe261247ec62f059123e615e855d0895051e46888eb045e051a463c0751159230e0e288bf9b62558a45dcf4d03f23aa20a3c22b045a051a45ac19f045112269d382d287ab143427d8e08828f142447980270766051c25a888c828f142401383b3028e230c4b9895d123a02dc0d980a301b24be43ad86d50e161fec4c383d511f20e5c4be41478a12009c1d9814711f2122445d88c7115622dc2da85a325e912262448915123e24442d187a5836656ba244c0a3035a12242da80b70f7224344b1448992ea4c1c4aa4147828e0bd424487a5014606b447e897512de1eec4aa44899176231c45f92d91155051e48088bb117e22ac45b88b5092a12240a392d092031e9405181ad11fa25bc4aa894b092a1c54aa248fd8b6a02dc3dc80d912ae4ccc3ad47a5922a245c48885b5016e0e5c0d987a525a123e6254888c91e703342e595b491d300ac0108027003219ba472c3970ff9237e2da953891b70fbc04148d78916363a469c49b2611233e39391da89a3055426848cb8b8a08a2456c711274522a62ae881e912b0d04345864b0591209e00d862b0de2572c693481f836e16d422547c798a22c1424b8c468f6714cc28c8ab68f63191c2a747ad808603b4a4583488f532f1c44c8bbe8ecf1c2ca3983228e8712ec5444735893a226234ac0390fdd13460e386af05d112260d781ad116d119e89d832088971c54a3e44039c8654521f9c52106910d0638f8d74867f1c6495e433d904a4c0c44242879dba0a1c76443338b461342180c64b05490bde34a86930f050ace8af8f70851b44fc7ce910d07863e1a125c3510806489a096c70d0f8d02167e082631f9900b63d4824a805306d4926402390061f241cb95a125b5006e456802d00360d040428423084a04340148341010a008c2128d3f0242362c0118d3f067a0d04225808508460bdc308812d0602458a096c33d0682008c22294d9024e18e469f844b0566251c52b894d047e04b414642b3867a0d040118445024e112c46d88d711be08fc923812d8f661eb47274023810a04b40118979056612dc9d28d8a8567) (q (ReplayFast.packedGroup 6 0x149c3408d90862b1f4443287070b6e4bbc9e283150bb923467bb82631eb923361358fce9193192434448c3910e1e143c391750e624d5c14288c2918f1a5c24b8766918b574c3739220914b1c4c2ee4753892e2292285c49b0a150c562cf85b7036a19bc05a8713097e0c543e987cb10721d84900939909aa036c06c922d04461ad4019838904020244299883f0cba1d4a055d2cb015636b2461d3dd0ad1230601088cc89f34c0427c48bd8b6e112a45cc06b233522de2ba856f010522ce05191ee91631c1c30c82b90d7a4c2ca3b4895829605d22bbc577112922ae0eb92530a86027a453c40f26fa12b4a7348a5827e49ec41094ac914704fc0d8846a8f3f06d4927479988864a2432682548f27385c1ad474985ca0c2a011c4930b6a008a39cc7070b464dda353c4a709be063c9be40ab81b603640288033012601f4a4080aa8cdf126467045458a8a56f2304c2b7247d006e00d963c8bf3006ca1745c780361a9a2b5c01b2c5d143e00d962282a3006c0a8450d80364a8a0a5c01b0295142600d95a489a3006caeb4489803615aa16bc01b0b8d0b2e00d9128850f006c93941dd8036486a0edc01b23ed071e00d918081eb006c8b640e9803645aa05dc01b22dd00be00d802e8107006c287402d892616d42d187070d2e008c44986ba8057392c52b40278c1211bc20c402181060084142802704fa2ada013c021050a020c19482d100420a14041802706062ada013c08303b6071c01581c50032009c01680bb0e923eca05dc6590056071400c894d007a1d2479c402d8106076c01581c500321d247df40278042020c0ed80bb060a0bbc013865901060ca447088dd120e232497387cb0f7a00b49d040bb850a2ada016c0411299009e39c81c7038a40b47ab923720ad00860ee802703b607147aa803d038e40ac0418659004200644a690570d0251acaba4027838a071c04181db03ba0a1c0158019004e3d2c0168f39024a0c240b98f5101763d5c35c8263126902ee041802100321a04a3588c2805b076c0e281c71e960774041828704c22352013c1dd0106076c1438ab7038e0ca41658027017600f4016815901d2098403c88e881d307147d88e791f6d00b60e281c701ee1434015862b06160b54268841901d23ecc7d88fb927ca03d42fc802d0f3103a60e381c504c240548db90248177020c01386810c222adc3c98127065200ac00c810d024a108420f848902b207240418329127e0aa428483cb01760c8447040bb81060aa40ed802100321f3c3e987af04da02eca358d0e8177051c18a81c5012239e407493e71aee40f412182d70ea20cec05d818a8a13076c0e2901d1cf24102013c1db038e00ac0e280190e721424092830902e6241c01386b904c6409a013c02b0042009c0e2801920a20f2c3374739838e07141358261205914260e381c5295d0b2e0ee808303b62354143c25b114a0a1a0eec90301060ca40ed81dd0596096c143c27b04fa22ac14388a283bb020c19481db028e086c0e38021038a006407b81dd0476173c3cf825b060609ec13e807f1156228c2848739114e028c46448a3838e07147a58f3911463d5a455c1c7038a40ac7de9057114703ac451883a914f071c0e2851f252e1e143c487a70e76215480a95591f61228e2f9942c8a13020c1948147043608ec0e285eb07d60fbc46185092ae91e7e8be80828e7322f445b450983b6009c28481c507661ce41e183c920751ce604183290552051c45c80b50e71077611c808306520aa40ed814705a62384453871106461f2c9008ded07da23c2041c08303b6071c0e288ab114622c481190171e9a40dc3cf81dc91630ab415a82b114ae0be44b048ab810607146b448a3924e020c0ed850d038e13ec0e28945114608dc17c82ff1286074c49886370aba40a413182bb21e9228e0a388b3016a020c4a281db038e071449c82bd03660c8438890231e9a40dc8c887cf050e1b8443f82630cda081c45642878a3e00f44989297060a0c0c17c82ef0f1a1e244a4890f127224dc3ab873b25ce1f2c3de9311050e034411c8cc90b46250a143c147043622cc11d80a3043f173c42a4083838a071c711808311b10776445902e8107076c0e381c50106077481190171e9a40dc01e821f1992091e1e4902e843f1d443ab917f0f1a091a0eec083055a0ac40ee823512660c141818963038a34fc11a8911028e08e44ae85b70aa2236c4a5948f12b1077645882f9116d020e06881dd043e076c0e381c50406020c7658ed7050e3b643cf88c507163b4c76893bb1d9d020e102821f03b6071c01081c50032020c1c8959b2052407c829838d0f3e410c9dd9048843f076c01081c50032080c1028ea51fca3d4a0eec0d103b6071c01081c50032408c80b8f4d206e0774041821f20651e7e3ec87e322fe1e3c123d3e5047e4a5a10fc391071a40d4818902f0a620cdc9dd87d922fe358c12393e483bb076c0e29037202e16347a6803d028e02d4766820700ea40bc1e487ef115e1c1c3cf41db83b60bbc0ed81dd060a241a0eec1dd046e077411c81db028e0764181821f114a24e448788b311561f4c3b08d751279087e470890303b6077411c830311561f2c0e381c5043e03dc464870b0f7a051c18a850d09f6142428188f511ba130c31e8699128e4c4210fc14703b223620eec1dd03b6051c10d82f90476) (ReplayFast.packedGroup 6 0x1f410c87651bb633c46cb82db06aa0bea2fbc6ff0f561f943ec85f7130601142928d328bef1fa440c87370fda1dc437f842f066e1eac03e86df098e132c266890110ee359c67880ed006a044c028837f0022102c2048aad15463eac1cd85f70e1e228a43bc21904b609ac2918caf128221dc69a4941806e1fb43c7894093071fb43c7807d04321d9412d86df030604340b980131c4e331c6e18523006e342c09583551af225060fc81d0926b0dd437a82fb128633341c28e02920f32cc666896505f619843d948d59c8e34c44b2812a8dff1d946e786ff1aaa1b7c0c181730f56336c10c825b00263474708812b12ca0d547198d8712921eb60fc89288f571d9412d86df03061eac3d68dcf1aaa03f40b9894e8f5b1eb4118807d085208c403e876504b61b7c0c184cb099a05cc0238125190203946ed8dcb1b8617c4291804508161cdc3ef834906ea0ddc9a68dc68f5b08c43b2825b0dbe060c26584cd0f5a05cc0238c810026373c483838d06d91eb63d58d5500fa133449b8cf7085e0e3c6a347ab846201f408684288dff01f41358e868deb0dd41c1894080fb1bfc17d88d500fa0dd44a08383070e336a03ec6ff0eca1bd417d809f11aa07ec28c89830f5632ac68e93e1241601f23d5c1fb0a32267449a8ceb1a961eac3d680a3275d26761e4953a9307331c6858e210cea247e8e5807c91ab1bfc04f82fb03f61b7c0c1841b11aa247c6858e0d1c22260c2798e3d1c42380c33a8cb11275260e46a87651b861b7c0c186ff05f6247c04f81fb0a32138437a80410d9a096c6c8865912a74ca42b4491f86ea250246ac6ff05f623541ba8db50706247a46ac6ff013e0bec455c1fb12511bfe49e82188deb1b7c0c186cd084208643b2825b19ee235469c43b7884232ba1aec385125101f601b804f03f201f2118c6df03060ffc20d841d126d08661188df7046208646fe826b1a7a096c37d87651b76068c1ae82a526de0b546f08d9d236e34121aec2311b3a1b7c0c182191bfa09ac69e817306ba096c2a183b7043634146fb93390f361f840eb8e9d034e068c0ca819d1bd64eec6f043b7802607c21aec231043237f4135812b1a09086611887651b76096c36f81830346132c37d84c9099a180c10c82fb013e075c1528255004a007c36681fb06ba13cc27a8373076e37846fb8de31bca0eec1bc953a86bb1bb437d8cc2843308c43b28dbb04b61b7c0c1852704321b346c842198462132426587651b7651946f38b111a7a06740d381a3032a37ac076825b0dfe1bd437686fb099a4eac6f0804312a60e3c6f1842f06ee4e543ec917f0fca201c49d840b1ae613b427488ab06ba4bb4003821b043224241c8941684330b5410c8d9c92a7149436f8183098e132466083850f5a056425d476584c21d92444c9a1133a113c4d24765847a08c43b28d3d19ee24f4480401380264da23b2c6df0306108411e82630eca1b7c0c184211c4e14940b984c7099212ec3598ea10792222c3ee873b062236e2118cb1912a62c5c58886df03062c5c20d8231130607dc13384cb099a2f3c0658d4f085e351a118c983055a0aa40d184cb0df608c40eb82a514c108c658b861113060adc36f8183098e132c26484cd0d9a2ab45558aa314f22acc34b87090d7e224c444883924022c946f6899d046228ea58ccb11162f2c646018b17008e096c64086df02e6060a58bc98304d2080c6784983962e260c58c4c0384ba09a46ed4b17962e1b7c0c1841b099613345888bcf0196099c6aa8d4f1a8e10bc5114bcf84ce34d258bc2a904b61b7c0c181a30df6075c1528b171632106c133825d19ee35546a78d390c06095400f8d4312ca14940228d4706ee37fc49d4b1984ce09a46b34b179622260e4c18b11162e09a4713892906ea0ddc4a18e46962f2c44086812b04d234c2588c6df0842060a4c1c2691d0d260694081f292e32ac46f5496d84ca4a124b5c7a70a7125a64b48043007232ba4b4cd43006a331a4b2c4cb099a15041b9496381c2509a4b0c239010d2576317868892b3287415b8a729293252466d837b1c21254e1338d54929f011c092494b85d20c2a4a4c37f06ee331a4a3c5430af92516270944a9287132c2668152928336d426584cd1c22380c1c4934d198d24fe0fd953a927b1a045de493b885e474a49cc03d27a924de26484cb120251944818d4e8c3f148c131861e926b132c2648dd928ca39ba499c0250831249e0758dda923f3a2c719491180824caa483cdcb085e371a3b2cd3104c6340236fc6df061213243b28119126d1b7e36f848b0dea1bb449a89108dbf24dc3b284c70992247c48882ff12622c5c49b8933120e24e436f491f926e24cc3b284c905fa0c2448f8c67292a249c49cc44f194924de3b284c7153524d631586ce92670c1418189109263543c57845a58b4a29d2493d39318f5247e601848f1815244e5c3848f16fd046608c8a9892231d9426384c9121e31d463484971625243e4878b19091e2c42487c491093a31ba483c765098e13245e7490384d639ca480c9011ace098c69c490184d609846ed48ff8be217cc47dce0d2922370a3b2c7651c420f2c6854765878a0f1c69546df8eca1b7a47ac20504063c92479c27d2c7123c6135950691cf005490448dd8932226246dd49d25112366553844f15451e6613b825482631e64098844491ab)))) (q (q (ReplayFast.packedGroup 6 0x241e491826b04c242e2481c49d091e2c0a47fc6890c8a095247dd37326f103a625780e891ab0e9c355962907c522e637484de90eb1c7425484de90e31494a61486f818e08a23d6c3d901951eae034806503511e7e1308d7a8edb042430694408ecb0994a00474b8176047c8e1470184d64d0a37fc6490d191bee05b81b50ebe21949b188a480f701ec45c46f580f64d522a2c07b0a891bb603d95de84b301ec12c46df80f658ea02dc07b00b51a3e03d914e8c3b01ecadd460580f6181230dc07b2bb1181e03d95be8b5b01ec8a9458f80f657b2270c07b24b5133603d8606820701ec08144cb80f64cea264c07b2479131e03d925288c701ec90b41dd80f607721dbc07b0b590e3e03d91dc838f01ec0e3435180f6463207dc07b01f50bee03d8700835301ec0d44233835e58ac93b423180f6181472b41a789a21a220d1c07b11720dba04fcb2d121d01f628b834880f701f404f8375099a132c03d934d1c6636d44b182fa813f1eb404f407d813e01f41bb87ac80fb068c17d809f0706163c04f807d03f60fda0d1c4cd00f60e442638c9c833b0184974418386fa198428a842f0c36319204fc09f1c2104ae94b803d27d503ce2268a4e813f027c03d8375254d027e04f86ed098e132c37d80f315621a2409581830dda027c37d84cb098e03cc558868500f61a2409582c3254235e4a0b8087099a4d3470184c918822f9c5bb842f03b238345d684190466065627f84f70af9060e15486df1132069a095c07d149103ce07984c7099a2a94079809f1c4e23fc03d807d0dda131c37d84c9099a0e441c682fb0d0a380c28a8661025632442c28399075e381a095c3370c3a21bc43a878110360d4422a40f3813e01ec37686fb01e60e4434240f380f60e4404f8e2711fe01f426682fb0a2a198430e88710e622514553809f1c4e0bec330807b01e603844d240f380f601bc36f80b70f3d027e03d84c7099638440798ab107221b7c0c184211a86106c70680ed00fa0bec04f851903f64f2a079c6df030604ac2108d430d0203ca095ce111bc2131c265812b1562065417d809f03fe1ffa0cac39100f504ae31786df0306106c706807b00fa1bb426586fb099a397c52b868d071e380c2178a4e81e7384417d86f509c2027c03e8659122101ee03d8cc700f6336c0ca86df03060674678866502561074079419d808a01ec0ce807d0dbe060c20d8cd9272a1f8c3b88115076d04ae03d8cf1033a33642f8812a833b0dd403d819505521bb426384cb0df6336c55881a30d1901ee0ca807b040601f4118819d07ee389c0ca820300fa0fdc29193b30dfe01442314231832a080c03e823107ee384203dc07b04620654101807d07ee384403dc6df0306106c0ca8203006e01f40ce8b1107ee01f4706807b1a861d2c3b6811480f701ec67384628bef0e1c3d54195832a17da32fc7870e6247822fbce110462336c01b85f70f1a1f849ca45f780fa50c2118ccdb034651c417d4195832a08c20d1c375034504ae6638045025503ce30885f7198e32bc21483ff0cbe03ca2fbc6ed098e132c37d83751562068c3424231998e1eb41bb8934832b0654118819d0bee1d94347827d00fa389c6b384290a4a4994a4889268d1f01f413f868e8ecb01f426384cb005508c60ca85f700fa131c265802b032a09ec46a8765033a08c403e85230dfd08c62fb82310dbe060c20e89690bee067403e88fb2686350a47dd21f050a21de19482d084631b7c0c184cb083a52441ff819d00fa132443b8d6f11f6148c118926505f603942a184190bd6240627b857a8ecb067403e84cb099213942f785f30be21d9443b89010832039493288fe92031d9446ac611085121de26584c91c351d9636f8183083a09c46e545f78cb2067403e85f70d0200dc3b287ad11fe4f523b2c07d0d1f4d0c71345f7833a1bb437d868f0d09069e1638a728347131c2668d6c833b131c2668375071235b417d4195834e068c37684c7099606540ce86fb198217dc1ba8deb15620dfc34689431bc517de3b285f68f5b01f49a147ab840e0fda3b2cde100fa1b7c0c18525251e379c20d94911bfa197c6dd45f78bee34f237fc03703f23a02347c07d05f6027c48f927c8bef1b7c0c1807d084217dc6f083752685197e290896c8bef069c0d186ed098e132c0ca819d0df61a244b842db8be2358a118c07d1b86373c330954884334ba4117926c825701f466391f319e103ce26584c91976519466c407d81e608c403e842881e71eac37f80f304b61b7c0c1893502e6004c03e812b19e2331c4838523008a3112095c7ab0dfe03cc12d86df030624d40b9801304321d9409589651b8e380c1aa87ad1af904ae3d586ff01e6096c36f8183126a05cc009810d00fa086437686fb05f61a14095858f06520b34142935722ea342c34788d481e71bfc3d5823100fa08643b2825b0dbe060c0798dcb126e240c66c817300260dfc7068d1702560d543d68d8281e71eac4a487ab0dfe17dc11880f305b61b7c0c1887702e6197a16dc2fb05b6331a43bc5f70dfe24ec11887ab01e608643b2825b10ee004c6e183551af121de2fb86ff04621eac079865f80fa389c1358d4281e701f421483771276096c36f8183021a05cc009887706ee10bc02293950fb2201c2f8840b01e6101c3ef8819085e131c2658aad14123eac32f8c9e90ef) (ReplayFast.packedGroup 6 0x11b46af4105820a04046a78252970b295c5c28b4d0aba2f225c2c5612b6d2e0e7278c771706156c5c2447188e21062675cb11076929a61568a6885af47943b1939080bf011c03f805d00be392c4a7926b11820b249e9864b292e3bcc316862305ae367c6758aaa9de7570c29494cb0d0a1ec41f1915b0846183420c83a729ad3b7615b82ad14b53b4615b8a74962316545884ecb8b1a25923d9c7b30a324ca2764c959149134766aa8d1c9d6f32441644c6f8b1e31ba757cdc3185918a631481dc9d5b532c390868b1c86163c1644ea5856a2912750d3d315553a7613593de9d27340c1e48df49d23457c7b34e8f9d1e43341bb90d69d1f0df41c190c29ccf01147334e8b9e9601e48154c798ac231e46104e8798f22daa740c6db261d29ae1588a6a9cfb53f41d983b10d562aaa73cc72107f520f641e8b5a83cf28a40f38ac09ce713f427a857c9cdf370c54d4e67807a010479f4e438de21b9c3424b159c862c52480c4ff1201397e687846295a72b4c50f4d9f918201fc6cf80829caf341c1fd4e4f96e230c42ae8c2e9af335e450e4c798abe156c5b6469b962a301c638869b18f1392e00b92569c8f10ac21484a70831390e63c8c070ea631aa4f0c55d13c138fe9a191149c73442471c93428743145c1d04e3da0be09847e54e39a166098480243a187420d22673c37f19cd228e24888a2915f0f244574e378a3e0c4239cc4930e711e6630187989b7b1c549594973807e39e246ac50512e51c3e3058dbc8b871c3438742738b86235206ec60304e501ae03580dc898f075c2634e158a960bea206c03908190ce619c8e14915f16344574e338e1a4ac230bc70d0c2d078638281e09c571954a514e27819e06a2710cfb704c24092143c8c1050d386e1418e17a7da10a221fc43f18113846214842b095e1062706ca7d14a60adc5134e099816127457840f58546538c07a4d399a72289a703ccbb0615380e1d783b109fa37f600e81f09bef0af45204deb857a2a9a6f3c4bb08e210a26eeca7b14da29f45198ddd14ed24b617a91c1125937961bf90c29bc718142234d059a0a2a7a6f0c9292191282e5058a7c9bb72e049ad8b6496ef04140d44b5f96ee5602569ca750562297a04fc09f15a52d6638f868682532d3c5c38b5916be04a45c24dd99df20f247834aa998e64d6c60448798e162aa443c4dd38e0a18643364ce189761074307c5c70c1d0a1e1438ce082570f0c0954cf799ee29ca6e7cdcb1d5e0eec75b4dcb87920ef47934d0f9a1e10aa6e3c49909362bf26e1ca85089a2a5a48dc91b05f536f617182529b77026c1d84db98f5607c26dbc74f085536d6171826f0d1d36ce15b82bd14ad36c6a4e8ed69a3355ec1038d189b3f01843d84d9d8e220c8a6c8c20f03ee36426cbc51d1b6e169a6c8c20f03f232fa6c7d2111df1362e87382071e01361e10181f71da5360e0eb81ef098f083c2634d7da41a35f2369d49d0a821b4c1b84d7fa386047c6ba4d7da93a4e741b54c9fa40a327a46dc8db01ed16ee2de85ba9af329cc15e8a90920740bc1008ef88f8f1f1c4818b0b0922312a5bbcb7d16ee12745664d75832e027407a4d6d893235b26b9cf031adf081c8764cb5996a47524b4c4c912d107660ec8dec95a72e2c24a8ad29adb127c5694d559aaa0adc15d8a809aab355452b4be78ca22f9a6b4cdd30975359e81781fb2199355615e8a469a9f0c640d44d4b8c5657226a3c0fb020610a26a1c4fd06e514ee0fd853a9a7b09dc6c84d39a09e29f2698c71f0d0a1bf46984d359726478c5b74d318e3e1a14b0b8d3085e310ac178874e9a670e5cad14d318de2181a695c0ef1561347650a8a1b1a2f0ae45154bf1985a30cc57f849d185a4c245f84d0f804e10a2685c53f0cad04e632481389a0b2a84538812914bd34065f8935b185933de2298a8099e30e141bf9156920f241c16083851d79249e5138927144533ae2cb83e299c316640414415882a12ea354c6ad0d5222da0a5c5430f56052a1a8c01506a119ce38686728e1f1c3c3828c968c3b149c362861c979f0ba43548bce99b7186c302842899b31be43758688999b1504af14cc7823a00ba660c6f11981330e2688684998316643294cbb8d5e527a0a7c14f0352040417445bb8b76006ca794a61803a2982659c07b06e132be3d581ec995706e40ba45ad898e16b2596c6c71659319e633956f070e54da652cb6326b62dda64fc16b11192ab65568fea993b3cac88b83872289324638c858e990306d4a294c6f898e07ca633cf791f060e047554c65852e0bea622c1c305a20a540d44131a3ae04c248dc91b0ca2020a56fc49d15bd300e85382611ff12f9e1b1854e81970f9c0654bcf8d5a020a407d38f101d2cb636582fa964b54348034b199e7e3d1c1dd8f4286df15141b746538ca6193c0414b178436051c2e485c50036532a588c59705f52ab61309096955719e433f82fa95470e241be8eac94c3009409c4a4fa96651ec78a83791e3d260e7d194f71efd25c606e8392829707cc0a580f5035125b637886e70d0d25a609c81a883eb131c0fa4965a4923322085c199033e042a4a4c1db0d9d251628f8523202513c601e84f0928757fc22a49419032115249bc01b034d24d62c591a2924f113450e4923899a095248fc5e30a79244613e9460921f565419244878b8e121a095c0930255)) (q (ReplayFast.packedGroup 6 0x287c178811d024604840178e1b0c9a10441828ce10342133270dc083297a0eb47c342f19c3652f417982f08c4f17ac2f283751f2a2f9c31a86270842106c7c44f958bd6378676b87ff1bc13e262f583751dae3e246f087ff0dfa58c271cce3d1c720d243ed87310ace14cc7ca8f4c9f13230404185eb07ce17b41c983751dae287c6f087ff06ca3e4c7c48b1129793e261178239118225c4a5e80491f1206a404c80ce9f2708dc11c81710385378e7118d8c999b225c7c9450f999a020c2878de29f4b3c241358ebe9f43265415e89a49bd737ac53b4de5a116098c868480d901a379477c42af855e3a927ceccbb0975331e9448cc69e3f18bc6c6ca451e3e363276fcdf7146537d6a9d90c8997f405c0fc8ede915f003c6818d9b1bea22bc65f4157803e055a21dc40f0876353a7cac3c9206d334e3328cd29f27129c9184a6b950629ac5164f919c8e53b41184f7f898e36e22a4d5e70a913c2e1c48f0a9ed716d43374f458a8232ca768ced11d513b760fb8ece9da3081c7b945cd85f613842e64eaf840240da756d3052191362e6c395528a9352d41b5920d0a920a920fed55103fa362c7694ea18b963a824aec64b12b907f60ff81fd1e51362e10481fd209510ce78090e721920e1c8d98f012066439c7b790c9040210ca555cd8b040a2aaa750c0cd045136166c2957f041207f47a94e7d885210ac21d945a8197032c1c94157803a055c3d546538ca60a8272bd4e9230938f628b851d21e538e601c80431d7d3886547855d1521367e293857a9b2f4a2443c4d859ee63aa41008f4c99ef055c03d49418fbe19844a04a65856a2992663d4a50891330687982071e0d300e0918cc698030f2445d4aab84063ca2157ca2b055e285a544d0f704d6098c7f59483212d291676e8a4705622912534c7ab25d12356974801f0d6d21e68b394a52b85214e96f8849a33e459c22184450a965292406c38506ee3bea3d8c64b28b11d0e38f858e826b03bc0f6949d03de04d4af144a58a8215f21d0c10104ad0e3e12a91d710910d0667b8a7c83c70aec53441418152300208bc42908da10aa063d515064a306c64a405f80be0c6c16482d10c5e017c18d82d101c21bf418e8087068208ea02fc05f177a017c169827b00be0b4c12d80e1010e0e341689289050a0dd472588e712c610ac08b83ef1c8e136463b823b11aa3e4c10d9343018d045e0708087071a017c16892891c96343c16988e71182258c63b81170bca17b417d94c11981045e72b823a818f557c6c28f6b1ec23e4429981e30f09017e0708087071a23044b1805f07de4e9c11d8b17018e18bc3158ea105923b4400d86ad0615031e070808707de08ec3908e4b12c63ab4ae986850c8a031c723405f81c2021c1c68e4b12c6017c33c867f0c5e188c31682c9022e011c9348f95292e08ec48485e5071e367a08bc0e1010e0e3402f862f05924a24315867f0cf2184432c83751c96239c4b182a9151208ec2e783e70bca39f475086911b6a525c03f80cf0062045c3a1830b0282223458c8eaf09163d2c13082951d1607ec51687671435050602f862b0c5e038472580870cf219fc1c682c92512258c4738a89047617943a1830b02b20dd432c85cf07ce39f47508db5292e01fc0188117019e557c30888c1143e20341a187e30fbe1d64416814100364bb42c28d971f3a38f49f38fac828305643488659055214ac3d8923107420a542308141095e402c71c81a9094a4ec40d5887914e9203640692ed2b12388413081fb21492036295923108c2557c601880d0b4e214442991830e62158c71c93f31c791d0e17991d90e85045eaaf8a4b111a2c64757898f26863d8420d959f0f1a1e1c3b78731022e158c05185311ef12a2631782c90c5a23041178b171da22aac75085c71511017e0708087071a392c47389631e8a0b242bb928904760fec02f8e569e8b0b0c13d896301c2021ca65838d1c96239c7bf823b07ce17b4b0b830519b611c470881c31e8a13240674f7f81c208bc1fd80cd1a0e3dfc43d4085810a0984135906083c745d40f14f7d8cfe186c7be4aab84760fec68383db0efa2aaa063c0e11c96258c023827f24d6031ca6582289ebf2fec2ae8bf89e8f470c15343719ebe0dc27a2c4291e8a12ec6f38f469f3b07ec7de826120553e5603f80611c96031c46082cb04513e4e113926b19b53e46aaf8f611ed61e143d3958903f6562c3b290a482df51fc54a4169808e05bc0b486f49ec73d8c7d74a6194c20eca7c4c1511b753e1e18284ba9eff13f492a88ca9efb1ac45554f7b85220b840d44f6ba08a40649118f4e9b0b448488490791b0a3fda7b0ce6703a93d7e91885449eab189c0414f5194f2113c5404f4b82e205ac0d44471885611c42144f47881e25a27a2c62f08553d0e37c8cc09e8313cc9454ea594ae3a9450a4b7784ae53b4347410182022dda79fd0e5237a4322793d0f504c6425239fc7210e7d3c9616982c90e423c8e32586849e3f285c1558a1a9e1f05347874e8784ce2c621dcc2e102d60c2a159d15f05663a441dc8f6a98f331e47434f0f895e32aa779ce8f21752c967f4826121292c6658c8b2507860f247f84ed183d61ec24a9c51912a5395e63b8e569d5f38e475783bb077a3eb2757ce39223e393e1e18f829abf3b445254d4f96220eba680ceaf1a0131de214842b10f6) (q (ReplayFast.packedGroup 6 0x3e8c1038eb0993307bcac392311c292cd65988b3509363262572c499093e2b92307cbc111322f4220ac4bb082a183a797c203040a3cba805c4d10d1a15bc49b410b8452042c4374af795ee123457a50078c4e0c02802c2b32a76432a6dac6e71b69400638992a486c719441b14ecf899e3b3a37fc7210dfd3ff6245888c91870804461424b8676092a37dc5b50df5052e0e2814a9aff067c6bf4793866e1e4a47bc8f71ae124b6182892c8c3b1b2430e4db58de636d2407c2a9101d3fe61c584489fe745949d040bb832e067c05d4fef81224f9c92182149a6f005469b4fe5823e046c0174c958c4e0a8a220c4410351193e27f864f29d1308664a935b18412ae62468ab884ab1ba412a4db19b620e4a6fbc38b07c52e9e6fb8ba69a43126c6904fd785420a7c7e8c6e92a492bc6080825086c70d8c22149e3a9ea2bc24d5c9e31356125c4ed4c1998323f4457e4fd58b6a16dc51c4fd3844a0a9a75ccea304d63ae26d5cdab201d246648c830a9e7f459c6838f3e9833125424f8c189fa3124c57a4fcb85c20c2a7e4cba9265a3042264c16d02ce13227e2d17f22ea21b483a93cf20313f0614982e305f53ee618c82509f672a6c2298a9e8e930c2c18c874886570cac3944faf9de242841bd90ae8e9306a43a482fa9afb03dc6be40ff884603fc20c4eed9e2e098c776444f947a113c52040ff81fe10aa7d0d4a118e13e5656380a3167d325e597849f192d3c469a18f10889f113c51d4e09840e54ea6e3cdc71c110f862ad85d9282219ca033c31b06d635f4303920d06da13fc03383e094131144504493985220a4c1f0819b035113a627489389f270d346d64f899e6a07e482a4f87840e07ec76d459187ca164279fd49d03da561c03283e29dbf45848eb84249da74dd45624ecf8b861c243898c9a972b4d1429181d5172a187a2a7c6eb0a9d3a961fc92bf07e9255e6c089569d2316dc9794e7d9d9e07ec78940bb813a02ea71cc0910819389e0fc8ee087c306a417383a084a70944376825302020f84a764e1b9d4208ea695cd2b2a29246e374891a9bd715742ec4de18aba47aa138c27128cd376678b81f9208d246e37886f9123511ee083847a9aeb028c06b4d6f8b062e5a486c5b5121934ae96085d89a470b1c02f42558de21be437e891a820b041412a4cf7877a0f2489e4ce1857a283a326c64d0b4d33069198f1507963aaa633cacb014626ca1b8c371003a007c67b4be78c06388a5bdc8b506012d961b5836d159f13f4a1c498393062b3c75a83831d552b3e1c283891f05293e7d0898a8f2f203478087972191261631991c892e3007c067810092af0f740d448af87b222323ccc3c91e211e5e1bd90d48ed73764754426584ca422a326c797068d189e0cf8d74850f0a1c31383c7079243ba313cf75078a3dc22feca1f14960aec54f42af835a26820f1c2af03c63a922b3ca7314fa113453c454595662afc2278ac488672a5497f8a36813f10cc04f85eb045e08dca4e85450ace17f478d8d788bfb159c2f5809f045e1514a4e8135046e10cc0eb82391af22ac452783eb2b3217f4312ca2308a228aa2fecfa11bd63b7c03a8ded2b461e8c1e18d228acf027c117949d0bd6159c8738f0121d2432486a80392a962aaca0545f7a19a081c77c45678bd6027c117949d1de6151409a8433156228741f58a85198252f47688e031bb20f2c2538d6e8a8b1c7c42092410b1e360a219c09f0bd60e4c208c22f29390bc617890e71e020eb61c390c883fb18943188082839f10a421e8e7c813f073c04f871f0bd62104920858f0d1608dc78f41cf813e17ac11b822f0b9e10cc76b85eb05e2073c1f78a1c839f1c7c2f5868d0c921a2c11c892714360e4c1f3862b143e0d3451688dd0e1626ec5a18b89130a53c497f409f846e073c44082390bd6027c1f7872523b63b5c4c595991af20fac2a48c67014627ea0e7c09f0e4a476c2f583ef046e08bc2e78ed7086608e41788a1f16f62d8c4da8b3d159a028c38889571309027e2f5822f046e027c0e781fd110235e4aa78f1b0a920f646f7959883fb07f46958880839f17ac1ba809f046e08bc2e7955f1dae3474440825b01de1ffc71f81cf0ace14cc76985f7207d073e427878f039d027e2f5809f1dae553c8738f0121920d461c3892885e30bc486683891df10bc61c183851e0904765c08b65159e2dfc2488898813f17ac1ba822f013e03bc6f0409f8bd60474294811d0bd60f9c2f6839306ea173c76b809f143e15142fe8423115e10ea04fc11d013e17ac1f385ed07260dd42e78ed7143e10cca5e88af0ffe10ec17884291f2625f425c83b113ea0d42178c5eb07ce17b42f28393045e08e4460836517ce3e4c41782fb123610ec4b88d6908ea0eb4713411d8bd60dd408e84f51dae287c20882f08bfb24a474844119dae0f9c1ba85cf0842545ca5e8e390766433c8178fdf1ece00943cc876b00f104761ba811d0821151650f87ff1e7d10462f58ed7143e0bc64948287a19e432c1e58f6683431514143411d8842027c2f585ed0bca3b5c08e8cdb0bfa1ffc005411d8d9a18da04fc5eb07260dd41f38f95023a027c21185ed0b9e3b5c50f88af0876223204fc11d0bd60dd47ca8ed7143e0a04319825b084a103c1819343013e432a08ec5eb0c4e14a431385eb0bca0dd47ca8be707260d942f688c11dae) (ReplayFast.packedGroup 6 0x674830821b110e1e14860917f0b1a085400393f9070e42a203fd0c1033a08b4030906104360e0484c807f008e3d947ee826724450e060ce822b00bd06760ce90bf0702173c2958ef71eca43040708087047642a41ba899d040a0ca484c452b833a42fc81e85648703067485f852b1dee0e042b2d49d216114ae0ce90bf0cbe4264102851925da14ac7b2939b0f0e1cc42b286692171197e0ce90bf218240fc7b243818a32081c44383810cbd40fe03c90610b1a35b429682071ded40f628c8207281d1e8616e87a1110906767b2819d1dee339c03c90c0a01b0b0c02a4ce7806e4304806949d207a42c484c82030cea1e343a68ce7217140368608037201a41843cd917f01221d5c3f08785014e19d403a9367215140f681e8329279140f6860851f045a527485890b906fe40f40489060a07b034420690a8a01b086c806503b8a8245da806d33920c13cb68068f351e2e0e0c796500da01a0e141c39146a01b44841c4911897cb1a645f24ea3868e21cc75142d985b224120d2d4b5293a0692801c3d90725000e2fb80031da1052e112814a9feb1c443364ff19dde341a1dfd00d20063fd41df8ff098bf130c2608c5e905720ac8da5035807a4fec9cd503184fe0b3242dd3e710b60c425dbc5b50b6e2eda815c2d312733c8c164464382aa32ec32181a8820b24e408244eb89ee13cc27542db86760b6a814c38d07f93ee61d08257004a0172314c1d7041e071431441398b1e04e27bcd12b1b9e0dfc1c290f907863de27d6c4211b4d3e7e2d185d88f831f044824397872e4b2a7c5c7070b464e42790d5690fa61d84401945701b133366668da69e3b0e2ca284de3a9c60a8430180828b9b2c442e64dd7862e0c6c4404d9b9abe287a6b6c32900bd351e2c682169a6b4c148654d039bc6347266dccd929bd119601f84652645325e6eb92e6983354cc05e4bb9817a4b049664bb3953606dc53a4b6b801e340ca978d9a96cf37cc8644af7823e05d2361c54107161b0a353c6830bce1602067c4a7081e1a9c26f86f12991017602e80ce9553336c72349e386ce1122239c38508e520f65858fa315fd1a6e60c89e288e70ddc78e43f5852e07ba1e0cacb107a2dba0a0d167195e065cae1412b9f160df41c48f2080430c0c01040a996c22e245a194d3171500861378877045a236c05483e907e214a4024822d10ee0be4182826f055205041c9949d078200840958ed50e9e189c7cf43c1847228b43ff8b6b1ada37bc3a7914283eb081c6e74141aa0608e450f94030d362aa42ae8bb326b60502054c22d10ee09bc46d822d05f20c1412d823901be038c05483ed08563ee46a3412baa0608e4598938114fa031c3e987d11006219409581f50aba325a0fac23907822a941ca8e33177104ae11c94031a6a1a6a054c23907ea1ca415480d115622bdc5b380a9025612ec68c847507b611cc3d581f49f5308e451443c19f520f041e5913c9f533e641df8fac9f1744c41bf8f349c2b3acc7d483811f15351e2538d471c2935f6a4e8d7c9e1b3c3452941f585f60a5c0fa4fa3893e124c5814f9f9e860a9a056c6e101593cbe7cf9111077a44ca786c1b7148d04ae8a2812b1f453bd62d18a549de308e453f4ea79d4e01e477a4bcb97962f242d18bc28db31b643364ebd8a3e4b5433a4cf19d7a081c8b9412b825644da5b6ccf116d9373e6e78f0c88ff49c4339419b840a080c789409b87b6026c23f819a9ddb024caf94d73911a047227dc50309f615f2478c8f1218209848094c658a4a483a628d3490a0114f69c4853c97f32fe48f18c4c97bb31448f18bfc97a3026c1d94ae59e5e35ca23fc47f076914561138c6485130a2428a91210a36447a28ac5130a2a448a56fcadf15ca2f7256fcbd515be2f4265cc00f001601141c28cb896db3bc47768b6d04c60ddc8964fb989b20caa669cdef297a334c1464f9183ee410a62ecc5717fe1d4c62e4f5f88ea36ea67bccf7078644225d9cb1318e230147dc8bb2972b098c5ca4d43897603fa676c01d1a8532e665c894d19d911ee23d84229ddf4b7c1148ea129fd2bde57b80a89cbf397c7c18fad078a3ea272fce5f223e0f1c8a54e5f87960f2488d4e159f2210a26edc6811cbd02269d6808897bb2ba424d8bdc9a6b31cc7198c589723118c2c04b6d9dde098c7904b67847203440548e1515ee42248a39145228200f428f83cb0d724cd257bcaf726b63082054cca501522e445b48b8f1b3a1f062ad87c0815355c49ad8b6716da31e40544c2198f23d7a57bcd3515ee308269ac5610aba31325dcd32d17712dae8138ddb1a6a4d6c2d18b6a96f32de42d18b7c9f7316dc9634af78abe313a498c4cf1262126c57b447d88fa3ee2813cb8f1702168c5c94b4b96964c245a945778462533c20c41a1834208dc2bb82d2a04b11f47dc8a7c839f3b5445f83cb2ae9068613d8303046e017c2f583930bda17949e98cdb0a520fbc214842b060a073c9c3874f1a1e0682811cfbd07923ce2751c03f1d45400e1e283bb20053c3678a8f0d07863aaa098d2890261407628b8342990318f46404fb9836a2652499c9330769248e7dc89229f3b32ec14991d898ff44ec5014c7b9f3a0c2a59ac4bf0986131463f4b3196622cd463d50178176570a80ac2fd06060b4a2a7c6e90a9d15b62b6854d07252fbe34c8beea01f283489c8a0e9c2b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c287437180160dc26a7c00b1efd10ee005843a9a27002c7be43a180160e820b4c00b02d134160058f4482af002c0ab4ceb801633aa080c00b0201339e0058f4a96ef002c5bb4b1180162c42671c00b1a9d25a60058968965b002c596461d80161872659c00b196531160058c4486df002c1b745ad801616b23d5c00b0f5508c600582308347002c0d1407b801601ea37ac00b0de91bb600586ec91ef002c47b468f80161a3a302c00b0c09186e005861a8c0f002c30344e180161382266c00b0999040e005810288c7002c23141dd801607721dbc00b076d071e00581c681f7002c07d42fb80160bea0d4c00b035132e69be840f2b1931fe24e81b126f247fc98d4c79801653b43024c4384ba099c7ec4c2184d209624b8c00b16ee00944b84b6b836616d405b8f21120923966108c7916c502b66a8855b015922ae0d78a748557292c1558a5e90db3414525424d89b610aa07ac017049a03d23cfcfb315091e466a5862b0d4a1a8407f45338a3a0eec6e2886c86a3089c974431d82b61af218dc49511c90c662998790862f14f411683f8841f28149c68a0c801f339c63f400b863a0d440058ce3001e0c5c1078d5b2836017c6ea8df104ba310c6bd420f801e002c18e8c43294e3a6418c879f1ba9002e007800b070622ac107431986320c6c6894351801e0c741a8820f03f2310c6f9435186a2083a37ec525008a07443c687e111151bbe2c6864c863b36249e8800f06360c5c18e86ef1b210c7618e800f06360c5c377cab705a2096c137865919724d0a18ecd89062e0c742f5823b01a21bbc37e8b6b0d12375a6c4c317063a17ac11d80d127a20c6c49e8d9116d63c7c6eb4b6b801e3a4c5b54a699b1229a272bc5431cad3b1e12d826b04c63cf4a418f5c9d0713843464da39b463ed2693c71529dd32be54280751331008611c8581004100d601d803500863aaa4f0c1af284926de4ef89e1136d2476031946a8db30a5465742238b6e088a368c70d1239056e36886d881cf46dc4b98e831991034e9338d26809b024428e83350b1a05740ad80330fde1934439840d0e0e1f64069917f267216dc2ee88690316039c02681869c9f147c99e4cf799ee0eec7274e0984ee242267bccf71f3136d6b03919c8bd3147c2f4492b8a3a24aa4f1c0cd1fe1053e18c814e8def1c7470442938df20a4a0bdc06502f5194632889e281930324ae6447d899e11f2157c1b1055d0f5637b8db486a712dc1ea424b86a6092a063d299018d2a2612d8a8891ab23548c24c95a9c63252326c51d0c9923de03d88f69d4706fc713c4a72b713826352951e9acb06047c04d5986261c1431f86e499cf06b40d7899496bf3b245af4c6f8a924a22452c0db0ec6229260fc62d0aea1a2a4a2c26b2241210692088410b3109664a290131ff63d244ce8c1f2022258c12c8ec6983f25148098ffb1e92267410382051d8e35b47f64945a0123fec1c28383183d09660fc82031f7e09647f64935870e38222fcd1e70bf1241e07083f88bd30f0c0498675126a162c1e19035092e3af21aac5190fee460c3c788511ab2157c8dc425984b2404c2f58fcd1e92024428f8329293a3ffc4b18ec7047603447fd837b0792103212ccd65044e3f341aa82d504b2404c10d89631d8e3d244a2922326721e6c3f089071ff60f244394355a0263f347a489631d8e4f943cd87e120123fec28e83c9070a3a8a12cc28f06aa4fbc00f82590d0617a49364c1f9d8e258c808435184020d425f7c25d00fd2ae696f8ea12b623bba14fc6b91c6d04ce099829e8233046424c8ab8972749b40ef865297031c7c344491b86ea24a2489d0c72196106c868479184021e449ab45c3983e08dc2e14775807e1dd247fcbef0ecd12362468b9309262e02246c48d1225230e8b088fe8f2708146b34787857e24a477c889d205d110622082fa8ecb3c241318eea8e9b17c43c9465f9c4e4062082c4cd0209164e484868a8acb33f46c6452b800e012c10a821b03e10fd637886e9098e0fd2149c6e90526248a291c723058a164a138d241108231ba10fc91b088501de3138f43054901b683b806d20f601dc1bd852280ef148c03b901b04e2080c1039067043e4202138c06d20f6014429280d1239d01b67ad827100da0e2c1c690811dc6081c4ce908280db09c403b901b00da14ac2b2908101c23b8c1038b708acb01dc80d822d25d114ae7ad83c9210509c6138852381c23b8a138c38520fd01de07080d11dc607e401b804f04e21e343a6807684e307e47ad86752105087e11c854323e242141169185050a0a3c82e80e11dc609c43c287a70eca087c7e34381813e1602138c523006e075441d82631f8e41741948270843f3d6c01e827b0652087c80d827105a6417432c8381210224f44a69084870335b47718f5b2106081c83f8389133a41da10fcd6d1dc63d6c01e90830a3e09ec19481f903a21e343f08381210214cc10f88c2870335b4771893d210a41fc95d9076843f0e2483f407f80fe40b410f81f903f63bdc4b190be843f430428f821f01a23d9403c94a920c1087e85490c11eca267410f90b106ee42e210fc3810f0a460c7b290a9008a1e343ab87890e76430428f899d06ea469485a807907b2418410f83f887033d9433a90c0833b01b4361407fa18201fc77b8f65033a42fc03c8ce6833b01fc77b82070a32) (ReplayFast.packedGroup 6 0x187c2538c2d07fa0e140708cd68c3f13142608c2b18ae0ddc1ec8e2c88b30a4c09883f30a360f24697889b08b2187c353841d1a911a9e260846d1c3a30ac1ec841d1a8a0ddc6a9461f807e146c1e491b50fbe20b44a187e30f1e1f648bf929704b6098c6e891c105aa4f946d7445982620fcc149803f0a360f248da96050fc5115626084bf15690a4e22a8e0507e6226c09888570796384c1498e0b08da368422c878522fe4f9416a861f1b824fb4a32928907b2333c26c843a8c3f04c444d83f308aa381442b82931c160f2c70984590f16211c236803d098a130425f894d0c3e168c3538c8f190a13648ed83ed1656028c4f846a7826217ac70c86611c1d116641d841d1a810a4e01e84c12c1236d44048e4f1a82205c12d826304d237046ef80fd07aa0a4c70784590cb2198470c86a70b02178417d4459898612fc22c494f929e331242bc03d0a36215c70596091022202c3ce87590f1e1cec94b826304d2377c1948a751b420c449f28c9727cd215e6748e13094220b442b94151b4133a637184c102fa062436b84bf08da38746348c2b07da0fac4ed8c6b266e2dfa22ac13107e6146c37184c502fa062436b84c3097e162c1e194430fee1fcc8c187590f1e20644288e0f09e24a5c33a917b08aa169a66fc4c1098612fcb138c6088ab186499b845499a3131426194b892ff0f0c1e48e0487e70fcc70f47bf898a130c25f837f00a21efc1ac43f3913604c4290803f1cfe25046978e951cb20fcc72085fb06d633a473683852c190fce098837707e61f643f28593254e33a21b5c4c5098217ec2a083d919d20dac1c2840f186d226e44d8e1f007e37ec7208e7f06ea04c44a083f31d2a1f641c887e51c49250e1e584a0913704c428d8375098a130c4a183910716226c7078cc51c0201441ac87ed0fd21e3c39b88190066130c25f84552c1219947058ddf03aa4e6c0fc825b04c635dc3b68dc09137250c1c581310a360dd426084bf007e36541e4819d12fe1f7c416889b1c52387425083e51c6a11b4634489b86ea00fc0ce87dd0e761f643f281310a3625fc1e48d9512860e4426284c306b20d5c2c9800709ce334423287ef113605643598cdf1c3a0f943aa49438262146c1ba84c50982130c25f89431c3200fc6ca8dfb079206744bf8e3b0fb21f7472a87e50e760d5c273889b1d1211b470e83e518d1250e1ba8131128600fc6fd819d1282584c3ec494382620dd426184bf1cea33141c68e011286383a73ac131110e0dd4a274e5d87163862722ccef033938962c98ce89c3b131426084c32c3a31526fdcd9506ea04c4290897f007e1314260838b07e638743ef8e951caa20b41e484a107b237ec7444e1d826214844bf803f098a13041f989410fbe39fc726882d079212841ec8e751bf711b462b4d9586ea04c401f960d1cda06743ec87e51b2a38b41c58e69128239826cac37527ea164c734839119ad00061ba84c509863454b069609000200e44048ca90fce0e341ac8d0c928719844a193f49abf130c25f866107061154a43901c9283130c25f89409a5f0ef470e839e84ab09549c24cefa37e4fd24a0c38312820fca658c721119104c60988e9e93b3333c4af84d906dd1ade01f819c839b0e448d7419d8a3a50f2098c1311c4a34bc1e4819d1c8a0dec0e68592833b34bc71281310a3e1adc4ce897f03f2081c72e8d95033a3a6a35bc1311c4a0e147424593898a130c028837b06b10e761dd839c826333bc0708cef0262258c74d413199de34bc71283c903121b5c26185930cea50c40fd820504b636546fd806124d20ca412c8a7504c24e8c03f89d9240e04c22c9c78d0fc24d9c1c18e8486bf14c426284c303f601640e88cb106bd0c061c883fc84930aa4acc8ad30c9657420b5c2fd0475016e070805b046a0c0c522405b846a0bcc1818d550c9608b418081b90552357c02d8a6911aa05ac8ae888c80b7037c1818d5f05e63554325822d03720aa402d82490b2653a2124c1b905e60c0c068815909fe0e8410282031d6a3ccc773851f01223a9c75a825d049103ce15b80f280db0244049806c8c170bcc1d0430185520c2478d823903723c4c180812f033e192c711822d06060bcc6af83a10d6e47040ca860b07d23c7c1d784af24313c7e1018dce9e270aa47898ed89e370aa476b4f138472079cacc85a319aa2b12785c23914fe08e41588a669def456411384629ddf1ae430f4eeb83664652771cf1b08e73b8c1c184729dc73b8c1bf837d1e253b8e78590fc86db01ec1b646d98db21e4a763c6112c292e060ca864517013a6603d94509d270bec3528ce29d071c1c97842238446480c69349e18e2258cc4f04df384c24ee26f8c51f25aa0742504ca091409233646682591baf098403f48cd84c6233216ec13d05b9359e7638f76930f375c4c347939ace1e4c7c84ddb83ee08148294dd783ee08147a946d98db224541e489868db307dc1028f530792414a005c00b0db1008600580209bab002c7414dc58016531a220c00b0881132600584c8843f002c10f4271801609c20a5c00b029536e60058fb88b9b002c2e646438016190a082c00b020936460058f7a8283002c0a04aa980162aa228ac00b0a292bc60058af09b13002c7e04d5b801636e26a8c00b1bb515de00585769723002c5c84c9980163262129c00b04a5255e00589568a1f)) (q (ReplayFast.packedGroup 6 0xf6422184450de2065c2428c68881f187c13c8001083e0df40dd84c5097e31620ddc4c509820e941ec8c57019f033c37481ba874b110c7e8844486fb130c54b4279810200141e483c71d1907360028081007e0de47224131814627ba040c131000a020470c8e1f0bd6000429383750afa17ac0008527128e35dc2c085411c0233443f6878f00021a046ef81f70ce902060408e1e83771b9c65c40818102384c09880050002130426184bf079606ec39b882d094605640af8d41083e0a047058e0f08120e24072894e837704c41ba8005098a1e2c3f994431c0a19d40fd8d771c1e1cbc1be8e008103387c0988375000a06ec11c81cd04f2331404083a507b653f21d2c23906ea02043be80631c0200041d28e1906fa383a1d2c5270bce0edc1afc4e10afd09e613c85eb1c31018e1ec806313b107362e784c51c0a25fca21858b230621442f58e190a26169a0ddc131000a07340dd8cc506ea241a0ddc37504f238641af8e0512fe06ea1afcf5f12be333c70784db09b20dfc27081a31c0109e61c48e0e839b04c40028001098a383c210841b1a82382cafd880b0fe2510c70283d91c020df41bf83a51c3106ee2629443230621443fb878f0eb21b8c0be81890dae147c33a84f1266e46e2098ce1f000a073413c81bb02620d7c20783e7095212c426084bf095e12e464985a3191d12c626084bf095e31a2254c1bb04f2103c1b0835f000a07340988e132386111470f83cb19bd103e1af8005039a09e40dd8131098a12fc62c84bf098a13046418e1f079612bc709435f800a073413c81bb0262131426083e507de12dc70f827f190a315c2d18c868263350426284c102620f941f883ef06be2c3462b815f094e384a1afc4c509820d7c58e8b211c3e0f2c2d18e1309522c8a1afc001098a057c0518e1313d21b34b1289ea8263131426084bf0262320c707840f2c02382a098c0010c221b74260817d03121b5c25f83e906c238041af89dd18d22c4c0af8e130d9a31d420786bf0262465a1afc3e7000212fc1af8b2f1c3e0f2c2d18e130d9a2cca1afc3e707d2000425f815f0146384c4fb86cd2c4a27e20ddc279000a130c25f81bb06be2c9c59a83e918c2028c4f6435f898a130c1f883e51636315405189e4837709e426284c1098606ec1af83e5095631f21afc4c1098612fc6448b3509620f9c6308c8d2c4a322a0ddc279039a384c0dd84c509860f940de8c55193e05d213cc1cd000a131426084c3097e09e461f8c41186a0fb461489d101462c0413fc4ab029a06f40ba4279839a3504002827906be384c0af827f15fd0d7e13c800506be117626284c1094e2c0c61b8c2b07da028c4e9435f839a350426084c3097e311c2078e0f102a382a13cc4c1097e09e425a84af188d09e670981cd000a130413c81bd02ea0534615827f8796387a13cc4bf151906ee24580050dc6130426184bf1912318459a814d07960f9c1f48175191627b40dd95b3182504c609887bf0fd2580c73041cd800210840008005039a09e413f8e190697149c81d427f800a073470982791c3e0f2c26284c304fe38142f48c271852081c1b4962d198909fe26283d90e5e2dcc0fd8d7684f300140e6838d1cba383c662827f04f20e3466288871cb909e63c2918304f238141ec834b100e45fc6d0835f08ba4f9470f445d80020b546d48dc1048a090ca0f841b1c150d7e3c2918304f238146d080911cba0e34662820707b21e343ab917f0066131425f8e131c3e0f2c2c68d4718b237c49f382d51b4e4f6a1a5c4c5098212fc5ec8bd707e226f45e680a315c212ac70f83cb1c2509fe00084c3097e096c13f8ddf0cd249f4b0f845c839b38041a581cd0fda1e3c1af8e1e839b1314261813106b23314025804703990d7e1af83a592c633121afc0010bd6147c9cd820303f2377c6bb854323e10d2e70c93f50fda1e3c70f834b110e33121a5ce190a2600f41af946f1aed09e6b0c8da0800b34241a58cf5000213040028d0d102e345435383a504f233fc74b8d92874b001468686c30d4e205c68a834b19ea000426284c10986364c3ec9183100e50a4203840919fe13b40068da91dbe0e949d6919f1a220f6463e400590561f943ec87e90e6e346c1bb834b19ea000426084c3083e3454203840909ca00141a4482b869633d4668859319f651bc65446a79a360e0c1c28d25195201143534817869633d420f80008d870d2c67a861f884200021a5cd0903121b5c30f8d110696347c36187d9100e57ec68a8d1b1a520f1466f8e1d1b4e0fb41f283d914ea343497c8377139d1b0e30f8d110696347c6848043284634a21a5cd090086000420d8d151a3657ec39b87df00fa3494694851d27c20d241a58ca880fb0e0c03e461f9a12010c30f46a78bf6344430fc39d1a5114861bc84a199de27ca149c95f09b20bea098c4c5098657e2000c2931a12000402281310a420a4c6948d1f078a20ac250445986ea0e141bb8ce519960f642a08f5f03450fce1ec86c31ebe333c26d807a80030a4c0988d09000233d40218d1b128234941f9896319510fce26184bf25760e14a44439d873a46a4a5b400185260004b07434b86ee17ec6864001852604c41ff80012c121cdc3ef8d1b25764a9c65442938262226c1f9851b052600fc1e4834b236a34bc3ef882d128611647248e65097e39846af8e690bd6) (ReplayFast.packedGroup 6 0x3fa4072848b03ca3f841c6808683cb024c1e4803f0a3a0de40ce84650fb21f8c8c187592be6510ca24813f07a20792022c963008a3afa072c0e50a7a01147f38f3d1fbe0f1c7f485e7126a3afa2f3c0e1010e03967f580e51d7e0dd42ebcf3d1fbe267410380451fd103961ba8f3d007a0e341c880e51fd63f7c143955f1fc23fa49b381d7066a14c43ec87e30fba4c148bf87590e763f0c42a91b712e6358c99c8cc90ba21a7409e82450f41164e3f088708a7b4a9c75f4187844e5572072cfdf06ea368c49440459fd603947ef81871af601147e1418787923cf2072c06f013e0392073c5850c9903962938fdf0a4a00e419a8f3d1f863fac04883c90dfa07e47da894706ea0674982840d0fb201c48bf818727ca039416a82431c123f3a022c2591fbe0114466823d10e21f8c3ee87590e7638dc35c80e71e7914860c48f408a2719dc5888008838f23540e3450b89023e9227dccd5145913c6731958f0f3d13b698191e4863b1c1c276887f063a19b444886e1280d13b63838863111e175a272c38b0b0113167bc8dee87bf0f7c1f684c480db034403680a687bf08d411c86f30dd616bc37c80e10aa208b426284fb12a2103c1ed83df0d12139427885671cde3ff47bc93092a7e13b462644f1a512405c164827b009113966f782391766139454d44ed8aa254d460c92c70b462b641848bba89cb551c8f18c06898b08e4116853c898712645c544c18846181407f44bf8d0e25b43258d828973179417d438389720e141c18f328973447c1c48f1489632a8c7c6837f1d6912a609a8ed689472a7c2288a9689430cd419b90fa89070dac7cd448184ce308222ecd7b21950cce5a9845d06122d5c24c833288bb2d4c5aa8b371592126c28589b1046a2d2a199cb55166e16dc199440581c20e4c07180df07d201ec20281a888b30bd46d4892c88ab3b5c3c3410181c6037c080440f8a4e13842be43bd898e07c2165c21b028e0b2a1cfcf5114f900060008d58809b0004026439d800248521bec001230d0dae00093c2831700040c5434580021d0213cc0010dc9073600088428377000441f41898d921b1417d417d9f261bea098c7ab03e502068788263212501f628a82d08013149c30d8082800b149c2a08e7080030014040837d000200246a995fb0e6e1f7c4458e7e8013000409881bb000a020401f84c50982130c1bb807d0812101c00484e51bfe0d6203ec081026206ec1bb8005007e131426188090e6e1f9c3ef945f06ad000609881bb000201f420d837d0102353473087bf0a420ddc66b8e6907220732098c001031201f420d8081000a13141ec81311cda0f2454a4131826206241ec807d12be136426d8f5f00f60dbc1ba837d010200140be8d531cfe0f241a2417d826201f41be8081000a09e46b083c9094e05f213cc13103120f6403e895f09b2136c7af807b06de0dd4b0041bb9c6202041be8d45037604c400281cd07ca3904b0083c91c3a38b20e6c13100fa136400291db08b906ee03e8131094e02040c4837500fa04c426d838308b2018c002817d0792390203ec18906fa020403e8d5303760e0c1bb83851aba35142fd8cac83770734002808106fa01f46ab83c70376130461541cd86fa01f40408005039a35746b0888b0fb21f9413c8d450b26258c656427986fa01f400280811aae0f1c0c483d904f10736002808106fa01f46ab83c71aa606ec0c48131098a130c1c1839d1a8a033c1ec8c3480fb001404081bb00fa0f24098827907d60fb40e6427986fa387421241cd800a02040dd807d079204c40c483f907b209e40028081037601f41e481311b4e29d41be84c318be318c13f81cd161d09e626080cf153106ee0c48131098a130c1f282791c3a06ec62a407d86d60014040803f098212fc13c8e8d1cfe3a54278963700f90dae0c48081098212fc13c8e8d1cfe13c42518829105a201c3ef95fb0fae39b41bb836b1c810e760408517000a00fc1bc8cef068d0626002818909720e741cf91830fb221c4040439d831212e41be8081000a130425f8e511a92057c251882d0fbe21c20c4c131094e0014040839d095205f60988081000a1b8c26284c102fa062436b8c57096a0fac1f283ed08ba31ac4ed8383070a4a7a1cec005010200fc726839d1cfd04c622a84c1097e103c1de8b29098a320c00283e9026231a222ac4c1097e13141de848319050ef625f8a9b0bce103c0408005097e0ef41e480a3090208e428983e708aa2752240c0050bce028c04083c9081e0df400084c3097e1204460851313da0ff41ba83610962358472083a709423a5429382548903131425f8aa5000a02041e484c3097e0fa424084b1188212fc4b384ed06fa0204000846d074e0f647208d61043e12842938e948903001424080808bcf103c25f8a0c8a27131425f8b1f18b2028c4f344ed897e13b20e6c0050dc6057c71a81cd258d13c61be80051ac2057c746440f897e103c276c2791535120e0408005098212fc6348c4709030ef41e484559cb20f6472083771cfd103e257845486fb13b41be840f0002130c25f8421083e12e424084830de2065c9be8c6089db0df42078001098212fc21084b918d10df620780010982108425c8a99019e0df225cc081000a0ef41e38e508963020400284a9877a0f2472c440f8c3e09e400084c1097e107c1be81bb081e))) (q (q (ReplayFast.packedGroup 6 0x48743078f5d00f2425a0bfc02f0012150c03481f3025e04dc974822f1202391c2d4806902f24ba4117854303e604dc14c802f00120a0c2a8802b02fd002603495dd00d20d4400441238c02106c20c80830b2a121a004c52700d2002433e821880130a742a181c500122c4431380f9805e258c024402f8a8601a40f9829d25d2089c0bc85a9031e0714117802f0a4e367c33e83b70c52251c2e3851306ea52f421082811a6a56e467c402f8b52150c03481f3053a4ba4117802f12024ea427b81c5044e077414c80f9050e05cc20a40f980d24ba4117802f032a0dd42d4821b02f203269829063219e488c7b3402f80d2150c974822f038a16a40f98299045604dc142822728de05e40cb8c65005e189c9a294bd0192076c20e94691afe048c96181fc8193150c03481f3026e51bc2d4837501f21cb44a3402f8a8601a4974822d045e08ac0f9813702f216a40e28551005e032420e9469050e26645258a9d14ea51fc60183a9152903262d4806928de150c0f981370e5a03e49a292e9045a08bc6328299053a0a141138179038a076c1438b2d0f5a087c2ba829300560fec6b480c918050a4e1f28292843f16049d483fc81f30dd46b8880c805f01a42a192e9045a08bc63281f305320a7409b8285044e03e40bc85a9038a251c5c9808303ba4ea41ba83fb07560e9c0178419006235a414381db83aa4c143c2908b12d6431a0bcc54300d207cc14c829d25d216a40cf818f038a089c0bc8527045a08bc10c857d0cfa144c6fb896303b61084adc83fa83b7012464a41798b52150c03481f305322334a378179038a065c0c792e9026e0a74113825b1bca072c3b295c5045608b411783851b261f7c40c81db043e096c69b8de52b8a0e14086855109162cb44a5830b0dce56ac65d8581053e33ac1f28cd313322a740b78a74853f003c444839f248a403c55a8abf0ef2117a10fc28703fa225c450940283fb252c18586e7197613020edcde51b261f7439d81591fca05cc0458287010211947b18f77053e3d620bcc0690a8607cc14c85a91bca150c03481f3053216a4a37876506ba5712094c16702da06a2072c3e503b60d9407295b90c5e106c78e919f156e1bfa072c1db071a07f40bc821f083e106c1df8da7025209f44798beb01c9087e0bc81fd03b60e348cf821f08420acc58c835285671b7413e804516322faa10fd19f1b4e1094818809d233e369c44081790c22033c159821f0876281a10fc17909be1ba4223819711822bdc05d417983b6027406783e502f236ecac983af13ea110442681a909b210f4140842483fb076c06783e5021a07f40bc8dbb2b2627d422081a909b210f421241fd83b60e341b283e51e3a133c1ba81fd021a0e940ed838d02520d941f28f1d06ea087c18643a583b60e341a99598861b096c13b93430bee37cc845421f83b60e3413e812883fb557c216888d1bde106c22b919f103a1e3c0fe8911297907f647a8d6a83b7076c1f780cf07ca07f41d883632c820fc46cf88e7072507f60ed88c103fa18d410f84430df21bc42cc41fd83b60e94b209289013a033c1f2830d109a0ebc0fe81e31ada52f20fec1db2c8202741d284b5251218c4175886c83b70fc494494d5013a0f9420d8da72b72076c94a81fd072601bc20941db883656e46d3841f07fe0fc494483ef013a033c1f2825b04fa14a45f58045088a281c58a8c5d08ba057c0ed44458836111420f91c28a5322041434445888a112420d88b886a70be4094c09d06a6369c094830d88365354b209295072504a61a98da70836467c39388c1013a033c1f281290c920c346718049017504a61b283e51e3a0b3c11582eb1b6204a21a9c09d0a5206f49d384b506a61a6c300929507260d9402488948d3712d421245298a5218c620d919f1b1a02745038611019e10ea294c09d140e184406783e50a5256e4324818f08920d9478e86ff055210ea294c09d140e184406785a5087729d455088c715310b3653a8aa10ea62a620edc69b0f7226aa04ec897031e49840ed94c507de18ac04e83e526420fc431982cd082601bc6cf83928827169453a8a9f1332242c54a409d83b612cc2128413112e23040c8818d0e3a0f941c6836508760274024802e859b076c25994c508b218cc31593212b5207f68b182cd050d076e0ed8897031e498446084b30e3a18cc4a492671ff253020edc897031e498446084b7019e0f9469b8013076214a4318841f03fa076c22386f90b3114a644b818f24c22304259871d07ca252493384491e3a14a236ed163059a0112067c4a7019d1b5e6578a1e8d9348c427046c38e3225f2226cab3089a2afa353c7110e16326a34eca09141d1a1eaf28a1489872f4c5e08c19173112362468b7f09862e32340c2fb05c61a3a30fc61f107a125c24a8c328c3f30ac7d18c4a8bf709d4a4145e99d6e0b4a2f3c26917dd175e7d48a2d13f6287c8e88a268a7b3d0c150447794aa168c52c43d1945a28a42d18a1e86f311bc23b844300f63c72145c1b51149079605a80db25564cb202bc28b10a901167ef8feb1e7a01147f48057070e175a02bc1e5007e01147f480e51d7e3f8c0318fe106f206743f187590fb21f948bf85310792147469d893f07a20d6c003805300ae119405381ad01b61d6c1a2813d27ca3f0a1e8cfc32b464ce2031c38d00c5079675f80e1008a) (ReplayFast.packedGroup 6 0x374c54c86130d72292c3bd821d059a1eec28080a1238908761818a0682df1c9c0b791db140d05be08889992bb607f454e80ad15421c1c1158a1f2b8228da088c111046a29d2088c1fd153a0fb454a85b5063e044450393a7153e550443587d52b323672088c30f063e07f454e83ed152a16d40568aa10e0e22ac97392c70f9615442ad8a9f0e423a8c95f8a9909161a5c0ed81bb0c2218e434240ad85fe29d40fe8a9d143e044454f95990aba02b4308863302de0c2454d8bb3140e22a433889e1152a18fc2788a5e815b0c140fe8a9d143e044454f82ff14ea02b4542816f153622a454a83e902de2a6c17f811114ea07f454e95990612281c69387d310721c544cc935b248a0874a01848b1532499c453416f815a2a1417f81112b3207f454e8a1f153e157453a83f113320f940b740ad85fe07f454e81112b320b4c1848a071156287c54f855d06ea02b42c08a9b26a60e92088c2ff060a1c64088862b11922a5c17a8a7111420922088c62b05fe0c146cd8a1f03fa2a740888a850abe29d438a830905ea51dc5038a710fa2219415585af0bb90aae0888a8505fe29d40fe8a9d143e366ca3b87d110ca36f454a87cb0f7a22ac164864b1496157c38c87150b1e2cb434886a505ba2a6411e82ab09222a6c1f688970dae063c95a890e855708cc086945d1b5506c62da837c8223044417a8a7082230c2431588eb104e1b0c6a58a9909160c1408882ff14e904465258a0705562a6c0d881fd153a491496987cb0f7a04449b88a5e85571c64475862b0966209c367411182220c245034111860a292c96687d30eee228415487c90c9607f454e88eb0c56569c41386c30aa2118c54c881f0b5e1a7c6518867194254d408895ce8493297c53a81fd153a292c15594fb278251da0fec23706ce09240fe43678bd60eac54d81fd14ea4a643e988030e2e08e44cc83e7152a245c037822f08660d341c941fd87562a6c5428a7503fa2a7cacc932483fb08e41d585eb199e021c53a871f03fa0aa46cd8ad30c9618bc5ac41fd95362a14475935b1132370c23995d30c9218b4ad3836703f90eae11c899914ea06cc1d68a9f143e5664a1287d30ec20eaa1d6c23907d62a541f783ad14ea266436b81b323ca0efe3af87d106410eb62f582a90e7e2b4a0fec11903fa4e021d5c3ef150a25e41f58a94874b021c36b8f04874708e41f7808686df0f646678f5f12be136c26c807b06dd0e1e2d18e8286cb106c48c435d99d62232155c2ab14e9062e047808d03150d6eacc8e7715a50d5627e84f30a9e330a1a9c71f1cf10c362f8842f08150c062f58e7285670104022429f8b8216f42df8dfd29f90a762dd87428103179c04042938f3e00d2140cab1006909961d78ced0761087e2e085bf299d086613290d083fb171c91041db8e1658d4283419d94264bfc510417f871237ba0a4cb7916e1050e50a8a1f145a285c4fd8a19093e08fc7f986c0821f15e494a40f99dae553a049c377097a4a4c6c940698bb21d8c6ba4053896a052201ac0351e02014c4b190e680a700d478080e120d6154428c80691ede43a48d9858d007a215429688512b3a45fc99c821b2192527402940698b9e012a029cef30c99012e8d9804b06ea00d478083f912c643248d683cf21ce3bcc1ec90dd21d20d54a218f6e8097014c01a8f0100960f94953404ba366432402980351e020fe41c8838d21d238f487390d5009614c483590c9235a0d1c3ec917f066a00d4780923b0a66358c16a821b0bde08ec17c81c11d5a36e412290908097014c8d990c9012614748d683470fba1cec3ed87310fb21f9419a80351e0237a486e810f07f20e441c6906b21ce43542c683110a62174c2e8878100d215a4025814301f21c8439389b7122e30220a1c0351e020184ace40f9a1ce00d4ace81d704e2568c4db8bb5122e08ac604404ba1ce212c7358c5b009603e4819410f806a3c0439683cf07b20f9486a8e6b2066251c03090e7170603e63908270812714748d683470fba1cec42a906a80a746cc01a8f01060243a4873902921aa14c4864851707f60f3c2508ef31d5a37d49b3959d0fb21f6c3ee80610fca1cc439d884b06ae014c04985d30aba03e44ee8c73274609c43918c0481f34d9c3ee873b0fc2439c28b935b01f238dc83540f9a1ce17442e980351e02018412d872d1bd21acc2cd877b0bde1a4c3208615037643ac4188637273209c439189c28127277c63885631902138a01ad0e900de43248d9817f1b1607e401a8ead1ede00cc0378035033a1f7439d87e30eb21f643f2917f01f2439c28f872d0bd6251c1c590d500a2024c087835b09ce14dc29a86950b4e45e4383885f06d64f94835410fab464ce48354093a3060cd4019858b01265124495932f28864fc41d1872b01aa16d48bc810f0286125c9b2886882ff46cc5b3417982be011207cd1b301f20dd40bf40f980de00d487480f9206615440378aab110e1e343f090c9281a23bc0bc417f8aa201bc5558df482f3435439790dc81f343a47b783ad0402267486440698c761a4c309870503764fda01ac3751e02432404f872d06f60e1c86a84a521cd00be28f90ce801316a4004854300d207cc14e817f275200bc14c828325d208b4117812f026e0a14115804502f2063c0cb81c507fa15d421580f911422f3c24586f5061600d40ac8e110bde)) (q (ReplayFast.packedGroup 6 0x85610a86ec882b171466c85c90035104e0d7849128650856128821515e1102e023946b0992004a201cfa707924462200c66921a10f8695383e11ada43da1f0c2a907224534156868b07af081451543d3855a1a2c515419d9426286c2db953910d220e4401819d07da00045138121036e48921d6c12900250ea610282031d690e9624f88b287330a3c3878ef680ff2334134807e870f1344346434f835a028c1c34175857a157447c83250dc258ca090c39906120e6417e8121145a12645134121945a04841cc8175069e286a1cdc2d300690d3e1a793a714560c0c51485a3131628540d988b10db655a21a7d3a703730c0c68e417591ae0e62090ca2d02420e6424c8239171e409c18182fd1c1a2da4748834e824328b41cc848b092628949d38a2b07e208d40dc8239019e053451183d1143a18f4228839b1a3a04840ba439b87c23ea21ccc9fb031a127c516418d87320634513434f845a2d0a0c6d3530916369c24589fb092a0e6c0c68a25019e288c50d8a1d048228ac05084510c7a25bc1828a14831b286c0d78a25019e28744c58a23014621d40c683eb258628841ca80b7069e4c641e9439b87e2262c1f79321014628a450d83e50f7228821ccc49b13f50df6973882125b90d9e3848d6526fd0d6e24f934b29590c561858ed9197e0b5476542f799823acc3cc8f3085bf08ac5cc42dd97c222fc02b9574859b14146858b10855b4e3c4078034821f187408742ab8d5a166212fc51f10a9092e3868de08017065c00542498c8e3752121c7150d4d014e0de8052848318ac361421f87e20f7a10ec4591a7903d601280f4842b08e410f41fd89fe10520e9c6050aed071e0e98b92827304e417d40c7863e031a0bec5e71bc905166ed891482330aa4681409b9622026a088cc1f201503c6491829b0d0103a6022820503ee3eea03fc25900fe097c46640c38bce2342060ce812ae502ee09f8f80815f1264a8540a1945228ac2ad8a1c812b55b471040378d0e2922000c001153602b401b9381012a4c2453a4037800202545d98a75153607f454e80ad15421c1c4758037015e06e4050848b0232053496681750f9a1f4408f812110ba21940748a4b11be06a454a95730bb21b6c2db85510d7a22c451b8611153e3a843458295156d028605080af8002025453a8a9b1332491400081fd133200dc04a8a7515362a740568aa10e0e122c08c92cd2b66478c3d287cd0fa21b6c54a885d10ca1af42ec86110cc2154454f868b1c86231402f92e5200639ba01bc09514ea00045d98a9b03fa2a7401b8a95015e266496687d30fa21d8440191e502fa1b5a057c001012a29d454d88eb015e066406080c32612122c7f28caa815f06e40fe8001006e2a540568a9d012a29d454d88eb045a28dc50f824100b6297c94c88990fa6122c08c8803029a4cb40d483951afd00de056809514ea000454d88eb006e02bc2458119029a478c6e28cab023e0fa4737874b075202ea057c0370143025453a80011536287c02d8898806f00040fe8999015a2a8454e859b02b202545d98a7515361c1c47692cd248a1f4c3e583150d6a1d843de82f314e2287c1818a4b006e028406d807300e23fbca6882df01e2051439940a183020b7c01e8fee806f4be406b8181016602c401b82df273e08541219358812b0be41758a71015a2a840008a9b14961dcc17e8a06800307f40578a8500020aa405080950e4e070417c822b05d6287c0888a4b055a0f9452f89710c961da42b794e8812b02b4550821d140e29d497387cd10ba025400082a903fa2a74383835b1b36184435f869905de29c2050c0af07e22a1204ac0af150a02841f88095133102862458da72b32000204ac0ad1542087450380af150a122c6d38a7525ce1f4c40184971532000415481fd153a23ac3908c1f07ca56e48058a95031a13f49658395090d000610e80ad00022a845038a7525ce1f4c4018761015e2a141f895db133207f454e8095152a02dca3f8dad069a4d8a04ac0af07ca2a12000c001015e2a141f8899903fa0f940568aa1153a08745038a950b6a02dc17c8a4b1b4e122c0e0872111d60bac5388699094e2a643fe83950142297c04a9371152e1f0c07288652c2a15448bc40a185d6192c16285230ed2307c115856f038e25c429e4001953e087450380af150a02b455081fd153a23b41f883e51332576c54a85b5016e028453a8da70916129c54c8697027e1ff41cd8399143e36fc719807310d2218443287c910062174000846907ae185c52f834d25122a5c200824a814302dc2da8707061e4b9c48b947f1b9223e477587d30f96155c2a9859b0142200c1eb93c70e8a1d1c3c082f70c7606ea10ec0af150a07f454e8a1f119e29d49d383f107ca2a7cacc89992b5a2a520b7c2a906b5044617c85fc815f05bc0889599022202bc0b787211b3625745694111815e04444cc816f14ea06cc0fe8a9d120a1f4c3b0804b043a28dc4128389183108760568aa1133207f454e8403152a06cc1ba8707143e1b5c2af890f03ae3a82057c16f055208749d38a07022229d40568aa1133207f454e82a903660dd43838a1f0dae157c4bd93a3121e4b1c51b80af03ae16bc114421d822226640fe8a9d02de29d448287d110ca1f4c3bb87cf10fe02b4550870711da2a7c2ad87c12a82176425186e10b6616c42cf80cf0cda) (q (ReplayFast.packedGroup 6 0x5c4293804b0bd649b449e8551006a0e7c55794770fa2219405e844f045a3a841fd410f8bd6012c08740e5927a149c025817b043a05c4097800101ca051c14340e589b603920bdc17b0bd6012c29394df0af64a3429f818882f7012c293821d0bd624f40e3804b0a4e08740b88147118204bc1f2804b127a149c0008287297a13644af82cd09c23d520b8c2ff0bd6012c17c928c8297168c24c877e828f17ac025893d0a4e071c440412f80962542091c01d002a51aa025c5eb009503d65498a8b03b629ca02ac5b7016a0a2a025c04b05f20cb417582ff127a0bf411a88c101ea19dc33e805512c6048c0888b110002373c10181431451048e33e85270afa103c66683fc82173f54a4640558096015417c82eb05fa08d407a918500024fa446086770cfa24f429389630102048c2be80370a82042c5028a1d14ba3b6445d8079014608fc4df412382222c44a5e404b81ea015449e823b009604bc1818d8d07d20004143812312be52f2097c62f0cee24f49d580f51b1a012c02a823b061624f4070808107e2034433b867d0c46230445b858516220d9416a85df142241b48778f7121be00cc1e189648097015411d80f5230a19f4293857d081e1a442a086770a4e247c0c4862f1b1a04bc17993a7009504be070810b0cee062433e86110616476430f8a730ece2a4a025c93d006a0384025862f0a8219dc33e86c9270a0c2c0ac89271db232fc45d89732421048e33b867d127a0fa42e694bc821724f43cb40f5927a19f433b8055021615bca7494e30c0622dc3178b110a4e051c11d83e90246038407a412396ee235409782a481eb53a4301949908b2538c11d80ef01ea0aac179812325fa00c40718d5a80630fc4068837529c6401c01884bb142222346cd9005062a3dc20a3c677127a53a43018147054a063c0cf82eb0741051e33b893d05d62352085c677127a149c4a382a5025e388c33e891f0c5e1a0202ac677127a149c085814700aa251c45a82a4828f0b2c1138be680ef03346fb4055821615bc119893d045a19dc33e896300ee0a8464a805502f6089c024818f1bee10841284077845619f429386770436051c2b781b1046624f43018277116e0b2c34094990556005c0129519061601dc0b8814a8467086c0a386770cfa24f429385131622089c6f1410b8436051c49e823302161aa4151410b92c6042a151c415076d042e29386770436051c119856f036219f4115810b044e577443c83b70c36007c2e3841905450d0e7958ee51d610a8eaee856f294a05ec31783ad0616339c212410b846624f411585270cee086c0a3856f036208b433e862f003610549f48ea111960644151810b0a1a0c2a085c04902150a8e20d825189be0fea119c527128e08b475083f883bb0484ac041c58c7e03220d8c62105960772064cff511065092056c0b70b6a47ec9714093846e5662040c76b0001012e65e85270aa23be401a8f070a3a012c2f589471d9a0e0433e834b081e3bec3cb8691185e0d0c31587d918661f9438391d31cd610c40d8404b9e0e3be41e283bb1e063bf4025806586de1e5a025cef90a4e0dbc77d8f070bd6251c7668ea90d6e1f643f280351276106c77f402f8a4a00ba015c02b00960bfc18282d30ae215d411d83df00560c1417f82d300964ba41848013003e461417a8e2b1aa1012e182802b05fe13dc27a81c5009622dc169404b805608bc025822717221a940158581052e2cb42a18065111a02b2032c7192876331c260404b860a00ac17f82c88057110c00483050056012c97480650759012e17a84f7060a00ac8c584a506ea110c359804b2686422c86889631729012e040802b09ee0bd4182918b0612110c00484a5038a13d445b854302f603248d8841d0916030c6f2822d021a15cc17f84b300960e2c11983c921b2438c0499096846710fc5038fa10e2a22641198bec81930eb4aee408185ea13dc182802b2316110c6f280c3007e12941ba80090a221acc933828701020a8c1a38a890fbe1fbc423858d20e63bbc82c402b888614442a186b3008a132412881f31cce089c015807f05362cb4143826b21ee3ddc83990f102be216a015c4c9044e150c12881f30436110c252837505fe0c14015829b019100ae0e284f709ea22dc1ba84d12362499c01a84b30055094626481e9060a0bd400f825100fe086c25283750886089c27880c9965a0a1c06444f18992071427b84f5094a22dc18281e905ea007c128807f003a0dd4221854324ce195c10d84f51092032494894bc8993110c2528573038a13dc27a88b705fe0c1417a92e9230a069400f825700fe08ec1f8802b006912962f583050b02129411683fd0b0212cc280444385fe0c1427a85430bd613244a884a5045a089c27885010e321b1c26d858f08860fe2280d267275113c618282ff0bd613244a884a5045a0ff2264c4f709ea071426444d189ee13d40e282a300123b24264c8b71a39129627b871925d24614679801f05ea095a251cd1d05010d7e38d852709461b141af44a3918214241db44a180120a8a243c02310d24e42234c49b1b990d6e051835a88bf09f40c4830a889b1134549445d816a02e222bcb9f26b62eb2222ca73192e29ba198c3310385110e79f94a512ad11062af88bc8333066499343878e460e1a21ec723034d10ee5018ce113f510ce05b85b50515) (ReplayFast.packedGroup 6 0x4c8158247051a373c1ba83e9045a0d4463293450202253444e8e8a854b090438c86c708560a8669b835c8447026c5e8420d86ea0dbc77141d98042289a04bc305012d00ce07080d1297a00cc8388f751e0e38e4867403381c2560c2d588590eae1f840ec8f671df200cc03641d98d6e21cc754409783b20bbc17c82a504461c4c04b830301c20344116934516762dbc5ad83c1159624842db820d093a4de45f28c7f23a2523c41880a70f7a0dac3a893a10bea14bc6b141d9854a076497781d9054a0c0c150930883b3025c1818ad5012e0a944698b86812f08b404b41759b8e1354a4688370b6a21946088f9f17fd031ea828c24812f0a9418180210472088c389809703b208d4a8182e5018e22643e8886505ce05d46f5824b0d72290a173c02116610b9638980212a06371c17241d9812e0a94181823503b2371c18182a50446025c11a81d90042540c38982e589aa20dc4328a3304962a020ecc2bd1da64c2204bc2a50606076404b8a4325de27f204bc09704460aa41818021046a540c15285b727020b94a4641d98606008411a950304460a940ec85b715060886337800083b308d45194097854a088c174889905ce0fa41818021046a540c04b8ba917463dac5d04097854a088c17488990e260c0c01082352a06135441b886510621fec90082e707d20dd432c80e101a216dc8f592af012e15642db866f1f9230441ca81d91bda0c646e740978aa2281c6058bff11f607646f6822117c6075c04b82c3120607146c242e986064e0415242e78606008411a9503054a088c38982e709aa20dc4328899062a0ba45fe43158e260084a8184d5106e219444c82e9173e16dc3378bf085d3400451942e7a7060084a818a831526110452142a398462e9457c88fb1819088e1818235054a088c1518ef0854b08d40108a7d00420a9455f42e58aa233f2152c2a506060084a8182e5141a076c00042e5854a0b362d18000855b008455f42a58472008455d42a3a7064c22150c499140d040607180df047204046c88b7684932a4c5028a730e6a2a32123c3df299508c611a8021055a08b45db8e532ad219bc69c422384722b0a10fc23907a1064e11a8a80820f040c7234027894e04e2010c021046a041c0138ad32b321cfc01083f1046a2b4c11c821e804f041c11a82231b1a08e41f8819301c20fb401085810546009c1828a6b22560a842d18f0a844708e41f881930042087e0178580837f156c2af8a2a8327041c013802107e208d41f680e11dc615242b28880820f000401080e100ca009e000823907e2009c2c08027004206fc1f88235047235e450e8897151e025454985a321e500e663280052abd009e013802107e208d4928802f8e7e192c00293a8804f1c84010822d037e0fb4070823901a20a1ca5e876b12be3d7c017824923ea22742c785ad033d008611681bf07e208d41f68021004e00e410f8463020e0b2471592891afa0b9c74c4107837e0084adc823907e200e40ca80270c920fb410f846306f239cc44b82ef0d6100e601081bf2b72009c11a96150836467c47e4027837e0084adc87210072009c10f846308de037c118402787da0fc40df80210e4256e401c802701c23b8c0c98000804f181c1b68107004d064e1f683f100421c840df95b901c23a8c09c8a1d017f07d40a9403980020fb40df80210e4256e47518139017e4e9c19f822d07e2038411c8def1b9e054c1c482e90072181c1b682e506e104e64af8f5f076221144fa81a9003a009409c4039846a08b41f880210cb20aa41f684cf01c208e40688def1b9e054c01c81490b4608045fe8c3d17620a9458540399e5e064c01c85172c2210bca5d8f8e8327064c87f415399ee52c205fc0211d464e9c19f82a9045a0fc411a83ed01c208e4068821f127a39cc2318153075e1a4463282cd0002373c44e82e9150e28d412380bf04460c6c5fa42e998722c1c6248baf09f2314a166c0e1098a0002010c23505a609ec13e83f1046a038401082d28573168c06042a5817e088a151c153069632c2150ca290b4644aa149c5a505250a2e13d917c84ab1134984848f151509461e58056848f34cc581423f89420a82119c2b9154d087609e835a83b7127c06041c7806a52ac1568663080507161e487f48363418c7ac83c920e1067e7a68247206d06262f594bd031205ec2c041898bc20f6c18b417b850e52f41808d8100ca17ac00295ab028e05ec21a8235045a06a4534818902e207720c4c4d907da32c42c78a6082f70a1c0a38301297a01941fc8957001224a40b8cc011db1051e07184db07f901960328f671d520e1401a406586ea0a1c03290e0825f099c12e8fda821f0ea476840e588ee0002025c445152500160b8804b0bd60014293926d127a184410e80e5025e13bcaf0857f1c5e187408786530a7e1ca417d8691028e2ac412a82ef0d91051e01a8a0b23c62a0c2698303140104be49e8527009617ac936812f296a05c44408001127a258c0c4814707d208b409780e50096149c10e81710bd6001414394bd02f6122c7af895f00924c2417488e10ad637720c4c93d0a4e012c2f5926d025e52d407281710c2215445058189050e106c1b18d9e8313282c5d98a7518e607145f4417b927a108414341478bd603941fd8527009649b40b88e1a825f012c0b8812f0a4e08740a3412f81ca))))) (q (q (q (ReplayFast.packedGroup 6 0x194116808d026a02f46d880c58066087a05ecf0721e63abc1e9408d80321a2c04b823500ca00d401980210472128c1cf8545155e04f41f485a304610196154868b1a3900661168235012e08e400c8581011a01941548d8d0232192c72b4065811a025c116823501c202f446d82c9006a03140328de5070a1d92032c097046a008478680e100ca154411682390985031611a80e1012e08b404680bd11b60b240718239003216040a083df032a00e42a8802101a203145e48bc7177e2ee45cb40c59ace37943b28a8902f610340038091197e507205ec08d047200642c0865901c2025c9a28551045a00cc11a8021017a00d4164867b0da6031422b8bdd17f21c1c8f5886b0faa51dc53940c59f5e253489640bd817a00640198021089a023411c8581012e08b411a80e11cde0194164867b0da62db477a912a817b008411a80190ace00cc226870b04721544116953f064a1f44432808f11ba39ba047cc4d017a2eb2046c239003206542c08097009e08b407180df046a008407080d129060e8432582e1035229a40938137052234143448703018a00d43cb8567124e0c3ca9f83251b1e3b6445d87cb038a023c0468344818b038c04b804f047200640ca80df07420b84a4181a9026e34141168a69046a00840708ec9018a361c896826906662d3a062cec91c1a159c0798926803300641f4822d046a025c07780c505a60b24341810081df025c00c83e9009e15440198235004203847068d9b01de0bdc21191c105e6080c2eb40ef846a00cc11c8977045a025c010848b02e610749849503123205d41ca82a2818b025c00c8375007208b40718033046a03840688001050e1dac1dc889d14d2067a00cc375012e013c01c8551045a00cc11a802101c208e40688019059236348c280a9050e2ecc2618de501861d94494840d012232fa054c17318f500661c59289003208b4327804f01c600cc11a8097004202a40b3817314d2388c08c8035050e04f200cc097009e038c06f80fb006608d416986830c96031417d80ef024a0064354830a81df08d404b82d30d06192c06282fb0ade15d41f4882f009e037c08f8173025222344748626818b15bc1c5928907d2025c027822d01be00cc11a8021047254448fa94ed015205cc6bf81288153381c6a1404f845a038c06f8033046a025c11c84290206013c16982c901de1a0c06283e9071631e405492891c22343c238894a818b08d404b804f05a603bc34182c9045a038c06f83df018a041446d40ef815208b411a8097009e0b2446d80ef01c20b4ca65864b055210ac24580df01c610a40818021199e042c70884ff0a0a05940cb81992c420a9a0b2ccb31dc6560467887a8821708d404b804f05a6390c21580330042379c4a540ef81c208d404b804f05a6390c164864b01be038c2148103045a00cc1c996210152236c1538197080a13fc708894a815308d404b804f059210ac21480e301be00cc01091c105220bcc6f381a8809f08b411a809700420384068804f0d16347405483750726588422a40a9806a1a2c14084a92a9d013e0278097046a02a46c680450852475c215848b00420384000818900ca08643d4404f8852025c11a80a91b1a08b48c291d701c203441ba8001033e1dac027803900fe556a054c55101be038c2148103045a03bc06280a91e1e3844a32864e815310ac245803300421d3c05494bd000102a611a80212a060fa411680971c1a042c05440c58856037c0718429020600cc0108239032a0f7c2388e1111ee1d3c06240a9846a008404b8239157628a47788899056e2952019c097006602a4a314033812e08d40548d1d006605941438097046a34740708a1f006a04f41168005095105963668032827b0084a0140a98c5600ce11a809700663474054803305522282054c033046a025c6c6403386120bd40b8803307d208d4539800103ea05c4054823501c20594123813d05263cdc89183852291059611a80a9012e1964229839a827b05c411a80a9048e08d401095030472064c53f8a0314da09043899225027a29ec419869f23fa228c1e18164852708d401095030472064c53f8a0314da09043899225027a29ec41889750d3e4a72146c24115e9091e498849b04822bea0fac171046a025c523417180660fa40548235012e008444c848b24ce108c17a91c1045a05c416482d311b61e420b8d3ab050e0a4a019c033046a025c0b8871903ea0b24325897d19c507d638c800104820a1c071813882e302a40008033046a025c169830901c208e40b8828712be3d7c36584ad075e1dac0ef9561045a038c6a7418d850e0002019c001046a025c01982c905a6192c054888d1ffa226411a802101c20c2459681712a0616bc0fa948d1de105c611a818d2ad500ce0108ccf06ea1acc63280328153000418480210472091c0868abb015208d4010809705a605c42d787192056154450692c714f905c604b823502e102a6a5e8235012e02a412084ad05a60a1a054c247021a08d404b8845015205c62f486c7085502a614682f5050e122c01080e1045a380c05481711b1d0a3601080e107d201945464247846a00841849503012e038411c8247008a34dc01a94bd050e122c25683b107d20f644068c4d17ee2c146238c512a29091e1848235012e038406882c905a6192c32c871904820a942c788451632) (ReplayFast.packedGroup 6 0x3d613590d081e7001434640ef928e00ae002802a80633b5c002903900623c22073ca29169e2d5c4d88ac9069e2d22068c0d1196103860978aac81bf000c72383fa810f43dc131909680f70adc68b404f809e08dc539404f81c22a3407183eb063e000c06f800f009e0aa450283210fa61d84043807b0dad021e6ba808681c7000c4cb40df81c2037a027c0e1009e037e9a08a8c809f03840278a8c810f4794613407b80b62a1a027c3eb010e0c7c32c8d790006003ca1287d30ec200d4637822f0d3a265c03d804f01461b5a043c0870006037c07189d681bf021c07080df01c6313a06fc0df274e2a4206fc1b301c20c7c0738d79189e0fac1df80de81cf021c071c71f2c7d021e18f864b1af2195437480030502021c5488a93006a476c007869d284a1f4c4cb83a50755021e18f864b1af2192c32a8281096e021c37c86f10dd200d434e8a1d09662614933835f08b208bc7eb8ae5077a043c009817881c3133c073935b01de038c558865501c203bc071830901e903be07080ef0bd62552077c0e1063e03bc07980f5836e1c5c07383250fa620e49ad889901c2133c558820f114e104c24d8c2a81e70c1c16940ef81ce4d6c26786551561039e18f82a91af2038e2f587b081c32a4c267831f01c235e446e879f26b5038618f871f0c9603841548ec90bd63692070ca93113223742478c2b15262374267831f26be340206fcb091862016c61d404f809e0362068c0050dfd031600183fc817b06bc3dd837d07864c32046c00307f1012e0258a04809b02441e4851d009a1192045c001017a0c0c4b08391012e02341848237074608e403788e7045e022ca5e83b107661aac91040bd860625841c8809706ea23042e78659045e5164345864725da102c15980bd2a2e1b643d9819e817b287c00d814501ce1e4a04bc2370bca17b4047cd1d1b1a49042c7408d87ce2582045c03511120e7c2a2845d089d01ee38888ad122e02d45d5406d8b720cf2032c9b3261226ea02dc0a3268d013e05a80b7175500e628c8cb4806718fc0e6403183ee3b6a010c03f18d90066a5a826f01ed000e07180df0062000c0a681a9004208b40058019000a03840199575117e00041e483cb095e4102019ca1f00420aa411a81210071008611a8097004200cc0278e0d1b3604849848a1a809f00cc0018031095e0a1c50f403380620064002822d0042038402d80351b6212a47379517040e1daa001c22d046a025c0328003026a52d46c6804f00ca08b40018019000a038425440038062006400280e301be08d404b80e100060e4cb1080330232180c305403381c200640028003072658840328d3f009d000e03280310032001407180df046a025c01080e100063b8cb1082f30946188c1d08119006a3b5c493400380ca00c40ac8019000a18441168033046a025c01080e1047203447648035124e159c226953f0e160c943e8886505e6095462388ff189a023c2498559000501ae33c867f108a2c446894065800208d404b82d3003219e433f8031006601947fe884516220bcc6894065855208b4010823900ca22640358abb1132168c7488a3c80d700cc1564065846a00cc54180190c2208b411a823914fe168c3838a7b14661a5c2db922b0d75013e01982350042123401cd56b03b100c600c8005045a038c06f8033046a025c01080e100ca00e402783e907265884035806d142212ec76a803105520b4c33f811d19c62232018c0e1003200140108097046a00cc06f80e3045a019401c804f072658840368a1109763b540188d8d050e0472018c06d01c2008404b82350066037c071822d003200140328039009e0fa41c9806b2c42065c09b840504ca00c47a0406d81c200640028021012e08d401980df01c608b40328039009e0e4cb10830b047203443578cbb029e54241488db11452115470689fb1b36234c8e88b6e809f0c2c5af804f0d5e32ec321814f2a120a4476b404f96be1f1c25d8ae500163b5201cc065032e08d4019809706160b54070934500320014071802101a20dd477189832c4201ec8dd803917c23b5caba82d3059219fc7658f9d009d00e60708019000a260c771837500ca065c9a28039046a00cc04b830b01c6037c010939b0f1a1d5c04586af1976053ca848137124e1ed46f7806c8117038c019802101a2013c03680a707b2022c3f581a280cb08d401980970616006400280e301be008407081a905c205540468065023202f45af8ee3009e047205ec2350066025c185815505c200841f48dbb18f635ca046c2350066025c18580e301be06a40aa80212a060064002861101c258841c98ee30f8e03d2032ced705a60b2433c82a6809f333c25d88ae803308d404b808d0592013c07082d30c96019405e8137032e031400c822d047255d451480f30a060d541a6819c80cb08d404b808d00320384032804f045a038c06f80330042588400583931dc604a412440c581de0312079c235012e0234164801900ca038c01080e1080a32cc4938ee3194902f607180df006608d404b80bc81df08d404b808d05a60b24325804f01c6037c01980bd012e08d404682c90032038445f93450512013c019802101a20a440548be11daa02441e593350d7207146ec40bd835204a47e582a6811b025c11a801900ca08b401080e1006a1a2c046813501f2038400c8097046a)) (q (ReplayFast.packedGroup 6 0x17cc48940a78102433c00b8f67008e0114831858d02be00440538f9b05aa431c865810927da1834076806308da2d1a076c2bf219e005c7b38011218e011c02290630b1a057c0538f9b05aa470412d92970f121cec3c687570f0a460c8ba93ed050a057401e90cd218a52f4a2494432372015c29d87b6814f45fc3c2883b122500460408017008e004202bc0910f0a1e348bf91830eae4ce4a2180a70b7213b44424011808a03b486781591ece418c048815f219600f49538231006a0dd41c692392186434421786cd00ae40bc0c38011102212f4204908b08c209dc07884d909750046076833b0b1a024401e879d0f1e00447cd92970a560b5412d826109fe095c845405786764ff449d404781020afc86780171ece011c08c90cb050e015a08ccf6720c6046420e90c68233433c866804702320afc0b4879327361e1416d818282d30ffc01a8047219a212448e90c302d2060e21090d082d318443458182823314c448e90c280af418c02b8e5b0f25015e2c6939b1d7a1e1435c849722fe201c8688f9b05aa107c6d490c72852422a00bcf670102005c14390cb007a433c15f90630b1a4f9c42d80571fde1d5c35986b90b9e086c3c690d10cea4a5c3c9825b033e0184976832f04e23d0200bc01702e600d401e90cd02d2281c0318e8f218614c40e3811912a5071e21081c682d352f40b48a06823351bc3c94017a19a433c1b1884f10221fdc3f68035008a005c1ba838d218614c41ab83cf02320004a5e841b218e03b4217840908c2048c1d84119806a011415f90cd21a21a2c74e866105f20c0c2b1811915f62dac5034357a19a14c401a804506ae510c216842f218a431c236841b28ca434434582831d390d8e022879d0f1e4a5c12d80f504c2422c83193e506bf0b54122c2311211005e022803d219e0afc86690630b1a0d7c1e7836300c6005c86187ed0fce0cdc298879d0f1e1e0c9f29297048a0b5412d80f52116505c4844363a19e4314a5e9443231e4f9a00bc35f079e00d486680631d1e430c298801686bf0d7c0464017806a39ac1ab902f085a10bc65390c7002a005c20d8c7686bf0e8c6674007800e212a1aec26b00890d6e1e18eec8077057c01d93e686ab1a648cc4353a672164c3cd4351830e03c2104c2f704120a1a0adc7050aba056c37086db10fa19b20adc7050bba218c430887f10ba056a1a7c207208504fe09f8152869b028c199434b83b2352a1a3d485086d0ba624d80a305d23e021a2c55d067f1cf47c286e108fd0cce05b890c848f0c14123837506660312123c2470c561c6437b8897288a12cc0c792670d9e1a14351802b859200ac260433d8dc2112a123c62b0d1617ac1ba862b0e3256ac36784b3018900ae17a8719048e00acaea4333860a17ac315871912721a2a050c0750331025604a80a086633e540c440bd892a02f202dc1ad00b5088e588822286370e2c1f94319836629ca03bc5cb00ed002e0c7800a862f0f8479b41fd89ee07f2129c0fd1185085610a8252862b2e04a1043138bda12e2150c16700ea28b20bfc5a314fd04fe0bf8dce806700cc1f28a73027e476c0078a0300020c4c54184b3019e00cc1f28a73027e476c0078a0300020c4c54184df031e19441508a81115e570a150c659062a4b24933842b060a0a8218ac55b1cbd04fe01983e514e6033c53d871d150604fc0078a0300020c4e08585a301464cfc50d413f94e61c84540855b0e3a2a0c25a80010b46124c8a1914b12c63cc41c2911c8067033c53d8a77062a1c743908a83150200cc25a80010b46124c01685d50cc2450a019c0cf14f60c5438e8a830d2e1c8454086e90e0629dc2da810b016e003c501813f00660ffc8cf844714b6049c189863f07390c568ed8a03062a2a0c0858a77019e29ec05b86970636000218ac5cf013a12cc7524033819e29ec381871d0e422a0c54086972a5a16d408588230f9220046d6834d2512296c1898032860f089c07842fb8c4a28720f5c1eb033d00a6014939882c30584174c1811b9903ce39180f282b7056c92542e78bfe1ab404141c7838e198420042e58b461ce49148dea8567089c0cf421d99ee3ccc897837f19ee4512073cb7102aa2b345a681ad05de0be41828b5d16c608745be40038006039a032c00300c90abe4608414806f000c01b42ad91820e1a153c8c10879029600180a4854b000c198429d91820a72151c00306a5069e46081a682d7000c0b5400f8006003a149c003195d0a0646085f880bb000c02e42658006409212ac00308f9092600182ae83a7000c0e941fd918207f2088c8c10221091e460850e8477000c6334169800605a211cc0030dad08d60018a4e8463000c725422d8006222210fc8c10d5108660018c44841f230449b41f5918222da0ecc8c1104d073600184668037230400d4151918205420e2c8c10a19070e4608488836f000ca8e41a3800650da0cfc0030475067600181c28333000c4d141938006263a0c4c003135d05ee0018992810723040414179800626e20bac003133505c600189c482cf000c4d34165800627020aac0031369053e00189c8829b000c4c541418006263209ec003134104de0018990826b000c4d2412f800626a208ec0031311046600189ac8217000c4ca41058006272a081c00307f5040600189cc81f7000c4cf40f98006271a07bc20721e9) (q (ReplayFast.packedGroup 6 0x14741a487e30ee21dd4006811280731cec28e80430b1a46dc42a803b12e633242d585d302ba00e41aa4137a6720be40cc408f86ea01bc00895f708150156047813700aa28c20d1ca65144d06861d3803c833f25147fb41998436032a0cacea1019502860df81788017002c050418780160aca0c1c00b03d503be00580ee82ff002c54740038016000a06fc00b01bd051e005814681cb002c0724179801628a204ac00b01290526005814882d7002c121416980162f2a0aac00b07a1054e00584e4829f002c0b5413f8016336a095c00b11c90496005832a8233002c767410980162e12081c00b032903c600581e681db002c48040e78016077a06ac00b1835034e00581a28197002c0cf40c580161ca205cc00b0331029e0058ae6814b002c51f409f80162f6a04dc00b15810266005814e812f002c57c409380162952047c00b14cd02360058c148117002c5ef4089801629fa041c00b011901b60058bd280cf1adc3ee873b0fc61d643ec917f0792146c528802127ca4f9c18880d50f89019600580a480bf002c0624057a6863fda027c00b02fe2a0a01ec00b020500e605a80b125f5006631580d2802b3e1c7c4400b802a013c12d82a900be0fbc032800b0606039a005c065009e005400c805f07de17ac1f58d230cb2000412d80570016173c3178d3102560874258803d09d200e202fc0650032017c2f283e70bd6013c182822f002a0b1c132871f00020aa400580670d0a28b450d86390c8a191c38588dd2982020c1928a3d17120aac3e585b906d62d82033c0190c5e013a02fc015009e006469182c7000217ac154800b00be019602780150032348c032800080bf04fc0ee4019809e005411b822f05a2006413788da8033006400a823700be000402b806507de0bea032c5eb001602fa00cc015046e08bc0008057055200641cf822d089e01940eb86d5262e028c80a900e80cb00040058015046e017c2f5804f00ae00643ff822d045e113c05a839f05520c14aba854519ee081c05c4019802a08dc168804f2512104400c404f846e08bc005808900ca0054169871f00ae17ac1648f2300be106c8cf806d07d6136c027806708e5019600a82c905a6192c38f80650bd63c8c31583ef0bca476404582f30975022e0058089911a0002032c0150592017c715806500da0054169871f0bd60b24791862b23b60c2a036c0570bd6002c49380bf1cdd019600a82d30e3e17ac1648f230c560c2c0ac8e2b0c22192c02f82a90016173caaf934501960c4c3488099017e0b7202bc00b1bde000200ec0751e51005604f8001045e17942f683a3046e4a9c1f3838d072201bc00594bd02a637bc0478cfd0cd208d44408d3914564a2446c8ba703fe01b41cf400b802a002c1f38088802b002c1f392a70bd60f64771800b0bd60fac1f382a9003a00541638065194a08bc9538d1907ea015a032c01d002a0b1c00583eb05520f9c1828a9300ae19242b38d0111ba2a3202bc01d0bd6005438f827d0d09005611b82c9001617ac1ec83e7254e005200ec00b07ba0f642f5823707d60f9c95382d105a6013ca80801d1456346414b85ed01360c0c10c401d846e0fac154801d00ae4d6c02cc10b00ea286a02bca2700ea04f200ec23707d60aa41f392a71e521584513935b1435002e02b800b003a09f40d04057803a333c392808b10ee015c013c4db004d015e00e800b04fa17ac667808b10ee58545b2822f00b20e5415482370606000402f81cf0242015c70a8331047607343e98803265a0194568408b8bd6007411b800b045e017c137804f1afa3b8a032c121116605e200ec09f02460ecc2cb84fd29fa022c1d1806f01120dd42f5800b04b60e5411b8305045e0994976801d0db2048403280a7171207945a1401d803a024c3a18ad2803b4c14008400b803a002c044d2a7013d00760008097045e0224076806f0016007400885eb06ea1b6449440ed8a964bb200ec5eb0039029e9848acb06ce2dba04bc00b013d022604b82370bda0c4c671822312be11e404440978016022c04f401d8016025a00acee3009d002e11b800b0552173c02f82d305921c7c3258ce316220ecc00a8025003a04949d384af29ba09040ac8ccf03860a743488f230c224d14aaf80992aea22fc5f082511da9026650d8a2d143e04843b3401d846e0b4c38f82c90c962c441d9802519c6002c00e858f1d264764340895f1e8e0c2a00ec23705a61c7c164864b162216f400d85e3014d002e11b822f07ea002c588871f05a5002e11783b3003a07c40058059051e02645e881a91c0632ec1fa8237053e017c8be871f1d260c2c0de856d199d03ae52c84990001029e11b82d305921c7c79140638412397a02cc1ef159e07b202bc39502aa08dc18c958116c608bc1f58b3d16e64cb440287d50641014605980da808f29341198a76802f0a1c2458f671eea52f418d8f69008e005c0408051006a00147bb8701257601143ec917f100e10747b68f59085e0c342f8858d001a101c10b92fb0fca534c1ac401780de005a023cf691ece0dec00b40078b1a084c6a395a3000d0046008801792c60202008c081219e0afc86680171ece00f4023804502be0574831858d0022029c84580eb04c24a5c3c2878d0f12460c3ab873b00c64314a5e9449288646e402b833900b21eda031d0cb00c6430c19b85310f02) (ReplayFast.packedGroup 6 0x9417c805c805b014408e806502ce01b409e80b900b605040a6802d00bb042c16692f6805b02e4001813505760174016406d80ca059c028811d00da01c4175817a80e31dcc17c802480db014408e92ef02150196032800080b7000402d816700cb004409e8051023a090417f810b060a06dc91f405b80a2047405c80010b46127c115810b001e0302028c0b900a20bf4132830902ce04f4179817b0d3202bc0004051919e014400881670606009405c810b274e04d416688b080a300440b380b90d3205ec17680010b460c0c9d381b702161b6c979404782f2000445985a31126078201bc05b0ec638ca016c61902b500960498001005a01440128037148e0f9402381930b0601941158b9a80cb064c01680a3008e06b4199402d80a2009401b8a471b4e129c39391db07ca000c52b80470e0a064c5038ae115c6168c2da802d0d2e0e5c2ea86611002196c73d8278804b014401b8a472a4e00945a78025008e00dc523819300a208ac59b88cf0b062b22012c0510022011c01b8a470006295c0c9855d12a200940b48bc3178a124c8a584b515ba08ac6b740258326014401b8a470006254452b855d008e01d495380251e66168c16f404780a200dc523872723b601440088ae9032606b40288037148e000c52b8011011608ac5ab8b9d016a092c434876101b2028c5ea403780a2004452c8047006e064c4ff93070001011e01b819300a2004404580a725ce1f4c1d2806c806f00dc02883e500a2004452c806500e2027c5e685a3008d01c60328a570e16056401b8375032606cc05b80930b6a1e949db88f90b461f4c3b088030155019602893a5091601c4049819303660c7c06080650b46366a038c1930366027c15c8bcc808f064c04f81b3063e295c0238d2b0aba2d42032c19316d6000201bca150126064c0288011036600dc0848db301ca34aa01bc19300a2004403289050fa2219401b82d90002028c047807115d1023e9d3805080e3064c98385a32a622b72032c2a900a20c7c0178a4480bb122c6d340518326014406582ff14b201740288a2e80bb0bf403280b5012616dc52981b50e262b24ae0805d15ba1e8c434888523d21b442ee820103fe2b6c52b82c50075019652981b501261c4c9bc9313142901760498a531072017494d40518456014202ec2ff15bd014602e848b14a601c4028815909222b7c120824706962f12028c07100ba122c032824700a101c60328309148e294c68e89ff247e0002032ca5301d60176529822b248a291a02bd241000a56aa028c30906962b72021c07100a1010605184688077001c040402b8102001c953402580be004410d80e501964aa401b895102123cca001c02b00061bc407995aa800700440e0802b0e4e03446d3802507ca00bc01d82f905fa08ac1758d83000601040028575027e4ea4214864501be105c0e9404180223b5c0a181788007258c00381230462000402e86d912d2000c7af8e8680770704393802b004a369c1f28e2702221084ad58cd902721662012cda7038200ac9d38e27005e0094210868b254e040c18082f90bf634dc1da8041047200dc2f394bc804b0be40e08e270e4e00ac017801104560bac64c93a701a200ec0018025000a1b646bd8792804b1a2c66c8aa9254e0c04012887b006e01066e7800080771c9c0e0802b045600bc175821500fe00ac0e080f30c8e1c9c316820f000a4904308802f1b4e00446c182eb042a210407092a9006208340a440399d420192015c2c7156e0b1401740198ac20282008c0110c6618ac9908d1d0002004431593210c660b4c2598286802312cc38e86cf0d460bfc1828d2d24ce25f426f818f00224ea40158018802312cc38e84df0322063c00883e50d9e1a8435182ff060a0bd4696926712fa12dc0ca917d007200ec22483692a3607ca01dd2df07c60ed44998d37084d00e6328854d084624cc1f1401189661c7436786a112fa020c04e80fe801b001c006837509020044332866926864482008c4810022081433183f7223100462408e3e801b001c240868b06ea00341eb8e3e801b003400384810d160dd41eb8056801b001c1ba804109021a2c52b8283051207549a187850f1a460c3b7881b022a116c21683d7223e443ca328461022e44241ad8f82800f001c1ba808f1eea011403780111b261f8c3c787d922fe20ec9a19071062e096c0708091048a0b5417581990421001e1ba806f0022364c3f1878f011e0114003883b2686096c1c88f7321ea2c94837835f236d001e1c6806f00220dd42928d930fb61cc401c87dd0e76001c12f87e30f1e023c02280351076138c2d3804309ce161c2c485630cba199c6cc800d0376057ca704007807201bc00883751b26023c02287d90fca45fc19a83c907760e340bc81fb1ed214c49a181b104b609846b180071eba17bc01d4039871a0dd403780111b261f6419a85250072167404789290aaa1e042f780452686098412d81fb07760f243f2917f1ed23d740d8800700770b541188256807300ec2ae838d008601bc008808f008a0dd46c987dd0fb245fc3f187590f1e20ec01c87df103200d48329073001a057c7d5906d083641a2021c08f008a0dd403780112686098412d8d930fc61e3c41d803b03f61f643f2917f1ed23ddc7ae86031eb208c412b82d52476001a01dc06f12360042006c04306ea)))) (q (q (ReplayFast.packedGroup 6 0x51a425d842280d3000c06580d1001f0e2c039822b000a01dc01e802f275219140078025018605f46c68a89004f0f24000400f8606001466c80570aea01dc15181a70b320e5401e802f002208ac0038551001e009c0c6816f14d61c2c193802d00d21f4c1d29278804f001466c80570aea0a8c0d38599004e00f203bc073072208ac002856f0aea0dd468380cd1d420f9403a825b060a0c0c03b864b047e40340cb808703fa12ec3aa827303e9021e003828114224c247888203144d01de18182ef000a15bcaee94a5033a06a40ab847508f501d600b80050ade0094061817d00ee001c325823f1b3638341e3930880e708ac0028cd900ae005c07e807304ea01d40668ea107ca0c1c38c8087053204a4185824f03ea0e9c6a14087802e09d42b78077abba52941d64075807a0a8c017825280e701dc04f82a30999005e00b82ef05f20c0c0658005002e016c182838b00e600bc70b4073807a36dc6834017804a001403280010902011400b83c901e901a60bc802d015a2882025c05b047a0c0c177804a806b120401a40518b8605ac08c8c1c808f3f4c094401981023ddc87b90d101ee2672005c02d009e011c00c837512a2016400581bf05f201440038011054201a40dc807280d300440aa90f280a3001c02c800b037e0044154802d03660554695401980320be402340198032013c0038375099e02540168051013606cc00080690b46283c0dc8d2a8033011c12d8375254e254400c8f3300ea032c10d957680eb0dd495380750652020203ac04700ea013a039c073087501d6016801105f2001c0dc84fb01e210ec15e8073a60e287a023c04706ea4a9c03a917d0101011e03a8025009e00440058059037e28ac0238007005a0a840d9861900e5011e012804f0e4e01645158011005a0a846d391db0916011c4fd4075804a0dd4953804f002225441548d1d03c608ac04a82eb034a01d40058059054228ac5098a230c3204b203ac26904ce3cd47d68ec280e70cf4064405980ea00b2005c00b02f1013e1ba805e80870c5c1358ec48083066c2fb403389fa1724263889e803b0b4c68e8286800f001c0198001005a06d402084990112013c00e4041800e2a0a00ec66f0db6497a003c02d003a0c240198007008209040464041851a1c4c1748000800f00741848033000e286ca81830505ea009404482470e26010457780bb00010106389834b03b2122c000929b10624c4c3de87fb072e02ec5768ad715e64dc42e58c9115d500ce0038a7c803b02240038a1b1502157400e8a7d005a29dc66e8033000100760038a7d0002001c54080d50112286c2ae8265005a00cc912877f26260074519403389361264501830915050076016801d0002001c54080d50112286c2ae8265009e00ccac7836124de0b446838309072a280c24d80410146523c0c08f710db611aca894033809e02242ce85a111c600b40038a8101aa286c2ae8265073e29e49cc9547011e19ac31e8835106e16cc184843b10261d7c24d80411a42028c0218185016201cc1a38160803b022400392a7068204ac4a88a1b0066041400e8bfa8067001c53e800701aa099495383410256254426b9547106a1b8443f86731af2016479440078066001c02c8a72806700cc04480070022286c00080870aa2157c0b28a9306321c1c2d182d717e64e9c57780a31aea160c24f875d0ec22e7c3fc885d10d20f342ed83950db6278c76386ba810f001c0448001006600440438165152601a49d38aee810f022400080110132021c0348a82810f026400080070112004408085a3014e4a9c04340a780220404000849f0112168c0038a1b2a6221a43e489631e6244ac04184a7019603e4750952d07fe214a04cc03301324e9c09740998066026400380891436029c4b193a70002004457e85a32a6244ac43480830ec20f646e580d6814f001c95380330002022400893a7014e2bf2019ca81000e4a9c01940698b4601a2019c00712a204ac0448f2914e611440198a78814f168c79940a18196061c0c1851505ce117a04cc0990e42022400891db00023c542d1810115fa028c7554099800e4a9a04bc0cb0436008e9119078800f00041f2808900222a0c0038a7b0022001c011809705ca286a04bcc25018e305c6078707090d008e1f293a7000e00440508097014602640808171004603e204bc09715fa2bcc0118af4814300449d380a1025e025c57e8af3001e0cca050d3a70022003c016808915060d3453b409f8aea07d41658598813b397c10382f6800f0224003800f002200b45418a0301460ccc1f28a76800f12ac9d28a810022537406783031506286c008804f1aaa0b4c003803b002202742a885912ac102760128d5505a6186487b929521e5008e0118f8a81270484000408f84aa286c1a28a8081170ca401d40198cb20062043c383193901b62f3808680cb12041ae90f680bb13cc27e85430a8e152c15685208037210400d405b850601fc0124023804621a2028cac500222af2016c02d02ce014417f810a80a3053401681670002016c09e8051023a18241828024805b02e4000805b027a014408e8249005a4e2c07d405b8022059c02d8003026a000405c85a3005a03ec028811d25b21ce40ba889107ca21949da80e280b7000401680fb00a2047405e810a805b02e4032816700b60504028811d005a) (ReplayFast.packedGroup 6 0x1ec549803f003100260658007000609d401280fd021a08f400a802f06ea003c00480ed00f6462ca4c81cd05ea1f3c3d7826d004208941138041060d00860068081268a005c01088bb1db2019c65f402f802a032c0018275020625448c59499005e0abc1798b7b044a067426540158196000c13a800d01fa00c422c841f233e00e401b81e9060e060c2c88015018900e600182750062107c8cf8603293236a41718421090a003417984590c220094aaf80cb0436001c9a2810d047a2ae4771817f15261c5401c8225044e132c0d583270f9e1ebc4ac826c8073003476b81d112522b345ba87851f8a0df2018c0cb000609d400680fd0d1600e401b8225044e07a41838299053604a401882e105ea010626584dd018900e6006800304ea006c01280070d1601ec00c80cb006e08941138299053604a401c82f5152600fe30c8a90807347041858b2d084500de00680339dae005a018d1c12a360c2c2118f971659006e012800d1e5a09a417840158d16006c20f919f2341000e00a800304ee0ca41698003002a0ca4006893d00620e4c90380390196180c13b867f0cf200cc06e870f071e007c36f8372806700540018329001a24f40188393240e00e4065867f127a116413b8b171b1200da018c0030652005413b82d30006005413b8ab700060054194828f007219e433f80cb127a116413b8b171b121a041858053199d000e00a8005001a09dc301949908b21844019832d002e000c11580311e82356a019c015000a003413b8025000e005c15b810f007e2aac0408385006500d6801803c8067003418782b70102011410390f3009a41ba010c00d1b1e484476e40158066008413780250652010c1ba80150aa2032c003821b061e00d449481f907320102021c021065200cc1378025008600542a880cb000e005c01a821b061e07e402084eb12b5010602090231e723ef41a98fb0808309ac7ab9057009a408200ac04300420ca4019826f004a00d4494820703f2010400680150e023eea01ac0cb043600d2021c021065200cc13780250196005c10d8059006b00340218eb911161f648bf93391d7609ac77440338042005c194826f004a00cc10381f90196067c1cc803480831db42144035a08e09ac7db4033801a3b041358f16804300d4010837512364d0c006850b09020194103804504d63ddc6fc8032806b00d4012801718ca3d843c2917f008100d6240835d196d008600680210a161204022806504d603d47bb8df9079200d41c28177040e00ce026907280430094632801705f23d8406587850f1a086c8bf87e10096008402c8d928043009400682f9019602040108d7b2b561a2c66c82f71b9e0c0402f814709b200cc6c0889f005e04c2025c00d00a2016402540519d563c5499c8ee080970be4182804a808301041018f67219e04dc8314041801a3aac78a81371dc100fe0068040807709ac6eb40378616034ca8c402d98862c92006c00d002d008e88f80231f0500ae0059342803b082c3ca81cc801b00b4953806f001a51bca368d6d04ea00ac00e813305f22202006c02d254e0dd4afb806f1ada00ac102802d04b60034002911f1f060be404b400da54e258c006402d88160094037802d04ce35b4015402d804a08c40378d6d0056081415b825d0902001c002832f01d20d447ec4021801635e200ec00f19f9005e00b801d144e001c0499308803b007400bc22b002d00760038011005a06cc516817902aa000409080c0800700dc39192a70d1a18e41ba822b007600740288091028a1634001806f2abe1b643c9803f08ca008435b86ef2af206b405a80db0fb216dc383875b22fe120a01dc72300c209c201bc2f90e4608ac76b84bf0ed201740f7401d8652261a00bc2ff02f2005c513801d000616dc1108a2c802f000401687270022000c0bc8a2d0b06476c4fd40038006005a014c5a3035e076a001c0cb05fe290c00080cb005202940018a3d003a00da014c029148100de33786db015d00a6000802d019602942ae8029147a052c17f8a42805300a402c8a35006e0f9451c4037814a00b4065803705fa27f2014c6590052002c51a402980d228f432c8071014a15740348029089e563c02a803b00ae0b3a014c0a5005a00741ba8071079e157403493990cd61cf4014833f106a20dc37085b10b6606140598055102621942ec851b2b1e28ec21c874d086d01c6052855d00d228f40168433147101560d182b500a901a60658057004a0aec034808b0cb2002c0bf406980ae01a42ae80250576009430c82cd063901a60088a4280af0be4065405194c608140fb901e803b06d401640178196005c5a1801d119e2b1a00ec017168600740038003031206b40ac8011168a05e459f833106662d0400583e5167900760c48179002e2d0c0088b45260e2cfa00bc0cb05fe2d1417e8ac700e20bac59c4009801e001463280090dd6476c0a781c50252049c0b9800f000a00940ac80ed06ea0c2417982fd2316001c68e801d00a209940be80c3061e0c8c232818b0fa5002608f811b029e0bf40e2886f1a3a0024094400f800a005c007830319b20bcc17e816d02e656e40a781c5084608a48e08074801f005c002856f0aea015c66c8069071601cc065800f2b86365c45a400f8aea001400b805700d201cc00780ca80e7336417f8723054e232428285990342)) (q (ReplayFast.packedGroup 5 0x5c0058ea1001e4d0c1ba8082801f003402881f90071002e007800b00120094161827b0652004c065400b8012009413d800f002e09f4006915118ca07543c2917f00920c0c19480cb04360bbc182800b01da039c9a1805103f200e4112887703d200fc0768153251210a41268106801f0ca4065821b0012009413d800d22a209f400b828903aa1e148bf8037001e004416191671dc64d0a008c02504f609f40069151051207543c2917f0652032c10d802b001d002612d80030652032c00c800905160b2433d8683002205cc02392b9052a00ea008c0090032005c14586830cf6096c19482c90aa2032c00382a90006008c008830b0062075c28a801d043e00b4149817f152600a450240319d42539410f808280471a0c33d825b06520b2406582a5007616a411281870a2a1d240ec80ee8013096c00c83290196086c00b81c90396000c0118bbd08420b2433f8679007a00c402392b9052a013c0044031977a19e433f862b0065008e12d80190652001c00b82a900060a2c1648f251c86532c32582650bd20c843e98777004602a401e4023821a0ca4065821b000600c414a80470616252c5038cbb027628440b14019803224f40114019802e003400c8bbd00820bcc00080bf008600d402f40438c5609fc035404180322ef433c867f0c56096c019c329059218b4019403d801a027201dcea1007900ce19480cb00060c2c05094e5245e0b9a011c003007623c419482590196098c10d8023006500de0068036807f08941948125043201f40a886b08073003432f904526723d3a01bcbe12aea4ce445f4009801a2f840049575125e22fa019c00300760b0404288f104b2098c1a98f3a806300345f080092aea0d4c45f4019800600346784015801a043c00c8015010100be0068205040e0202016c059002d008e03c8f3a8043000c03f80050059007e8319339219d006e00185e71e4d0066006820504063b9c9118f32802b0034087820721e6488c8374013844e150caee8879003e3542007c00d00a2081c0114009801207e41a74009801a39f2001c00304ea002455b800905220ca40658003001e0024001828b0026002400182750652032c1478ea101fa0f54341858f0b8a00540fa824f0616004401e401580120ca4065828f1d42020a009c00900060a2c001827500120aa4012810d047a0ca400381cd0f9e1ebc136861101960a3c75082a31e45003e0e281288013000c13a80fd001a002419782eb04560bf46d4918b0d1e13fc27b813f002e004c0f88ed68013000c13a8007001245842fd936f09fe13dc17a80150032003c4924019801a26040194015804a003418a868b0036) (q (ReplayFast.packedGroup 2 0x18c0004007802e002c0048003000a016c0128057043600349a28c6503aa1e148bf800f0f4e0be40039343005a02041a182b106ee000417b8ea71b9e0c6c29c841d1e31003e004800d00a2080c00f8f668017002401280570436005400b40098012009413d800d22a209f463281d50f0a45fc19480cb0436) (ReplayFast.packedGroup 1 0x70012000c000800500da05f401380c28003005c004800d000e00bc00d80210842)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33461 : (runProg 6 (evenMask 217) (s33461,get4 s33461 0) p33461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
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
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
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
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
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
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [27, 57] [30] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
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
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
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
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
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
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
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
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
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
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h18 h76 h84 h86 h88 h94 h98 h102 h104 h106 h108
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u82 := (R u18 Z864 18)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s33461 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3684,Z7146,(R u1 Z3 1)⟩,⟨Z980,(R (R Z4908 u12 12) u76 76),Z980,Z980⟩,⟨Z2095,(R Z5719 u102 102),Z2095,Z2095⟩,⟨(R u113 Z2946 113),(R Z6535 u98 98),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3861,(R Z7465 u85 85),(R Z189 u76 76)⟩,⟨(R u94 Z1333 94),(R (R Z5010 u12 12) u76 76),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2342,Z5826,Z2342,Z2342⟩,⟨Z3112,(R (R Z6684 u108 108) u118 118),Z3112,Z3112⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4112 u12 12) u76 76),(R Z7740 u98 98),(R u65 Z446 65)⟩,⟨(R u94 Z1542 94),Z5151,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2532 113),(R Z6052 u70 70),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3263 127),(R Z6824 u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4710,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1828,(R (R Z5281 u84 84) u102 102),Z1828,Z1828⟩,⟨(R Z2698 u84 84),Z6270,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3465,(R (R Z6997 u70 70) u98 98),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3735,(R Z7306 u85 85),(R u65 Z26 65)⟩,⟨(R Z1153 u24 24),(R (R (R Z4929 u12 12) u76 76) u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2181 106),Z5750,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z2992,(R (R Z6564 u98 98) u118 118),Z2992,Z2992⟩⟩,⟨⟨Z258,Z3886,(R (R Z7592 u98 98) u108 108),Z258⟩,⟨Z1389,(R (R (R Z5028 u12 12) u76 76) u102 102),Z1389,Z1389⟩,⟨(R Z2369 u42 42),Z5930,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u127 Z3151 127),(R Z6712 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4211 u84 84),(R Z7767 u98 98),(R u106 Z504 106)⟩,⟨(R (R Z1627 u24 24) u30 30),Z5169,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 Z2549 49),(R Z6088 u70 70),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3296 127),Z6855,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4747 u12 12) u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1894,(R Z5455 u102 102),Z1894,Z1894⟩,⟨Z2765,(R (R Z6311 u85 85) u98 98),Z2765,Z2765⟩,⟨Z3538,(R Z7026 u70 70),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3767,(R Z7358 u98 98),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1239,(R (R Z4964 u12 12) u76 76),Z1239,Z1239⟩,⟨Z2235,Z5775,Z2235,Z2235⟩,⟨(R u63 Z3030 63),(R Z6595 u118 118),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4034,(R Z7632 u118 118),(R u79 Z328 79)⟩,⟨Z1416,(R (R Z5054 u12 12) u76 76),Z1416,Z1416⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5984,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3201 u30 30),(R Z6738 u98 98),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u15 Z630 15),Z4454,(R Z7843 u108 108),(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5214 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2623 113),(R Z6131 u98 98),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3342,(R Z6892 u70 70),Z3342,Z3342⟩⟩,⟨⟨(R u79 Z794 79),Z4849,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1933,(R Z5533 u102 102),Z1933,Z1933⟩,⟨(R u127 Z2841 127),(R Z6411 u98 98),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3593,(R Z7069 u85 85),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3827,(R Z7422 u85 85),(R u65 Z117 65)⟩,⟨(R u18 Z1296 18),(R (R Z4985 u12 12) u76 76),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2295,(R Z5803 u102 102),Z2295,Z2295⟩,⟨Z3085,(R Z6655 u108 108),Z3085,Z3085⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z4078 u12 12) u76 76),(R Z7665 u118 118),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u94 Z1479 94),Z5107,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2509 49),Z6016,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3241 63),(R (R Z6783 u85 85) u98 98),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z693,Z4546,Z693,Z693⟩,⟨Z1796,(R Z5254 u84 84),Z1796,Z1796⟩,⟨Z2667,(R Z6163 u118 118),Z2667,Z2667⟩,⟨Z3397,(R Z6962 u70 70),Z3397,Z3397⟩⟩,⟨⟨Z936,(R Z4874 u102 102),Z936,Z936⟩,⟨(R u104 Z2013 104),(R Z5589 u102 102),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u104 Z2891 104),(R Z6456 u98 98),(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3639,Z7109,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3699,(R Z7166 u108 108),(R u1 Z9 1)⟩,⟨Z990,(R (R Z4915 u12 12) u76 76),Z990,Z990⟩,⟨(R Z2105 u42 42),(R Z5723 u102 102),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u113 Z2955 113),(R Z6546 u98 98),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3873,(R (R Z7480 u85 85) u108 108),(R (R Z193 u76 76) u84 84)⟩,⟨Z1356,(R (R Z5015 u12 12) u76 76),Z1356,Z1356⟩,⟨Z2347,Z5853,Z2347,Z2347⟩,⟨(R Z3120 u108 108),Z6691,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4119 u12 12) u76 76),(R Z7745 u98 98),(R u65 Z452 65)⟩,⟨(R u94 (R u86 Z1546 86) 94),Z5155,(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u113 Z2536 113),(R (R Z6063 u70 70) u98 98),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3267 63),Z6828,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4733 u12 12) u76 76),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1838,(R Z5288 u84 84),Z1838,Z1838⟩,⟨(R u49 Z2705 49),Z6278,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3491,(R Z7001 u70 70),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3742,Z7329,(R u65 Z30 65)⟩,⟨(R Z1181 u85 85),(R (R (R Z4934 u12 12) u76 76) u84 84),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),(R Z5755 u102 102),(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨Z3002,Z6571,Z3002,Z3002⟩⟩,⟨⟨(R Z271 u22 22),(R (R Z3976 u12 12) u76 76),(R Z7596 u98 98),(R Z271 u22 22)⟩,⟨Z1394,(R (R Z5035 u12 12) u76 76),Z1394,Z1394⟩,⟨Z2377,(R Z5955 u70 70),Z2377,Z2377⟩,⟨(R u127 Z3163 127),(R Z6719 u70 70),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4251 u84 84),(R Z7788 u108 108),(R u15 Z524 15)⟩,⟨(R u94 (R u88 Z1643 88) 94),Z5183,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R (R (R Z2593 u82 82) u98 98) u118 118),(R (R Z6095 u70 70) u118 118),(R (R (R Z2593 u82 82) u98 98) u118 118),(R (R (R Z2593 u82 82) u98 98) u118 118)⟩,⟨Z3316,(R Z6875 u108 108),Z3316,Z3316⟩⟩,⟨⟨(R u79 Z757 79),Z4757,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1912,Z5463,Z1912,Z1912⟩,⟨(R Z2777 u22 22),(R Z6320 u85 85),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3559,(R Z7031 u70 70),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R (R (R Z87 u70 70) u82 82) u98 98),Z3793,Z7367,(R (R (R Z87 u70 70) u82 82) u98 98)⟩,⟨(R Z1259 u17 17),(R (R Z4969 u12 12) u76 76),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R Z2240 u108 108),Z5780,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3050 127),Z6607,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4050 u12 12) u76 76),(R (R Z7647 u98 98) u108 108),(R u79 Z341 79)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5059 u84 84),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5994,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u94 Z3216 94),(R Z6764 u85 85),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u79 Z645 79),Z4466,(R (R Z7848 u108 108) u118 118),(R u79 Z645 79)⟩,⟨(R Z1736 u42 42),(R Z5223 u84 84),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2634 113),Z6139,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3353,(R Z6900 u70 70),Z3353,Z3353⟩⟩,⟨⟨(R u18 Z878 18),Z4856,(R u18 Z878 18),(R u18 Z878 18)⟩,⟨Z1943,Z5548,Z1943,Z1943⟩,⟨(R u127 Z2850 127),Z6420,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3613,(R Z7076 u85 85),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3831,(R Z7428 u85 85),(R u65 Z128 65)⟩,⟨(R u18 Z1303 18),(R (R Z4989 u12 12) u76 76),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2318,(R Z5807 u102 102),Z2318,Z2318⟩,⟨Z3091,Z6663,Z3091,Z3091⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4084 u12 12) u76 76),(R (R Z7680 u108 108) u118 118),(R u1 Z411 1)⟩,⟨(R Z1499 u85 85),Z5114,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u49 Z2515 49),(R Z6023 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3249 127),(R Z6792 u85 85),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z704,Z4578,Z704,Z704⟩,⟨Z1809,(R Z5264 u84 84),Z1809,Z1809⟩,⟨Z2671,(R Z6234 u85 85),Z2671,Z2671⟩,⟨Z3413,(R Z6973 u70 70),Z3413,Z3413⟩⟩,⟨⟨Z960,Z4880,Z960,Z960⟩,⟨(R u104 Z2063 104),(R Z5621 u102 102),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u88 Z2903 88),(R Z6473 u108 108),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3647,Z7115,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3706,Z7171,(R (R u1 Z18 1) u17 17)⟩,⟨(R (R Z1044 u17 17) u22 22),(R (R Z4920 u12 12) u76 76),(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨(R u106 Z2112 106),Z5731,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z2965,(R (R Z6552 u98 98) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z200 1),Z3877,(R Z7573 u108 108),(R u1 Z200 1)⟩,⟨Z1370,(R (R Z5019 u12 12) u76 76),Z1370,Z1370⟩,⟨Z2352,Z5864,Z2352,Z2352⟩,⟨Z3124,Z6700,Z3124,Z3124⟩⟩,⟨⟨Z476,Z4146,(R (R Z7757 u98 98) u118 118),Z476⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5160 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2541,(R Z6071 u70 70),Z2541,Z2541⟩,⟨(R u63 Z3271 63),(R Z6844 u98 98),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4738 u12 12) u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 Z1863 104),(R Z5308 u84 84),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u49 Z2717 49),(R Z6288 u118 118),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3498,(R Z7008 u70 70),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z35,Z3758,Z7334,Z35⟩,⟨(R u88 Z1216 88),(R (R Z4953 u12 12) u76 76),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2197,(R Z5759 u102 102),Z2197,Z2197⟩,⟨(R u106 Z3008 106),(R Z6583 u108 108),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u15 Z302 15),Z3994,Z7604,(R u15 Z302 15)⟩,⟨Z1399,(R (R Z5045 u12 12) u76 76),Z1399,Z1399⟩,⟨Z2384,Z5966,Z2384,Z2384⟩,⟨Z3175,(R (R Z6726 u70 70) u108 108),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z551 79),Z4370,Z7795,(R u79 Z551 79)⟩,⟨(R u88 Z1649 88),Z5188,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2597 49),(R Z6100 u70 70),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3320,(R Z6879 u118 118),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z762 15),(R Z4770 u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1919 u102 102),Z5472,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2808 63),(R Z6336 u85 85),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3572,(R Z7053 u85 85),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3810,Z7394,(R u1 Z92 1)⟩,⟨Z1282,(R (R Z4974 u12 12) u76 76),Z1282,Z1282⟩,⟨Z2250,Z5785,Z2250,Z2250⟩,⟨(R u127 Z3061 127),Z6615,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z353,(R (R Z4062 u12 12) u76 76),(R Z7651 u98 98),Z353⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5065 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2475 u40 40),Z5999,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3232 63),Z6770,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4515,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1782,(R Z5227 u84 84),Z1782,Z1782⟩,⟨Z2647,(R Z6150 u108 108),Z2647,Z2647⟩,⟨Z3372,(R Z6928 u70 70),Z3372,Z3372⟩⟩,⟨⟨(R (R u18 (R Z887 u17 17) 18) u22 22),Z4862,(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨Z1990,(R Z5555 u102 102),Z1990,Z1990⟩,⟨Z2860,Z6435,Z2860,Z2860⟩,⟨Z3617,(R Z7097 u98 98),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z147,Z3843,(R (R Z7432 u85 85) u118 118),Z147⟩,⟨Z1317,(R (R (R Z4993 u12 12) u76 76) u102 102),Z1317,Z1317⟩,⟨Z2328,(R Z5811 u102 102),Z2328,Z2328⟩,⟨Z3095,Z6670,Z3095,Z3095⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4090 u12 12) u76 76),Z7684,(R u1 Z423 1)⟩,⟨(R u94 Z1533 94),(R Z5139 u102 102),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6028,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u127 Z3253 127),(R Z6813 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u94 Z713 94),Z4634,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1815,(R (R Z5268 u84 84) u102 102),Z1815,Z1815⟩,⟨Z2684,Z6246,Z2684,Z2684⟩,⟨Z3420,(R Z6978 u70 70),Z3420,Z3420⟩⟩,⟨⟨(R Z966 u84 84),Z4895,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z2074 104),(R Z5708 u102 102),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u49 Z2920 49),Z6482,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3665,(R Z7129 u98 98),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3729,(R (R Z7297 u85 85) u98 98),(R u65 Z22 65)⟩,⟨(R Z1049 u17 17),(R (R (R Z4925 u12 12) u76 76) u84 84),(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨Z2135,Z5746,Z2135,Z2135⟩,⟨Z2978,(R Z6559 u98 98),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z233 65),Z3881,Z7577,(R u65 Z233 65)⟩,⟨Z1381,(R (R (R Z5024 u12 12) u76 76) u102 102),Z1381,Z1381⟩,⟨Z2362,Z5871,Z2362,Z2362⟩,⟨(R u63 Z3128 63),Z6706,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z4172,(R (R Z7762 u98 98) u108 108),(R (R Z485 u12 12) u42 42)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5164 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R (R Z6082 u70 70) u108 108),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨(R u127 Z3291 127),Z6850,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4742 u12 12) u76 76) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1885,(R Z5422 u102 102),Z1885,Z1885⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z6301 u85 85),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3522,(R Z7013 u70 70),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3762,Z7342,(R u1 Z39 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z4958 u12 12) u76 76),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2214,Z5765,Z2214,Z2214⟩,⟨Z3018,Z6590,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z315 15),(R Z4014 u102 102),(R Z7626 u108 108),(R u15 Z315 15)⟩,⟨Z1407,(R (R Z5050 u12 12) u76 76),Z1407,Z1407⟩,⟨(R u106 Z2393 106),Z5978,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3194,(R Z6730 u70 70),Z3194,Z3194⟩⟩,⟨⟨(R Z562 u76 76),Z4426,(R (R Z7810 u108 108) u118 118),(R Z562 u76 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5210 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2609 49),Z6120,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3325,(R Z6885 u70 70),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z786 79),(R Z4776 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1929,Z5503,Z1929,Z1929⟩,⟨(R u63 Z2826 63),(R Z6348 u85 85),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3579,Z7062,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3816,(R Z7411 u85 85),(R u1 Z104 1)⟩,⟨Z1287,(R (R Z4978 u12 12) u76 76),Z1287,Z1287⟩,⟨(R (R Z2265 u12 12) u42 42),(R Z5792 u102 102),(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨Z3071,(R Z6623 u118 118),Z3071,Z3071⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4070 u12 12) u76 76),(R Z7658 u118 118),(R (R Z377 u24 24) u40 40)⟩,⟨Z1465,Z5098,Z1465,Z1465⟩,⟨(R u104 Z2494 104),Z6008,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3237 63),(R Z6777 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z671,Z4538,Z671,Z671⟩,⟨Z1787,(R (R Z5238 u84 84) u102 102),Z1787,Z1787⟩,⟨Z2660,Z6156,Z2660,Z2660⟩,⟨Z3380,(R (R Z6934 u70 70) u85 85),Z3380,Z3380⟩⟩,⟨⟨Z922,(R Z4870 u102 102),Z922,Z922⟩,⟨(R u104 Z2004 104),Z5562,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6444 u118 118),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3632,Z7104,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3854,(R (R Z7450 u85 85) u98 98),(R Z163 u12 12)⟩,⟨Z1324,(R (R Z5006 u12 12) u76 76),Z1324,Z1324⟩,⟨Z2338,(R Z5815 u102 102),Z2338,Z2338⟩,⟨Z3101,(R Z6680 u108 108),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4104 u12 12) u76 76),(R Z7733 u98 98),(R u65 Z434 65)⟩,⟨(R u94 (R u86 Z1537 86) 94),Z5145,(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨(R u113 Z2528 113),(R Z6038 u70 70),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3257 127),(R Z6819 u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4680,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1821,(R Z5274 u84 84),Z1821,Z1821⟩,⟨Z2694,(R Z6256 u98 98),Z2694,Z2694⟩,⟨Z3458,(R (R Z6992 u70 70) u98 98),Z3458,Z3458⟩⟩,⟨⟨(R u18 Z973 18),Z4900,(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R u104 (R Z2079 u102 102) 104),Z5714,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u49 Z2932 49),Z6489,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3672,(R (R Z7135 u98 98) u118 118),Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3686,Z7148,(R u1 Z4 1)⟩,⟨(R u18 Z984 18),(R (R Z4910 u12 12) u76 76),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z2096,(R Z5720 u102 102),Z2096,Z2096⟩,⟨(R u113 Z2947 113),(R Z6536 u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3864,(R (R Z7466 u85 85) u118 118),(R Z190 u84 84)⟩,⟨(R Z1338 u82 82),(R (R Z5011 u12 12) u76 76),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2343,Z5828,Z2343,Z2343⟩,⟨Z3115,(R Z6686 u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4114 u12 12) u76 76),(R Z7742 u98 98),(R u65 Z447 65)⟩,⟨(R u94 (R u86 Z1543 86) 94),Z5152,(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨(R u113 Z2533 113),(R Z6054 u70 70),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3264,Z6825,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z734 15),Z4714,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1832,(R (R Z5282 u84 84) u102 102),Z1832,Z1832⟩,⟨(R Z2699 u84 84),Z6272,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3467,(R (R Z6998 u70 70) u98 98),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3738,Z7320,(R u65 Z27 65)⟩,⟨(R Z1154 u24 24),(R (R (R Z4931 u12 12) u76 76) u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),Z5751,(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨(R u106 Z2994 106),(R Z6566 u98 98),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z262,Z3963,(R Z7593 u98 98),Z262⟩,⟨Z1390,(R (R Z5030 u12 12) u76 76),Z1390,Z1390⟩,⟨(R Z2370 u42 42),(R Z5934 u108 108),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u127 Z3152 127),(R Z6713 u70 70),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4215 u84 84),(R (R Z7768 u98 98) u118 118),(R u106 Z505 106)⟩,⟨(R (R Z1628 u24 24) u30 30),Z5171,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6090 u70 70),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨(R u127 Z3297 127),(R Z6858 u108 108),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4748 u12 12) u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1896,Z5456,Z1896,Z1896⟩,⟨Z2767,(R (R Z6312 u85 85) u98 98),Z2767,Z2767⟩,⟨Z3542,(R (R Z7028 u70 70) u108 108),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3769,(R Z7359 u98 98),(R u1 Z44 1)⟩,⟨Z1241,(R (R Z4965 u12 12) u76 76),Z1241,Z1241⟩,⟨(R Z2236 u108 108),Z5776,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3037 63),(R Z6596 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4038,(R Z7643 u98 98),(R u79 Z331 79)⟩,⟨Z1424,(R (R Z5055 u12 12) u76 76),Z1424,Z1424⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5990 u98 98),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3203 u30 30),Z6745,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u15 Z631 15),Z4458,(R (R Z7844 u108 108) u118 118),(R u15 Z631 15)⟩,⟨(R Z1733 u42 42),(R Z5218 u84 84),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2624 113),(R Z6132 u98 98),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3345,(R Z6893 u70 70),Z3345,Z3345⟩⟩,⟨⟨(R Z810 u76 76),(R Z4850 u102 102),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1934,(R Z5542 u102 102),Z1934,Z1934⟩,⟨(R u127 Z2846 127),(R Z6412 u98 98),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3594,(R Z7070 u85 85),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3828,(R (R Z7424 u85 85) u98 98),(R u65 Z118 65)⟩,⟨(R u18 Z1297 18),(R (R Z4986 u12 12) u76 76),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2300,(R Z5804 u102 102),Z2300,Z2300⟩,⟨Z3086,(R Z6656 u108 108),Z3086,Z3086⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z4079 u12 12) u76 76),(R Z7676 u118 118),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u94 Z1480 94),Z5110,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2510 49),Z6018,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3244 63),(R Z6785 u85 85),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z694 u30 30),Z4550,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1799,(R Z5258 u84 84),Z1799,Z1799⟩,⟨Z2668,(R Z6164 u118 118),Z2668,Z2668⟩,⟨Z3399,(R (R Z6969 u70 70) u118 118),Z3399,Z3399⟩⟩,⟨⟨(R Z939 u17 17),(R Z4875 u102 102),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨Z2029,(R Z5599 u102 102),Z2029,Z2029⟩,⟨(R u88 Z2892 88),Z6460,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3641,Z7110,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3701,Z7167,(R u1 Z11 1)⟩,⟨(R Z995 u24 24),(R (R Z4916 u12 12) u76 76),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z2107 u42 42),(R Z5724 u102 102),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2956 113),(R Z6547 u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z194,Z3874,(R Z7568 u98 98),Z194⟩,⟨Z1363,(R (R Z5016 u12 12) u76 76),Z1363,Z1363⟩,⟨Z2348,Z5857,Z2348,Z2348⟩,⟨(R Z3121 u108 108),Z6692,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z455,(R (R Z4120 u12 12) u76 76),(R (R Z7746 u98 98) u118 118),Z455⟩,⟨(R u94 Z1549 94),Z5156,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u113 Z2537 113),(R (R Z6064 u70 70) u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3268 63),(R Z6839 u98 98),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4734 u12 12) u76 76) u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 Z1850 104),(R Z5303 u84 84),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u49 Z2706 49),Z6280,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3493,(R Z7005 u70 70),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3745,(R Z7330 u118 118),(R u65 Z31 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R (R Z4935 u12 12) u76 76) u84 84),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),(R Z5756 u102 102),(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,⟨(R u106 Z3003 106),Z6572,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R Z272 u22 22),Z3978,Z7597,(R Z272 u22 22)⟩,⟨Z1395,(R (R Z5042 u12 12) u76 76),Z1395,Z1395⟩,⟨Z2378,(R Z5956 u70 70),Z2378,Z2378⟩,⟨(R u127 Z3164 127),(R (R Z6721 u70 70) u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4252 u84 84),(R (R Z7789 u108 108) u118 118),(R u15 Z530 15)⟩,⟨(R u94 Z1645 94),Z5184,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨Z2594,(R (R Z6096 u70 70) u118 118),Z2594,Z2594⟩,⟨Z3317,(R (R Z6876 u108 108) u118 118),Z3317,Z3317⟩⟩,⟨⟨Z758,(R Z4759 u102 102),Z758,Z758⟩,⟨Z1913,Z5465,Z1913,Z1913⟩,⟨(R Z2778 u22 22),(R (R Z6330 u85 85) u108 108),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3563,(R (R Z7032 u70 70) u118 118),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z88,Z3794,(R Z7389 u108 108),Z88⟩,⟨(R Z1261 u17 17),(R (R (R Z4970 u12 12) u76 76) u102 102),(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨Z2241,Z5782,Z2241,Z2241⟩,⟨(R u127 Z3051 127),Z6608,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4052 u12 12) u76 76),(R Z7648 u98 98),(R u79 Z343 79)⟩,⟨(R Z1442 u84 84),(R Z5062 u84 84),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5995,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u94 Z3219 94),Z6766,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u79 Z646 79),Z4482,(R Z7849 u118 118),(R u79 Z646 79)⟩,⟨(R Z1737 u42 42),(R Z5224 u84 84),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2635 113),Z6140,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3355,(R Z6919 u70 70),Z3355,Z3355⟩⟩,⟨⟨(R u18 Z879 18),Z4857,(R u18 Z879 18),(R u18 Z879 18)⟩,⟨Z1944,Z5550,Z1944,Z1944⟩,⟨(R u127 Z2852 127),Z6428,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3614,(R Z7079 u85 85),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3832,(R (R Z7429 u85 85) u108 108),(R u65 Z129 65)⟩,⟨(R u18 Z1308 18),(R (R Z4990 u12 12) u76 76),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2319,(R Z5808 u102 102),Z2319,Z2319⟩,⟨Z3092,Z6664,Z3092,Z3092⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4086 u12 12) u76 76) u102 102),(R Z7681 u108 108),(R u1 Z414 1)⟩,⟨(R u94 (R u86 Z1528 86) 94),Z5116,(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u49 Z2516 49),(R Z6024 u118 118),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3250 127),Z6806,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u94 Z707 94),Z4582,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1812,(R Z5265 u84 84),Z1812,Z1812⟩,⟨Z2678,(R Z6236 u85 85),Z2678,Z2678⟩,⟨Z3415,(R Z6974 u70 70),Z3415,Z3415⟩⟩,⟨⟨Z961,Z4882,Z961,Z961⟩,⟨(R u104 Z2064 104),(R Z5623 u102 102),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6474 u108 108),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,⟨Z3649,(R Z7116 u118 118),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3719,(R Z7172 u118 118),(R u65 Z19 65)⟩,⟨(R (R Z1045 u17 17) u22 22),(R (R (R Z4922 u12 12) u76 76) u84 84),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨(R u106 Z2113 106),Z5739,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z2966,(R Z6555 u98 98),Z2966,Z2966⟩⟩,⟨⟨(R u1 Z201 1),Z3878,Z7574,(R u1 Z201 1)⟩,⟨Z1371,(R (R Z5020 u12 12) u76 76),Z1371,Z1371⟩,⟨Z2356,Z5865,Z2356,Z2356⟩,⟨(R u63 Z3125 63),(R Z6702 u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4150,(R Z7758 u98 98),(R (R Z481 u12 12) u42 42)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5161 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2542 49),(R Z6078 u70 70),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3272 63),(R Z6845 u98 98),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4739 u12 12) u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z5309 u84 84),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u49 Z2719 49),Z6290,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3506,(R Z7010 u70 70),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3759,(R Z7338 u108 108),(R u1 Z36 1)⟩,⟨(R u88 Z1218 88),(R (R Z4955 u12 12) u76 76),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2198,(R Z5760 u102 102),Z2198,Z2198⟩,⟨(R u106 Z3010 106),(R Z6584 u108 108),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u15 Z305 15),Z3998,Z7609,(R u15 Z305 15)⟩,⟨Z1401,(R (R Z5046 u12 12) u76 76),Z1401,Z1401⟩,⟨(R u106 Z2386 106),Z5968,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3177,(R Z6727 u70 70),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z555 79),Z4378,(R Z7806 u118 118),(R u79 Z555 79)⟩,⟨Z1659,Z5189,Z1659,Z1659⟩,⟨(R u49 Z2598 49),Z6106,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3321,(R Z6881 u118 118),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z766 15),(R Z4773 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1920 u102 102),(R Z5477 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2811 63),(R Z6338 u85 85),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3574,Z7055,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3811,(R Z7395 u118 118),(R u1 Z101 1)⟩,⟨Z1283,(R (R Z4975 u12 12) u76 76),Z1283,Z1283⟩,⟨Z2259,Z5787,Z2259,Z2259⟩,⟨(R u127 Z3062 127),Z6616,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z354,(R (R Z4064 u12 12) u76 76),Z7652,Z354⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5069 u84 84),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2477,Z6000,Z2477,Z2477⟩,⟨(R u63 Z3233 63),(R Z6774 u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4518 u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1783,(R Z5231 u84 84),Z1783,Z1783⟩,⟨Z2652,(R Z6151 u108 108),Z2652,Z2652⟩,⟨Z3373,(R Z6929 u70 70),Z3373,Z3373⟩⟩,⟨⟨(R u18 (R Z888 u17 17) 18),Z4863,(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨(R Z1999 u40 40),(R Z5556 u102 102),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2870,Z6436,Z2870,Z2870⟩,⟨Z3618,Z7098,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z153,Z3847,(R Z7433 u85 85),Z153⟩,⟨Z1318,(R (R Z5002 u12 12) u76 76),Z1318,Z1318⟩,⟨Z2329,(R Z5812 u102 102),Z2329,Z2329⟩,⟨Z3096,Z6672,Z3096,Z3096⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4092 u12 12) u76 76),(R Z7685 u118 118),(R u1 Z424 1)⟩,⟨(R u94 (R u86 Z1534 86) 94),Z5140,(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u113 Z2525 113),(R Z6030 u70 70),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3254 127),Z6815,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u94 Z716 94),Z4638,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1817,(R Z5269 u84 84),Z1817,Z1817⟩,⟨Z2685,Z6248,Z2685,Z2685⟩,⟨Z3452,(R Z6979 u70 70),Z3452,Z3452⟩⟩,⟨⟨(R Z967 u84 84),Z4896,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z2076 104),Z5709,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u49 Z2921 49),Z6484,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3666,(R Z7131 u98 98),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3730,(R Z7299 u85 85),(R u65 Z23 65)⟩,⟨Z1129,(R (R (R Z4926 u12 12) u76 76) u84 84),Z1129,Z1129⟩,⟨(R u106 Z2168 106),Z5747,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R Z2986 u42 42),(R Z6560 u98 98),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z238 65),Z3883,(R Z7588 u98 98),(R u65 Z238 65)⟩,⟨Z1382,(R (R (R Z5025 u12 12) u76 76) u102 102),Z1382,Z1382⟩,⟨Z2363,Z5872,Z2363,Z2363⟩,⟨(R u63 Z3136 63),Z6707,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u106 Z492 106),Z4175,(R Z7763 u98 98),(R u106 Z492 106)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5166,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2546 49),(R (R Z6083 u70 70) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3292 127),(R Z6851 u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4743 u12 12) u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1886,Z5423,Z1886,Z1886⟩,⟨Z2755,(R Z6302 u85 85),Z2755,Z2755⟩,⟨Z3524,(R (R Z7014 u70 70) u118 118),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3763,(R Z7354 u98 98),(R u1 Z40 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z4960 u12 12) u76 76),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2229,Z5766,Z2229,Z2229⟩,⟨(R u63 Z3019 63),Z6591,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z317 15),Z4018,Z7627,(R u15 Z317 15)⟩,⟨Z1409,(R (R Z5051 u12 12) u76 76),Z1409,Z1409⟩,⟨(R Z2398 u102 102),Z5980,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3198,(R Z6733 u85 85),Z3198,Z3198⟩⟩,⟨⟨Z618,Z4430,(R Z7813 u118 118),Z618⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5211 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2610 49),Z6121,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3326,(R Z6888 u70 70),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z787 79),(R Z4780 u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1930,Z5505,Z1930,Z1930⟩,⟨(R u127 Z2834 127),Z6404,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3585,Z7065,Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z113,Z3817,(R (R Z7413 u85 85) u98 98),Z113⟩,⟨Z1288,(R (R Z4980 u12 12) u76 76),Z1288,Z1288⟩,⟨(R (R Z2266 u12 12) u42 42),(R Z5794 u102 102),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3073,(R Z6624 u118 118),Z3073,Z3073⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4072 u12 12) u76 76),Z7661,(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1469 u30 30),Z5102,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u104 Z2495 104),(R Z6012 u108 108),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3238 63),Z6778,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z676,Z4539,Z676,Z676⟩,⟨Z1788,(R Z5247 u84 84),Z1788,Z1788⟩,⟨Z2664,Z6158,Z2664,Z2664⟩,⟨Z3392,(R (R Z6938 u70 70) u85 85),Z3392,Z3392⟩⟩,⟨⟨Z923,(R Z4871 u102 102),Z923,Z923⟩,⟨(R u104 Z2006 104),Z5563,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6448,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3633,(R Z7105 u118 118),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z164,Z3858,(R Z7453 u85 85),Z164⟩,⟨(R u94 Z1326 94),(R (R Z5007 u12 12) u76 76),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2339,(R Z5816 u102 102),Z2339,Z2339⟩,⟨Z3106,(R (R Z6681 u108 108) u118 118),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4106 u12 12) u76 76),(R (R Z7736 u98 98) u108 108),(R u65 Z437 65)⟩,⟨(R u94 Z1538 94),Z5146,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u113 Z2529 113),(R Z6039 u70 70),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3258 127),Z6820,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4696,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1822,(R Z5275 u84 84),Z1822,Z1822⟩,⟨(R Z2695 u84 84),Z6258,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3460,(R (R Z6993 u70 70) u98 98),Z3460,Z3460⟩⟩,⟨⟨(R u18 Z974 18),(R (R (R Z4904 u12 12) u76 76) u84 84),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z5715,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨Z2935,Z6491,Z2935,Z2935⟩,⟨Z3680,(R Z7136 u98 98),Z3680,Z3680⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3688,Z7149,(R u1 Z5 1)⟩,⟨(R u18 Z985 18),(R (R Z4911 u12 12) u76 76),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z2099,(R Z5721 u102 102),Z2099,Z2099⟩,⟨(R u113 Z2952 113),(R Z6539 u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3866,(R Z7467 u85 85),(R (R Z191 u76 76) u84 84)⟩,⟨Z1341,(R (R (R Z5012 u12 12) u76 76) u102 102),Z1341,Z1341⟩,⟨Z2344,Z5829,Z2344,Z2344⟩,⟨(R Z3118 u108 108),(R Z6687 u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4116 u12 12) u76 76),(R (R Z7743 u98 98) u108 108),(R u65 Z449 65)⟩,⟨(R u94 (R u86 Z1544 86) 94),Z5153,(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨(R u113 Z2534 113),(R Z6056 u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3265 63),Z6826,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4722,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1833,(R (R Z5283 u84 84) u102 102),Z1833,Z1833⟩,⟨Z2700,(R Z6274 u108 108),Z2700,Z2700⟩,⟨Z3488,(R (R (R Z6999 u70 70) u98 98) u118 118),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3739,(R Z7322 u98 98),(R u65 Z28 65)⟩,⟨(R u88 Z1161 88),(R (R (R Z4932 u12 12) u76 76) u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),Z5752,(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨(R u106 Z2997 106),(R Z6567 u98 98),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R Z268 u22 22),Z3971,(R Z7594 u98 98),(R Z268 u22 22)⟩,⟨Z1392,(R (R Z5032 u12 12) u76 76),Z1392,Z1392⟩,⟨(R Z2373 u42 42),(R Z5935 u108 108),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u127 Z3153 127),(R Z6715 u70 70),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4220 u84 84) u102 102),(R Z7774 u118 118),(R Z506 u76 76)⟩,⟨(R Z1629 u30 30),Z5178,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6091 u70 70),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨(R u127 Z3298 127),Z6860,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4749 u12 12) u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1897,Z5461,Z1897,Z1897⟩,⟨(R Z2775 u22 22),(R Z6314 u85 85),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3543,(R (R (R Z7029 u70 70) u108 108) u118 118),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3773,(R (R Z7360 u98 98) u118 118),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1242,(R (R Z4966 u12 12) u76 76),Z1242,Z1242⟩,⟨(R Z2237 u108 108),Z5777,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3045 127),Z6599,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4042,(R Z7644 u98 98),(R u79 Z335 79)⟩,⟨Z1427,(R (R Z5056 u12 12) u76 76),Z1427,Z1427⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5991 u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u94 Z3210 94),(R Z6746 u118 118),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u15 Z632 15),Z4462,(R (R Z7846 u108 108) u118 118),(R u15 Z632 15)⟩,⟨(R Z1734 u42 42),(R Z5221 u84 84),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2632 113),Z6135,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3351,(R Z6895 u70 70),Z3351,Z3351⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4851,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1941,Z5546,Z1941,Z1941⟩,⟨(R u127 Z2847 127),Z6414,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3595,(R Z7073 u85 85),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3829,(R Z7425 u85 85),(R u65 Z126 65)⟩,⟨Z1298,(R (R Z4987 u12 12) u76 76),Z1298,Z1298⟩,⟨Z2312,(R Z5805 u102 102),Z2312,Z2312⟩,⟨Z3087,Z6659,Z3087,Z3087⟩⟩,⟨⟨Z406,(R (R Z4080 u12 12) u76 76),(R Z7678 u108 108),Z406⟩,⟨(R u94 Z1483 94),Z5111,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 Z2511 49),Z6019,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3247 63),(R (R Z6788 u85 85) u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4554 u102 102),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1800,(R (R Z5259 u84 84) u102 102),Z1800,Z1800⟩,⟨Z2669,Z6166,Z2669,Z2669⟩,⟨Z3405,(R Z6970 u70 70),Z3405,Z3405⟩⟩,⟨⟨(R Z940 u17 17),Z4877,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R u104 Z2061 104),Z5607,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6464,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3642,(R Z7113 u108 108),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3703,(R Z7168 u118 118),(R u1 Z12 1)⟩,⟨Z1037,(R (R Z4917 u12 12) u76 76),Z1037,Z1037⟩,⟨(R Z2108 u42 42),Z5729,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2958 113),(R Z6548 u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3875,Z7569,(R u1 Z195 1)⟩,⟨Z1364,(R (R Z5017 u12 12) u76 76),Z1364,Z1364⟩,⟨Z2350,Z5859,Z2350,Z2350⟩,⟨(R Z3122 u108 108),(R Z6695 u118 118),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z459,(R Z4123 u84 84),(R Z7747 u98 98),Z459⟩,⟨Z1553,(R Z5157 u102 102),Z1553,Z1553⟩,⟨(R u113 Z2538 113),(R Z6067 u70 70),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3269 63),(R Z6840 u98 98),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4736 u12 12) u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 Z1851 104),(R Z5306 u84 84),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u49 Z2707 49),Z6282,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3495,(R Z7006 u70 70),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3746,Z7331,(R u65 Z32 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R (R Z4936 u12 12) u76 76) u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2189,(R Z5757 u102 102),Z2189,Z2189⟩,⟨(R u106 Z3005 106),Z6579,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R Z273 u22 22),(R Z3984 u84 84),Z7599,(R Z273 u22 22)⟩,⟨Z1396,(R (R Z5043 u12 12) u76 76),Z1396,Z1396⟩,⟨(R u106 Z2380 106),Z5959,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3165 127),(R Z6722 u70 70),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4336 u102 102),(R Z7790 u108 108),(R u15 Z531 15)⟩,⟨(R u94 (R u88 Z1646 88) 94),Z5186,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u49 Z2595 49),(R Z6098 u70 70),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3318,(R Z6877 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z760 15),Z4766,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1917,Z5469,Z1917,Z1917⟩,⟨(R Z2779 u22 22),(R (R Z6332 u85 85) u108 108),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3564,(R (R Z7034 u70 70) u118 118),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3799,(R (R Z7390 u108 108) u118 118),(R u1 Z90 1)⟩,⟨Z1273,(R (R Z4971 u12 12) u76 76),Z1273,Z1273⟩,⟨Z2247,Z5783,Z2247,Z2247⟩,⟨(R u127 Z3056 127),(R Z6611 u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z4054 u12 12) u76 76) u84 84),(R Z7649 u98 98),(R u79 Z346 79)⟩,⟨(R Z1443 u76 76),(R Z5063 u84 84),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5996,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u94 Z3222 94),Z6767,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u79 Z648 79),Z4508,(R Z7852 u118 118),(R u79 Z648 79)⟩,⟨Z1765,(R Z5225 u84 84),Z1765,Z1765⟩,⟨(R u113 Z2636 113),Z6147,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3357,(R Z6920 u70 70),Z3357,Z3357⟩⟩,⟨⟨(R (R u18 (R Z885 u17 17) 18) u22 22),Z4858,(R (R u18 (R Z885 u17 17) 18) u22 22),(R (R u18 (R Z885 u17 17) 18) u22 22)⟩,⟨(R Z1948 u40 40),(R Z5551 u102 102),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2855,(R Z6430 u108 108),Z2855,Z2855⟩,⟨Z3615,(R Z7081 u85 85),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3841,(R Z7430 u85 85),(R u65 Z130 65)⟩,⟨(R Z1311 u30 30),(R (R Z4991 u12 12) u76 76),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2326,(R Z5809 u102 102),Z2326,Z2326⟩,⟨Z3093,(R Z6667 u118 118),Z3093,Z3093⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4087 u12 12) u76 76) u102 102),Z7682,(R u1 Z415 1)⟩,⟨(R u94 Z1529 94),Z5127,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2518 49),Z6026,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3251 127),(R Z6808 u98 98),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u94 Z709 94),(R Z4614 u102 102),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1813,(R Z5266 u84 84),Z1813,Z1813⟩,⟨Z2679,Z6242,Z2679,Z2679⟩,⟨Z3417,(R Z6976 u70 70),Z3417,Z3417⟩⟩,⟨⟨(R Z964 u84 84),Z4890,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z2065 104),(R Z5676 u102 102),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6476 u108 108),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3651,Z7117,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3725,(R Z7294 u85 85),(R u65 Z20 65)⟩,⟨(R (R Z1046 u17 17) u22 22),(R (R (R Z4923 u12 12) u76 76) u84 84),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R u106 Z2115 106),Z5744,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z2972,(R Z6556 u98 98),Z2972,Z2972⟩⟩,⟨⟨(R u1 Z211 1),Z3879,Z7575,(R u1 Z211 1)⟩,⟨Z1375,(R (R (R Z5021 u12 12) u76 76) u102 102),Z1375,Z1375⟩,⟨Z2357,Z5869,Z2357,Z2357⟩,⟨(R u63 Z3126 63),(R Z6703 u118 118),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z4158,(R (R Z7760 u98 98) u108 108),(R (R Z483 u12 12) u42 42)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5162 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2543 49),(R Z6079 u70 70),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3273 63),(R (R Z6846 u98 98) u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4740 u12 12) u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1871,Z5418,Z1871,Z1871⟩,⟨(R u113 Z2738 113),Z6291,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3510,(R (R Z7011 u70 70) u108 108),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3760,Z7340,(R u1 Z37 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R Z4956 u12 12) u76 76),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2204,Z5762,Z2204,Z2204⟩,⟨(R u106 Z3011 106),Z6587,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u15 Z308 15),Z4002,Z7611,(R u15 Z308 15)⟩,⟨Z1403,(R (R Z5047 u12 12) u76 76),Z1403,Z1403⟩,⟨(R u106 Z2387 106),(R Z5970 u85 85),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3185,(R Z6728 u70 70),Z3185,Z3185⟩⟩,⟨⟨(R u79 Z556 79),Z4418,Z7807,(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5192,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2606 49),Z6108,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3323,Z6882,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z767 15),(R Z4774 u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1922 u102 102),(R Z5479 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2814 63),(R Z6340 u85 85),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3575,Z7056,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3813,Z7396,(R u1 Z102 1)⟩,⟨Z1285,(R (R Z4976 u12 12) u76 76),Z1285,Z1285⟩,⟨(R Z2263 u42 42),(R Z5790 u102 102),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u127 Z3063 127),Z6619,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z364,(R (R Z4066 u12 12) u76 76),(R Z7655 u108 108),Z364⟩,⟨Z1447,(R Z5072 u84 84),Z1447,Z1447⟩,⟨(R Z2478 u40 40),Z6006,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3234 63),Z6775,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4522,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1785,(R Z5232 u84 84),Z1785,Z1785⟩,⟨Z2654,(R Z6152 u108 108),Z2654,Z2654⟩,⟨Z3375,(R (R Z6930 u70 70) u118 118),Z3375,Z3375⟩⟩,⟨⟨(R (R u18 (R Z889 u17 17) 18) u22 22),Z4864,(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨(R Z2001 u40 40),(R Z5558 u102 102),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2880 u40 40),Z6438,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3619,Z7101,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z160,Z3848,(R (R Z7444 u85 85) u98 98),Z160⟩,⟨(R u94 Z1320 94),(R (R (R Z5003 u12 12) u76 76) u102 102),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2330,(R Z5813 u102 102),Z2330,Z2330⟩,⟨Z3097,(R Z6675 u108 108),Z3097,Z3097⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4098 u12 12) u76 76),Z7686,(R u1 Z426 1)⟩,⟨(R u94 (R u86 Z1535 86) 94),Z5143,(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u113 Z2526 113),(R Z6031 u70 70),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3255 127),(R Z6816 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z719 u70 70),Z4646,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1818,(R Z5272 u84 84),Z1818,Z1818⟩,⟨Z2687,(R Z6254 u98 98),Z2687,Z2687⟩,⟨Z3455,(R (R Z6980 u70 70) u118 118),Z3455,Z3455⟩⟩,⟨⟨Z969,Z4897,Z969,Z969⟩,⟨(R u104 (R Z2077 u102 102) 104),Z5712,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u49 Z2927 49),(R Z6486 u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3668,(R Z7133 u98 98),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3732,(R Z7303 u85 85),(R u65 Z24 65)⟩,⟨Z1141,(R (R (R Z4927 u12 12) u76 76) u84 84),Z1141,Z1141⟩,⟨(R u106 Z2169 106),Z5748,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R Z2989 u42 42),(R (R Z6562 u98 98) u118 118),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z3884,(R Z7589 u98 98),(R (R Z244 u70 70) u85 85)⟩,⟨Z1387,(R (R (R Z5026 u12 12) u76 76) u102 102),Z1387,Z1387⟩,⟨Z2364,Z5882,Z2364,Z2364⟩,⟨(R u63 Z3137 63),Z6708,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u106 Z495 106),Z4178,(R (R Z7764 u98 98) u118 118),(R u106 Z495 106)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5167,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2547 49),(R (R Z6084 u70 70) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3293 127),Z6853,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4745 u12 12) u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1892,Z5430,Z1892,Z1892⟩,⟨Z2756,(R Z6304 u85 85),Z2756,Z2756⟩,⟨Z3525,(R Z7015 u70 70),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3764,(R Z7356 u98 98),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1235,(R (R Z4962 u12 12) u76 76),Z1235,Z1235⟩,⟨Z2230,Z5767,Z2230,Z2230⟩,⟨(R u63 Z3024 63),Z6592,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z318 15),Z4026,Z7629,(R u15 Z318 15)⟩,⟨Z1412,(R (R Z5052 u12 12) u76 76),Z1412,Z1412⟩,⟨Z2401,Z5981,Z2401,Z2401⟩,⟨(R Z3199 u30 30),Z6735,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4434 u102 102),(R Z7815 u118 118),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5212 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2621 113),Z6124,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3327,(R Z6889 u70 70),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z788 79),Z4818,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1931,Z5509,Z1931,Z1931⟩,⟨(R u127 Z2837 127),(R Z6409 u98 98),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3589,(R Z7066 u118 118),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3823,(R Z7415 u85 85),(R u65 Z115 65)⟩,⟨(R u18 Z1290 18),(R (R Z4981 u12 12) u76 76),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R Z2267 u12 12),(R Z5795 u102 102),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3079,Z6627,Z3079,Z3079⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4074 u12 12) u76 76),(R Z7662 u108 108),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1470 u30 30),Z5105,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u104 Z2500 104),Z6014,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨(R u63 Z3239 63),(R Z6780 u85 85),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z682,Z4542,Z682,Z682⟩,⟨Z1789,(R Z5248 u84 84),Z1789,Z1789⟩,⟨Z2665,Z6159,Z2665,Z2665⟩,⟨Z3393,(R Z6959 u70 70),Z3393,Z3393⟩⟩,⟨⟨Z924,(R Z4872 u102 102),Z924,Z924⟩,⟨(R u104 Z2007 104),Z5583,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6454 u98 98),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3635,Z7106,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3859,(R Z7460 u85 85),(R Z165 u12 12)⟩,⟨(R u94 Z1327 94),(R (R Z5008 u12 12) u76 76),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2340,Z5823,Z2340,Z2340⟩,⟨Z3108,(R (R Z6682 u108 108) u118 118),Z3108,Z3108⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4108 u12 12) u76 76),(R Z7738 u98 98),(R u65 Z440 65)⟩,⟨(R u94 (R u86 Z1540 86) 94),Z5147,(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u113 Z2530 113),(R Z6040 u70 70),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3259 127),Z6821,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4698,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1826,(R Z5276 u84 84),Z1826,Z1826⟩,⟨(R Z2696 u84 84),Z6260,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3462,(R (R Z6995 u70 70) u98 98),Z3462,Z3462⟩⟩,⟨⟨Z978,(R (R Z4906 u12 12) u76 76),Z978,Z978⟩,⟨(R u104 (R Z2082 u102 102) 104),Z5716,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u113 Z2940 113),Z6492,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3682,Z7137,Z3682,Z3682⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3697,(R Z7150 u118 118),(R u1 Z8 1)⟩,⟨(R u18 Z986 18),(R (R (R Z4912 u12 12) u76 76) u102 102),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R Z2104 u42 42),(R Z5722 u102 102),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2953 113),(R Z6540 u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3868,(R Z7478 u85 85),(R (R Z192 u76 76) u84 84)⟩,⟨Z1343,(R (R Z5013 u12 12) u76 76),Z1343,Z1343⟩,⟨Z2345,Z5831,Z2345,Z2345⟩,⟨Z3119,(R Z6688 u108 108),Z3119,Z3119⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4118 u12 12) u76 76),(R Z7744 u98 98),(R u65 Z450 65)⟩,⟨(R u94 Z1545 94),Z5154,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u113 Z2535 113),(R (R Z6062 u70 70) u98 98),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3266 63),(R Z6827 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4726,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1834,(R (R Z5284 u84 84) u102 102),Z1834,Z1834⟩,⟨(R u49 Z2701 49),(R Z6276 u108 108),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3489,(R (R Z7000 u70 70) u98 98),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3741,Z7328,(R u65 Z29 65)⟩,⟨(R u88 Z1162 88),(R (R (R Z4933 u12 12) u76 76) u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z5753 u102 102),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u106 Z3001 106),(R Z6568 u98 98),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z3974 u12 12) u76 76),(R (R Z7595 u98 98) u118 118),(R Z270 u22 22)⟩,⟨Z1393,(R (R Z5034 u12 12) u76 76),Z1393,Z1393⟩,⟨(R u106 Z2375 106),Z5950,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3162 127),(R Z6718 u70 70),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z512,(R Z4242 u84 84),Z7775,Z512⟩,⟨(R (R Z1630 u24 24) u30 30),Z5179,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2569 113),(R Z6092 u70 70),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3300 127),(R Z6861 u118 118),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4750 u12 12) u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1911,Z5462,Z1911,Z1911⟩,⟨(R Z2776 u22 22),(R Z6316 u85 85),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3553,(R (R Z7030 u70 70) u108 108),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3774,(R Z7361 u98 98),(R u65 Z63 65)⟩,⟨Z1248,(R (R Z4968 u12 12) u76 76),Z1248,Z1248⟩,⟨(R Z2238 u108 108),Z5779,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3049 127),Z6600,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4046,(R Z7646 u98 98),(R u79 Z340 79)⟩,⟨Z1433,(R Z5058 u84 84),Z1433,Z1433⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5992 u98 98),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u94 Z3213 94),Z6747,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u15 Z634 15),Z4464,(R Z7847 u108 108),(R u15 Z634 15)⟩,⟨Z1735,(R Z5222 u84 84),Z1735,Z1735⟩,⟨(R u113 Z2633 113),Z6136,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3352,(R (R Z6899 u70 70) u118 118),Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4854,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1942,Z5547,Z1942,Z1942⟩,⟨(R u127 Z2849 127),Z6416,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3596,(R Z7074 u85 85),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3830,(R Z7426 u85 85),(R u65 Z127 65)⟩,⟨(R u18 Z1302 18),(R (R Z4988 u12 12) u76 76),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2317,(R Z5806 u102 102),Z2317,Z2317⟩,⟨Z3088,Z6660,Z3088,Z3088⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4082 u12 12) u76 76),(R Z7679 u108 108),(R u1 Z408 1)⟩,⟨Z1492,Z5112,Z1492,Z1492⟩,⟨(R u49 Z2514 49),(R Z6022 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3248 127),(R Z6790 u85 85),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u94 Z703 94),Z4574,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1808,(R Z5262 u84 84),Z1808,Z1808⟩,⟨Z2670,Z6168,Z2670,Z2670⟩,⟨Z3412,(R (R Z6972 u70 70) u98 98),Z3412,Z3412⟩⟩,⟨⟨(R Z941 u17 17),Z4879,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R u104 Z2062 104),Z5613,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u104 Z2902 104),Z6472,(R u104 Z2902 104),(R u104 Z2902 104)⟩,⟨Z3644,Z7114,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3704,Z7169,(R u1 Z16 1)⟩,⟨Z1038,(R (R Z4919 u12 12) u76 76),Z1038,Z1038⟩,⟨(R u106 Z2110 106),Z5730,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z2961,(R (R Z6551 u98 98) u108 108),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z199 1),Z3876,Z7572,(R u1 Z199 1)⟩,⟨Z1369,(R (R Z5018 u12 12) u76 76),Z1369,Z1369⟩,⟨Z2351,Z5863,Z2351,Z2351⟩,⟨(R Z3123 u108 108),(R Z6696 u118 118),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z465,Z4138,(R Z7756 u98 98),Z465⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5159 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2540 113),(R Z6068 u70 70),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3270 63),(R (R Z6843 u98 98) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4737 u12 12) u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1854,(R Z5307 u84 84),Z1854,Z1854⟩,⟨(R u49 Z2712 49),(R Z6286 u118 118),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3496,(R (R Z7007 u70 70) u118 118),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,(R Z7333 u98 98),(R u65 Z34 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z4952 u12 12) u76 76),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2191,(R Z5758 u102 102),Z2191,Z2191⟩,⟨(R u106 Z3007 106),Z6580,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z300,Z3992,(R Z7600 u108 108),Z300⟩,⟨Z1398,(R (R Z5044 u12 12) u76 76),Z1398,Z1398⟩,⟨(R u106 Z2381 106),Z5960,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3166 127),(R Z6723 u70 70),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4340,(R Z7794 u118 118),(R u79 Z550 79)⟩,⟨(R u94 (R u88 Z1647 88) 94),Z5187,(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u49 Z2596 49),(R Z6099 u70 70),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3319,Z6878,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z761 15),(R Z4769 u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1918 u102 102),Z5470,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2806,(R Z6335 u85 85),Z2806,Z2806⟩,⟨Z3566,(R (R Z7036 u70 70) u118 118),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3800,Z7392,(R u1 Z91 1)⟩,⟨Z1274,(R (R Z4973 u12 12) u76 76),Z1274,Z1274⟩,⟨Z2248,Z5784,Z2248,Z2248⟩,⟨(R u127 Z3057 127),(R Z6612 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z349,(R (R (R Z4056 u12 12) u76 76) u84 84),(R (R Z7650 u98 98) u118 118),Z349⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z5064 u84 84) u102 102),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2454,Z5998,Z2454,Z2454⟩,⟨(R Z3224 u118 118),(R Z6769 u98 98),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z656 79),Z4514,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1770,(R (R Z5226 u84 84) u102 102),Z1770,Z1770⟩,⟨Z2645,Z6148,Z2645,Z2645⟩,⟨Z3359,(R (R Z6922 u70 70) u98 98),Z3359,Z3359⟩⟩,⟨⟨(R (R u18 (R Z886 u17 17) 18) u22 22),(R Z4859 u102 102),(R (R u18 (R Z886 u17 17) 18) u22 22),(R (R u18 (R Z886 u17 17) 18) u22 22)⟩,⟨Z1977,(R Z5554 u102 102),Z1977,Z1977⟩,⟨Z2859,(R Z6432 u108 108),Z2859,Z2859⟩,⟨Z3616,Z7095,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z141,Z3842,(R Z7431 u85 85),Z141⟩,⟨(R u94 Z1315 94),(R (R Z4992 u12 12) u76 76),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2327,(R Z5810 u102 102),Z2327,Z2327⟩,⟨Z3094,(R Z6668 u118 118),Z3094,Z3094⟩⟩,⟨⟨(R u1 Z420 1),(R (R (R Z4088 u12 12) u76 76) u102 102),(R Z7683 u118 118),(R u1 Z420 1)⟩,⟨(R u94 (R u86 Z1531 86) 94),Z5138,(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨(R u49 Z2521 49),Z6027,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3252 127),Z6809,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z710,Z4630,Z710,Z710⟩,⟨Z1814,(R Z5267 u84 84),Z1814,Z1814⟩,⟨Z2681,Z6244,Z2681,Z2681⟩,⟨Z3418,(R (R Z6977 u70 70) u108 108),Z3418,Z3418⟩⟩,⟨⟨(R Z965 u84 84),Z4894,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 Z2073 104),Z5698,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2912,Z6480,Z2912,Z2912⟩,⟨Z3661,(R Z7128 u98 98),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3726,(R Z7295 u85 85),(R u65 Z21 65)⟩,⟨(R (R Z1048 u17 17) u22 22),(R (R (R Z4924 u12 12) u76 76) u84 84),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R u106 Z2116 106),Z5745,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z2976,(R Z6558 u98 98),Z2976,Z2976⟩⟩,⟨⟨(R u1 Z213 1),Z3880,(R Z7576 u118 118),(R u1 Z213 1)⟩,⟨Z1376,(R (R (R Z5023 u12 12) u76 76) u102 102),Z1376,Z1376⟩,⟨Z2358,Z5870,Z2358,Z2358⟩,⟨(R u63 Z3127 63),(R Z6704 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z484 u42 42),Z4170,(R (R (R Z7761 u98 98) u108 108) u118 118),(R Z484 u42 42)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5163 u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2544 49),(R Z6080 u70 70),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3274 63),(R Z6847 u98 98),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4741 u12 12) u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1873,Z5421,Z1873,Z1873⟩,⟨(R u113 Z2743 113),Z6292,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3517,(R Z7012 u70 70),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3761,(R Z7341 u118 118),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R (R Z4957 u12 12) u76 76) u102 102),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2212,Z5763,Z2212,Z2212⟩,⟨Z3013,Z6588,Z3013,Z3013⟩⟩,⟨⟨(R u15 Z309 15),Z4006,Z7622,(R u15 Z309 15)⟩,⟨Z1405,(R (R Z5049 u12 12) u76 76),Z1405,Z1405⟩,⟨Z2390,(R Z5972 u85 85),Z2390,Z2390⟩,⟨Z3188,(R (R Z6729 u70 70) u118 118),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z557 79),Z4422,(R Z7809 u108 108),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5208 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2608 49),(R Z6112 u85 85),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3324,(R Z6883 u118 118),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4775 u84 84) u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1923,Z5486,Z1923,Z1923⟩,⟨(R u63 Z2815 63),(R (R Z6344 u85 85) u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3577,(R Z7058 u98 98),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3814,(R Z7397 u118 118),(R u1 Z103 1)⟩,⟨Z1286,(R (R Z4977 u12 12) u76 76),Z1286,Z1286⟩,⟨(R (R Z2264 u12 12) u42 42),(R Z5791 u102 102),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3068,Z6620,Z3068,Z3068⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4068 u12 12) u76 76),Z7657,(R (R Z376 u24 24) u40 40)⟩,⟨Z1464,Z5091,Z1464,Z1464⟩,⟨(R Z2479 u40 40),Z6007,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3235 63),Z6776,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z669,Z4534,Z669,Z669⟩,⟨Z1786,(R Z5234 u84 84),Z1786,Z1786⟩,⟨Z2658,Z6155,Z2658,Z2658⟩,⟨Z3378,(R Z6931 u70 70),Z3378,Z3378⟩⟩,⟨⟨Z917,Z4866,Z917,Z917⟩,⟨(R Z2002 u40 40),Z5561,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2881 u24 24),Z6440,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3620,(R Z7102 u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3849,(R (R Z7445 u85 85) u98 98),(R Z162 u12 12)⟩,⟨(R u94 Z1321 94),(R (R Z5004 u12 12) u76 76),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2331,(R Z5814 u102 102),Z2331,Z2331⟩,⟨Z3099,(R Z6676 u108 108),Z3099,Z3099⟩⟩,⟨⟨Z429,(R (R Z4100 u12 12) u76 76),(R Z7687 u118 118),Z429⟩,⟨(R u94 Z1536 94),Z5144,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2527 113),(R Z6032 u70 70),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3256 127),Z6817,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4676,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1820,(R Z5273 u84 84),Z1820,Z1820⟩,⟨Z2690,(R Z6255 u98 98),Z2690,Z2690⟩,⟨Z3456,(R Z6981 u70 70),Z3456,Z3456⟩⟩,⟨⟨(R u18 Z972 18),Z4898,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u104 (R Z2078 u102 102) 104),Z5713,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u49 Z2929 49),(R Z6488 u118 118),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3670,(R Z7134 u98 98),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3733,(R Z7304 u85 85),(R u65 Z25 65)⟩,⟨Z1142,(R (R (R (R Z4928 u12 12) u76 76) u84 84) u102 102),Z1142,Z1142⟩,⟨(R u106 Z2172 106),Z5749,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z2990 u42 42),(R (R Z6563 u98 98) u118 118),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z249,Z3885,(R Z7591 u98 98),Z249⟩,⟨Z1388,(R (R (R Z5027 u12 12) u76 76) u102 102),Z1388,Z1388⟩,⟨Z2368,(R Z5915 u98 98),Z2368,Z2368⟩,⟨(R u63 Z3140 63),(R Z6711 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u106 Z503 106),Z4186,(R (R Z7766 u98 98) u118 118),(R u106 Z503 106)⟩,⟨Z1606,Z5168,Z1606,Z1606⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6087 u70 70),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨(R u127 Z3295 127),(R Z6854 u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4746 u12 12) u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1893,Z5454,Z1893,Z1893⟩,⟨Z2764,(R (R Z6310 u85 85) u98 98),Z2764,Z2764⟩,⟨Z3536,(R (R Z7025 u70 70) u118 118),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3765,(R (R Z7357 u98 98) u108 108),(R u1 Z42 1)⟩,⟨Z1236,(R (R Z4963 u12 12) u76 76),Z1236,Z1236⟩,⟨Z2231,Z5774,Z2231,Z2231⟩,⟨(R u63 Z3025 63),(R Z6594 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4030,Z7631,(R u15 Z320 15)⟩,⟨(R Z1415 u12 12),(R (R Z5053 u12 12) u76 76),(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5982,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3200 u30 30),Z6736,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u15 Z622 15),Z4452,(R Z7817 u118 118),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5213 u84 84) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2622 113),(R Z6130 u98 98),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3328,(R (R Z6891 u70 70) u98 98),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z793 79),Z4839,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1932,Z5532,Z1932,Z1932⟩,⟨(R u127 Z2840 127),(R Z6410 u98 98),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3591,Z7067,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3826,(R Z7420 u85 85),(R u65 Z116 65)⟩,⟨Z1291,(R (R (R Z4982 u12 12) u76 76) u102 102),Z1291,Z1291⟩,⟨(R (R Z2268 u12 12) u42 42),(R Z5802 u102 102),(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3083,Z6628,Z3083,Z3083⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z4076 u12 12) u76 76),Z7663,(R u104 (R u88 Z389 88) 104)⟩,⟨(R Z1471 u30 30),(R Z5106 u102 102),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2503 u108 108),Z6015,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3240 63),(R Z6781 u85 85),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z689,Z4543,Z689,Z689⟩,⟨Z1791,(R (R Z5249 u84 84) u102 102),Z1791,Z1791⟩,⟨Z2666,Z6160,Z2666,Z2666⟩,⟨Z3395,(R (R Z6961 u70 70) u98 98),Z3395,Z3395⟩⟩,⟨⟨Z934,(R Z4873 u102 102),Z934,Z934⟩,⟨(R u104 Z2009 104),Z5585,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6455 u98 98),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3637,(R Z7108 u98 98),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3860,(R (R Z7463 u85 85) u108 108),(R (R Z188 u76 76) u84 84)⟩,⟨Z1330,(R (R Z5009 u12 12) u76 76),Z1330,Z1330⟩,⟨Z2341,Z5824,Z2341,Z2341⟩,⟨Z3110,(R (R Z6683 u108 108) u118 118),Z3110,Z3110⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4110 u12 12) u76 76),(R (R Z7739 u98 98) u118 118),(R u65 Z441 65)⟩,⟨(R u94 (R u86 Z1541 86) 94),(R Z5148 u102 102),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u113 Z2531 113),(R Z6051 u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3262 127),Z6823,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4708,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1827,(R (R Z5280 u84 84) u102 102),Z1827,Z1827⟩,⟨(R Z2697 u84 84),Z6264,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3464,(R (R (R Z6996 u70 70) u98 98) u108 108),Z3464,Z3464⟩⟩,⟨⟨Z979,(R (R Z4907 u12 12) u76 76),Z979,Z979⟩,⟨Z2083,(R Z5717 u102 102),Z2083,Z2083⟩,⟨(R u113 Z2943 113),(R Z6534 u98 98),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3683,Z7144,Z3683,Z3683⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33461 ok33461)
