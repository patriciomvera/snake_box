import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1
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
private def s33867 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178789) (lf 1098999263142838335) (lf 57349)) (node (lf 8191210140627507527822) (lf 113262784528460) (lf 134148204068932) (lf 8191210140627507527822)) (node (lf 58829979623499) (lf 95662612267052) (lf 58829979623499) (lf 58829979623499)) (node (lf 13282196226605860028456) (lf 6980100104) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 5033385995) (lf 3195219) (lf 6051198665889813790732) (lf 5033385995)) (node (lf 31338833174537) (lf 819734300642869264) (lf 31338833174537) (lf 31338833174537)) (node (lf 133605361377491) (lf 1135030259721961516) (lf 133605361377491) (lf 133605361377491)) (node (lf 7852679219) (lf 122605479182356) (lf 7852679219) (lf 7852679219))) (node (node (lf 82814444134824463330082835) (lf 3506557) (lf 7748371182666264117268) (lf 82814444134824463330082835)) (node (lf 4362461225) (lf 756688303235072024) (lf 4362461225) (lf 4362461225)) (node (lf 67626072629275) (lf 1008906378532094006) (lf 67626072629275) (lf 67626072629275)) (node (lf 136905775554745) (lf 1062954526560845862) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1269787) (lf 1116985077504344104) (lf 8117513238520078680100) (lf 1269787)) (node (lf 101717107875993) (lf 981870486714155036) (lf 101717107875993) (lf 101717107875993)) (node (lf 1585320401457348640) (lf 8265123242996786741326) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 2056439) (lf 115461539381316) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1204359) (lf 3178801) (lf 828739301008310280) (lf 1204359)) (node (lf 15100813457) (lf 954876376337989667) (lf 9003074068540780544074) (lf 15100813457)) (node (lf 51132458688581) (lf 16107044908) (lf 51132458688581) (lf 51132458688581)) (node (lf 9224444023324234301610) (lf 860280996711710732) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 42334217805837) (lf 3490139) (lf 738667311682322444) (lf 42334217805837)) (node (lf 11342758052) (lf 8855220860888101011472) (lf 11342758052) (lf 11342758052)) (node (lf 64327135043605) (lf 1008901980485582894) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306159701) (lf 1098983322371915796) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 46730922074117) (lf 13087408144) (lf 8707691946493453205524) (lf 46730922074117)) (node (lf 11215908652483279650832) (lf 95667712540696) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 53332555817045) (lf 131948912148544) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846315739) (lf 122606955855914) (lf 16846315739) (lf 16846315739))) (node (node (lf 15944730714125) (lf 136352529055788) (lf 9003074048749571244070) (lf 15944730714125)) (node (lf 12550824107) (lf 837761893560320040) (lf 12550824107) (lf 12550824107)) (node (lf 942115) (lf 9298240000213807661152) (lf 942115) (lf 942115)) (node (lf 8658034801) (lf 111063492804678) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4630618117) (lf 3408193) (lf 90164517175304) (lf 4630618117)) (node (lf 92370051022980) (lf 1135024766928781398) (lf 92370051022980) (lf 92370051022980)) (node (lf 12322920488879339945998) (lf 119852807749676) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 131957302051044) (lf 945860934504169484) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 5301739535) (lf 3309923) (lf 828739301813977100) (lf 5301739535)) (node (lf 1053944578863022218) (lf 837748699823554576) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 47834326425623) (lf 13825065024) (lf 47834326425623) (lf 47834326425623)) (node (lf 1135043461982863588) (lf 122606552924196) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 954846693886673028) (lf 13087473688) (lf 9002956945263654748180) (lf 954846693886673028)) (node (lf 1499191) (lf 1116976278525181976) (lf 1499191) (lf 1499191)) (node (lf 68725718556749) (lf 1080987063388209216) (lf 68725718556749) (lf 68725718556749)) (node (lf 14020102025498824900700) (lf 122607492726834) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 88521223348365) (lf 13825064995) (lf 101159767932984) (lf 88521223348365)) (node (lf 516155) (lf 116559507521576) (lf 516155) (lf 516155)) (node (lf 8929278100447367282850) (lf 105012755791880) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3285391) (lf 134148203995206) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4765048839) (lf 3342663) (lf 1098979471933243400) (lf 4765048839)) (node (lf 127005875314855) (lf 8855121781696298680336) (lf 127005875314855) (lf 127005875314855)) (node (lf 1728595) (lf 1117005965339246636) (lf 1728595) (lf 1728595)) (node (lf 16040911023) (lf 860277698713649172) (lf 16040911023) (lf 16040911023))) (node (node (lf 1140973577) (lf 3195253) (lf 7748542315054057996300) (lf 1140973577)) (node (lf 3154436111) (lf 8265096187314162008080) (lf 3154436111) (lf 3154436111)) (node (lf 16711868569) (lf 117661971955796) (lf 16711868569) (lf 16711868569)) (node (lf 16577880279) (lf 1098968476817285156) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429905047) (lf 927848736091652124) (lf 801730898189238308) (lf 14429905047)) (node (lf 135801968320663) (lf 85766202294300) (lf 135801968320663) (lf 135801968320663)) (node (lf 9298167940976811344028) (lf 981902372551442508) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16980484317) (lf 990893079467360312) (lf 16980484317) (lf 16980484317))) (node (node (lf 778263) (lf 981891933365026870) (lf 9003074058645175894072) (lf 778263)) (node (lf 11953940565911115702338) (lf 1116985074618204200) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1892455) (lf 122607894986760) (lf 1892455) (lf 1892455)) (node (lf 3277077) (lf 1004423677276291154) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 155655) (lf 3309861) (lf 129755190755432) (lf 155655)) (node (lf 4362346525) (lf 117658683621452) (lf 990907372917112902) (lf 4362346525)) (node (lf 58829979607051) (lf 1080959575597105196) (lf 58829979607051) (lf 58829979607051)) (node (lf 7449960523) (lf 129757338238984) (lf 7449960523) (lf 7449960523))) (node (node (lf 11476770955) (lf 3342675) (lf 666609715362562060) (lf 11476770955)) (node (lf 2751766537) (lf 927820693310373904) (lf 2751766537) (lf 2751766537)) (node (lf 8929206032956583854226) (lf 100067235512366) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7718199347) (lf 945860935041040404) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161191059) (lf 3408255) (lf 9002749779680795328532) (lf 14161191059)) (node (lf 7583834159) (lf 8855193843688383250456) (lf 7583834159) (lf 7583834159)) (node (lf 138003542139091) (lf 1008906378532192310) (lf 138003542139091) (lf 138003542139091)) (node (lf 16712114361) (lf 860288695306485802) (lf 16712114361) (lf 16712114361))) (node (node (lf 6107127819) (lf 10939269164) (lf 9003001990056021557284) (lf 6107127819)) (node (lf 101717040758936) (lf 7896134290838605381660) (lf 101717040758936) (lf 101717040758936)) (node (lf 1843421) (lf 8265123246295321624660) (lf 1843421) (lf 1843421)) (node (lf 2023663) (lf 120952655151172) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1335435) (lf 3195187) (lf 76972793364488) (lf 1335435)) (node (lf 352291) (lf 1008919572671741987) (lf 9003074072938827055186) (lf 352291)) (node (lf 51132458688525) (lf 954863182198259756) (lf 51132458688525) (lf 51132458688525)) (node (lf 68727060930637) (lf 1004400582834143244) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 81000834017453136196747268) (lf 3277149) (lf 747674510937079820) (lf 81000834017453136196747268)) (node (lf 1400875) (lf 9664299024) (lf 1400875) (lf 1400875)) (node (lf 16443416787) (lf 8043735274921919152174) (lf 16443416787) (lf 16443416787)) (node (lf 13724936103172250681444) (lf 860280998322323492) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10182981044251920580612) (lf 107212048007184) (lf 990873288056537108) (lf 10182981044251920580612)) (node (lf 63225878470707) (lf 10201169944) (lf 63225878470707) (lf 63225878470707)) (node (lf 51133398294605) (lf 1080977167783411776) (lf 51133398294605) (lf 51133398294605)) (node (lf 16846119099) (lf 1098971775352168490) (lf 16846119099) (lf 16846119099))) (node (node (lf 51129505521677) (lf 878301994572759086) (lf 1098971775351947306) (lf 51129505521677)) (node (lf 16845856939) (lf 954855485616783400) (lf 16845856939) (lf 16845856939)) (node (lf 1990885) (lf 122605479125012) (lf 1990885) (lf 1990885)) (node (lf 8657969217) (lf 115455096930374) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 10000375941) (lf 3547567) (lf 90166933094408) (lf 10000375941)) (node (lf 125355399856260) (lf 1080987068958376032) (lf 125355399856260) (lf 125355399856260)) (node (lf 1071978770998050958) (lf 138546787123244) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1957999) (lf 990896930777956364) (lf 1957999) (lf 1957999))) (node (node (lf 9731956875) (lf 3309929) (lf 828739304229896204) (lf 9731956875)) (node (lf 7315234859) (lf 981863889644290064) (lf 7315234859) (lf 7315234859)) (node (lf 16577650899) (lf 15033172032) (lf 16577650899) (lf 16577650899)) (node (lf 1135043461982748884) (lf 945846088077295652) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 3691192343) (lf 89620398833688) (lf 1062930883168501780) (lf 3691192343)) (node (lf 93694038668630720082395158) (lf 1134990677303197720) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 105181121531399715726983244) (lf 1135039055815114816) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 139105067180253) (lf 1098983324385181746) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14832378013) (lf 14362001443) (lf 101162049634360) (lf 14832378013)) (node (lf 1564855) (lf 131952670539816) (lf 1564855) (lf 1564855)) (node (lf 7047258181) (lf 81370235961352) (lf 7047258181) (lf 7047258181)) (node (lf 3350935) (lf 990902975072010314) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79790579942186610048679940) (lf 3293515) (lf 6979878920) (lf 79790579942186610048679940)) (node (lf 8486322024707362447522) (lf 756683905188560912) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 63228026200147) (lf 1008922871206674476) (lf 63228026200147) (lf 63228026200147)) (node (lf 62129856946281) (lf 860280997248581652) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9731956877) (lf 3375481) (lf 9002920912068589207564) (lf 9731956877)) (node (lf 131403384971431) (lf 8265105194513416765456) (lf 131403384971431) (lf 131403384971431)) (node (lf 2040033) (lf 138552693194836) (lf 2040033) (lf 2040033)) (node (lf 16577650871) (lf 860288695038050342) (lf 16577650871) (lf 16577650871))) (node (node (lf 31337759301641) (lf 92369915838504) (lf 8707691955289546227748) (lf 31337759301641)) (node (lf 9076653868811560468630) (lf 10469507100) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 1117012562409111628) (lf 1826911) (lf 1826911)) (node (lf 1056863) (lf 122607895380024) (lf 1056863) (lf 1056863))) (node (node (lf 1319055) (lf 102265520750650) (lf 945866977925742660) (lf 1319055)) (node (lf 97926681115943859833552900) (lf 1080956277062467624) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274535) (lf 12818366472) (lf 7047274535) (lf 7047274535)) (node (lf 3424537) (lf 1062964973599031378) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 286739) (lf 3260711) (lf 134148204068959) (lf 286739)) (node (lf 6509830169) (lf 123151745384483) (lf 945866979402203210) (lf 6509830169)) (node (lf 99740291233316286277107722) (lf 12482723884) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846266603) (lf 860268902083624972) (lf 16846266603) (lf 16846266603))) (node (node (lf 11476885643) (lf 3408215) (lf 8707529812508821061644) (lf 11476885643)) (node (lf 57727112224777) (lf 1080943082922672144) (lf 57727112224777) (lf 57727112224777)) (node (lf 64327672045651) (lf 116559910174766) (lf 64327672045651) (lf 64327672045651)) (node (lf 16443662515) (lf 990873288258060308) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161240211) (lf 107214597963811) (lf 9002758786880050085908) (lf 14161240211)) (node (lf 7583670313) (lf 819738698689380376) (lf 7583670313) (lf 7583670313)) (node (lf 138003407855819) (lf 8265123229802647207990) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615707) (lf 122606955561002) (lf 8389615707) (lf 8389615707))) (node (node (lf 12550643867) (lf 117660831105068) (lf 828753597881057318) (lf 12550643867)) (node (lf 1116994424628641944) (lf 8265105201110486532124) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1843361) (lf 8265123247394833252438) (lf 1843361) (lf 1843361)) (node (lf 1958079) (lf 6980100164) (lf 1958079) (lf 1958079)))) (node (node (node (lf 7158066364012550996100) (lf 3424567) (lf 81368424022024) (lf 7158066364012550996100)) (node (lf 1400995) (lf 981901273039798307) (lf 1099008059235991656) (lf 1400995)) (node (lf 59928551661581) (lf 1116992771199516716) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016824881924623630630988) (lf 105012756250636) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 702640716170477700) (lf 3440993) (lf 765688907030675468) (lf 702640716170477700)) (node (lf 90067113590792198824411146) (lf 123154966773776) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 134704470319253) (lf 9150666020136072118318) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104933028083) (lf 860288694903832612) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 117108525670547) (lf 981891930814890000) (lf 1062930883168223252) (lf 117108525670547)) (node (lf 11289920815357025861650) (lf 123155503644696) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 51133398229021) (lf 1008922871206674496) (lf 51133398229021) (lf 51133398229021)) (node (lf 68727732019293) (lf 122607492431922) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10478164982626875817996) (lf 954870335063883822) (lf 9002920928561263624234) (lf 10478164982626875817996)) (node (lf 1523868) (lf 1116985074618040360) (lf 1523868) (lf 1523868)) (node (lf 1990887) (lf 14965833791) (lf 1990887) (lf 1990887)) (node (lf 17249050849) (lf 122610311200838) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1105927) (lf 3260741) (lf 1062940778772611080) (lf 1105927)) (node (lf 56628540203047) (lf 5756068777307456864272) (lf 56628540203047) (lf 56628540203047)) (node (lf 16175079631) (lf 123151745384492) (lf 16175079631) (lf 16175079631)) (node (lf 7449960527) (lf 76972794044428) (lf 7449960527) (lf 7449960527))) (node (node (lf 11745222795) (lf 3309933) (lf 909804095509397516) (lf 11745222795)) (node (lf 3020201997) (lf 1134986279256588304) (lf 3020201997) (lf 3020201997)) (node (lf 15101255893) (lf 14227767372) (lf 15101255893) (lf 15101255893)) (node (lf 8121147479) (lf 1004423674189283364) (lf 8121147479) (lf 8121147479))) (node (node (lf 10268893331) (lf 963877532842246168) (lf 747687702660694052) (lf 10268893331)) (node (lf 101717107957927) (lf 8265123213309972791320) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709890977949) (lf 981897974504865868) (lf 123709890977949) (lf 123709890977949)) (node (lf 141304224719069) (lf 122607895085112) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14832345229) (lf 16107462768) (lf 8117477220718175928376) (lf 14832345229)) (node (lf 565315) (lf 837761893963087912) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 122606552645640) (lf 7315693605) (lf 7315693605)) (node (lf 3260681) (lf 122609103339594) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9740061028098951421956) (lf 3457357) (lf 111057654333448) (lf 9740061028098951421956)) (node (lf 1384489) (lf 756683907336044560) (lf 1384489) (lf 1384489)) (node (lf 102158438020456222141603906) (lf 1008923970718318636) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8657969257) (lf 1004400583371014164) (lf 8657969257) (lf 8657969257))) (node (node (lf 1543675923) (lf 3506553) (lf 990868890815528972) (lf 1543675923)) (node (lf 1071961176664260774) (lf 9298140877041540218896) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1794139) (lf 131956428636256) (lf 1794139) (lf 1794139)) (node (lf 70926621122665) (lf 122606687125542) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10330428900450345598996) (lf 92363272028195) (lf 90166933356580) (lf 10330428900450345598996)) (node (lf 66524816023607) (lf 131951865233436) (lf 66524816023607) (lf 66524816023607)) (node (lf 778319) (lf 1135030259721961548) (lf 778319) (lf 778319)) (node (lf 974943) (lf 1098983324787834936) (lf 974943) (lf 974943))) (node (node (lf 1269903) (lf 1135014320964337722) (lf 1098989367538040900) (lf 1269903)) (node (lf 12027736550504854511682) (lf 9150539916047970631720) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16577781927) (lf 122609103093768) (lf 16577781927) (lf 16577781927)) (node (lf 3440925) (lf 1098993765584724050) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1204357) (lf 3195179) (lf 1099008066416705644) (lf 1204357)) (node (lf 10805813401) (lf 131954482479180) (lf 8707854105766852788298) (lf 10805813401)) (node (lf 981897982089117834) (lf 14227767340) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040943787) (lf 738667311078342668) (lf 16040943787) (lf 16040943787))) (node (node (lf 24740957921293) (lf 3359067) (lf 738667309266403340) (lf 24740957921293)) (node (lf 57728185999369) (lf 783705504295010320) (lf 57728185999369) (lf 57728185999369)) (node (lf 64327135158293) (lf 8855256906177794457646) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315699) (lf 122605479460884) (lf 16846315699) (lf 16846315699))) (node (node (lf 15944596496403) (lf 79169333854224) (lf 7453313349478921994260) (lf 15944596496403)) (node (lf 4362412049) (lf 1008889885857513496) (lf 4362412049) (lf 4362412049)) (node (lf 9224371956933029675162) (lf 113254932774976) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599027) (lf 1004418177033715754) (lf 16980599027) (lf 16980599027))) (node (node (lf 12550627467) (lf 131948911886371) (lf 91266444984358) (lf 12550627467)) (node (lf 67623924949035) (lf 9298167905236374257692) (lf 67623924949035) (lf 67623924949035)) (node (lf 876647) (lf 9150593986731289870426) (lf 876647) (lf 876647)) (node (lf 8658067577) (lf 129757338239044) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 2483101701) (lf 3391803) (lf 747687700647411720) (lf 2483101701)) (node (lf 88255274378863047984037892) (lf 1135023667417153620) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1695823) (lf 5100797996) (lf 1695823) (lf 1695823)) (node (lf 139104396091627) (lf 76972189859852) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 85771571798148) (lf 3539297) (lf 765688909446594572) (lf 85771571798148)) (node (lf 129205167055019) (lf 819734301314039824) (lf 129205167055019) (lf 129205167055019)) (node (lf 134705007206549) (lf 131953610063926) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104933028053) (lf 90166329376804) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 117108525670533) (lf 756694357796782104) (lf 909808495569223700) (lf 117108525670533)) (node (lf 1089973376620322978) (lf 9150404799263056248856) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 53332555767837) (lf 1080981565829988416) (lf 53332555767837) (lf 53332555767837)) (node (lf 68727329366109) (lf 990896933328093234) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537361557) (lf 1080971124630487086) (lf 9003074050948594499626) (lf 10537361557)) (node (lf 16912957596) (lf 7822203205952626606120) (lf 16912957596) (lf 16912957596)) (node (lf 1925315) (lf 122609640030271) (lf 1925315) (lf 1925315)) (node (lf 3162371) (lf 129755190755398) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764803079) (lf 3211591) (lf 101159633616904) (lf 4764803079)) (node (lf 100617059377319) (lf 83572547584016) (lf 100617059377319) (lf 100617059377319)) (node (lf 1843345) (lf 963883575726948396) (lf 1843345) (lf 1843345)) (node (lf 16175194319) (lf 1062972117002059788) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892968591) (lf 3457393) (lf 1062926485121695756) (lf 13892968591)) (node (lf 11068532857727317475340) (lf 1116971880478769168) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16711950551) (lf 16912449612) (lf 16711950551) (lf 16711950551)) (node (lf 16712130803) (lf 1062954526426628132) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282159251) (lf 13087506460) (lf 765702101304426532) (lf 12282159251)) (node (lf 135802102669479) (lf 756690503600504860) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103322218653) (lf 1008922871206674508) (lf 139103322218653) (lf 139103322218653)) (node (lf 17249050845) (lf 909832140437930040) (lf 17249050845) (lf 17249050845))) (node (node (lf 270351) (lf 100066497495094) (lf 8707854095871248138296) (lf 270351)) (node (lf 1663171) (lf 963862685005905960) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 105015306240008) (lf 16443613413) (lf 16443613413)) (node (lf 3244301) (lf 1098989372571549770) (lf 3244301) (lf 3244301)))) (node (node (node (lf 5033271307) (lf 3457359) (lf 1062970465587003400) (lf 5033271307)) (node (lf 57727112241189) (lf 9150341744470226436112) (lf 57727112241189) (lf 57727112241189)) (node (lf 102158438020456222074355730) (lf 1080983764853276716) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 140753663541484) (lf 81370236354580) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5570224147) (lf 3375485) (lf 1098955282677825548) (lf 5570224147)) (node (lf 3154485289) (lf 85772107743256) (lf 3154485289) (lf 3154485289)) (node (lf 51133398212635) (lf 837769590544482358) (lf 51133398212635) (lf 51133398212635)) (node (lf 13872496543863466164280) (lf 1004418176765280294) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10805780629) (lf 963862690173468712) (lf 1062939679261245476) (lf 10805780629)) (node (lf 35737953443865) (lf 963856087936139292) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827023) (lf 8043735292514105196622) (lf 1827023) (lf 1827023)) (node (lf 2105591) (lf 14965850180) (lf 2105591) (lf 2105591))) (node (node (lf 1564823) (lf 136350381572160) (lf 120953259130948) (lf 1564823)) (node (lf 1663051) (lf 9150666016837537234984) (lf 1663051) (lf 1663051)) (node (lf 66528037642281) (lf 120959097602056) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359007) (lf 122610311299164) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 90117) (lf 3195173) (lf 1098999268176199772) (lf 90117)) (node (lf 1318945) (lf 116553870311459) (lf 1099008059235991620) (lf 1318945)) (node (lf 58829979639883) (lf 954858784151683116) (lf 58829979639883) (lf 58829979639883)) (node (lf 1925227) (lf 14966128648) (lf 1925227) (lf 1925227))) (node (node (lf 5033517067) (lf 3227987) (lf 6124985642184786214924) (lf 5033517067)) (node (lf 57728185999399) (lf 837748699420786704) (lf 57728185999399) (lf 57728185999399)) (node (lf 8929206034056162730178) (lf 1117024657037197356) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7986896947) (lf 909832138022010900) (lf 7986896947) (lf 7986896947))) (node (node (lf 10134659219) (lf 3539325) (lf 8117306064141126238228) (lf 10134659219)) (node (lf 3154452497) (lf 92369177608216) (lf 3154452497) (lf 3154452497)) (node (lf 104576584825608357357961242) (lf 1080963973643763766) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712130745) (lf 1062972118746890278) (lf 16712130745) (lf 16712130745))) (node (node (lf 3959660571) (lf 1597484) (lf 9002956954059747770404) (lf 3959660571)) (node (lf 136901614297257) (lf 1008892084881031196) (lf 136901614297257) (lf 136901614297257)) (node (lf 12987084341976450695200) (lf 8855446074954330406990) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056431) (lf 115455096930372) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1335431) (lf 3211569) (lf 76970377445384) (lf 1335431)) (node (lf 1008894837687255184) (lf 954876383787122766) (lf 990907373722501202) (lf 1008894837687255184)) (node (lf 59928551710789) (lf 16643981356) (lf 59928551710789) (lf 59928551710789)) (node (lf 1941613) (lf 1004396184787566604) (lf 1941613) (lf 1941613))) (node (node (lf 80999653353768227677749252) (lf 3539291) (lf 8707601870102859120652) (lf 80999653353768227677749252)) (node (lf 101166412513444) (lf 9150368766067990708240) (lf 101166412513444) (lf 101166412513444)) (node (lf 12544308438262509879364) (lf 1080959575597252654) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 68727597867109) (lf 1099000914557960212) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10182728842672787832836) (lf 878301992559493136) (lf 9002839851673342902292) (lf 10182728842672787832836)) (node (lf 11216124835161132335144) (lf 783709902341521432) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 53332555817037) (lf 136347495530560) (lf 53332555817037) (lf 53332555817037)) (node (lf 16846315707) (lf 1062942977796333610) (lf 16846315707) (lf 16846315707))) (node (node (lf 51129237069845) (lf 11678277678) (lf 8707691958588081111082) (lf 51129237069845)) (node (lf 12550824091) (lf 92363272060968) (lf 12550824091) (lf 12550824091)) (node (lf 106994141370981130044981282) (lf 9298276037806919712880) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034785) (lf 111057050353734) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 2483200005) (lf 3440961) (lf 909817289648668680) (lf 2483200005)) (node (lf 125355601207458) (lf 1008926176385433690) (lf 125355601207458) (lf 125355601207458)) (node (lf 12322920488879339913230) (lf 123151745286188) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 138554573168874) (lf 945832893937762316) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 5301723147) (lf 3342691) (lf 828739301948194828) (lf 5301723147)) (node (lf 8633913991695749628042) (lf 79169937997840) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12618104422856248672326) (lf 14227767360) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1135043461982863572) (lf 909832139095752740) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 954848892909928580) (lf 878301993096364056) (lf 990873288862040084) (lf 954848892909928580)) (node (lf 31339772796967) (lf 981868287690899480) (lf 31339772796967) (lf 31339772796967)) (node (lf 51132995575837) (lf 1117015860944044096) (lf 51132995575837) (lf 51132995575837)) (node (lf 139105067245805) (lf 1062954527366152242) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10805813397) (lf 13826023502) (lf 909828284765208632) (lf 10805813397)) (node (lf 516151) (lf 117659019165736) (lf 516151) (lf 516151)) (node (lf 1876069) (lf 76972189384712) (lf 1876069) (lf 1876069)) (node (lf 3293443) (lf 134155384815686) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208351879) (lf 3162443) (lf 111055641018376) (lf 11208351879)) (node (lf 100617059360903) (lf 6198808649475800924176) (lf 100617059360903) (lf 100617059360903)) (node (lf 50033618231379) (lf 1135020364117164076) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040714415) (lf 738671709124853780) (lf 16040714415) (lf 16040714415))) (node (node (lf 18143082815497) (lf 3277173) (lf 8117477196528920117260) (lf 18143082815497)) (node (lf 7449468967) (lf 8855391997673941401616) (lf 7449468967) (lf 7449468967)) (node (lf 1843413) (lf 119860995244116) (lf 1843413) (lf 1843413)) (node (lf 16577880247) (lf 1099000915631702052) (lf 16577880247) (lf 16577880247))) (node (node (lf 7896026202252887867526) (lf 954870333855924252) (lf 801730898323456036) (lf 7896026202252887867526)) (node (lf 9076653869361651925158) (lf 981870486713892892) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1135030266232520860) (lf 1008923970718318668) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9445872513900345131228) (lf 1004423675531460664) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 86441664369572614215221262) (lf 1008913531129298998) (lf 111055641034820) (lf 86441664369572614215221262)) (node (lf 11953868503918561476612) (lf 1134999473396121640) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7449944167) (lf 12818350088) (lf 7449944167) (lf 7449944167)) (node (lf 3293461) (lf 115461539561554) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 286727) (lf 3326245) (lf 129749620686943) (lf 286727)) (node (lf 6509830173) (lf 117660831105100) (lf 1098999263142838342) (lf 6509830173)) (node (lf 99740291233317385855918146) (lf 1116988373152940076) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 8255266891) (lf 134153237331976) (lf 8255266891) (lf 8255266891))) (node (node (lf 13624254603) (lf 3375445) (lf 7453151215494289850380) (lf 13624254603)) (node (lf 7046766629) (lf 954842291477250064) (lf 7046766629) (lf 7046766629)) (node (lf 8929206034056095482002) (lf 102266258800686) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577896691) (lf 945837291984273428) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013723795) (lf 3441023) (lf 747678906567671828) (lf 12013723795)) (node (lf 7583686673) (lf 9150341748868272947224) (lf 7583686673) (lf 7583686673)) (node (lf 121510733439131) (lf 1116992771199696950) (lf 121510733439131) (lf 121510733439131)) (node (lf 17249018041) (lf 1004403883382341674) (lf 17249018041) (lf 17249018041))) (node (node (lf 6107389979) (lf 4496818220) (lf 1062939679261524004) (lf 6107389979)) (node (lf 136351858475176) (lf 8265069172313467502620) (lf 136351858475176) (lf 136351858475176)) (node (lf 15101304993) (lf 8855419056655101018196) (lf 15101304993) (lf 15101304993)) (node (lf 2023647) (lf 122610311200836) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1597579) (lf 3277107) (lf 1062926485121237000) (lf 1597579)) (node (lf 417827) (lf 1008919579315667022) (lf 1062970465587101788) (lf 417827)) (node (lf 59928551710733) (lf 963870381587218476) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727060930605) (lf 860288693293219852) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 86321394720907) (lf 3318163) (lf 8707610877302113878028) (lf 86321394720907)) (node (lf 32438747504683) (lf 113259361976336) (lf 32438747504683) (lf 32438747504683)) (node (lf 14295916693) (lf 8265123225404600696878) (lf 14295916693) (lf 14295916693)) (node (lf 13724918087124272316500) (lf 1004396186398179364) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10182981046450943836164) (lf 927848735286345744) (lf 81370840334356) (lf 10182981046450943836164)) (node (lf 63225610002451) (lf 113259898847256) (lf 63225610002451) (lf 63225610002451)) (node (lf 68725718605909) (lf 1117005965339246656) (lf 68725718605909) (lf 68725718605909)) (node (lf 2072701) (lf 1099000916034355242) (lf 2072701) (lf 2072701))) (node (node (lf 51129237020685) (lf 95662008434734) (lf 1062942977796128810) (lf 51129237020685)) (node (lf 138001260109995) (lf 981877083783659560) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876163) (lf 122606552866852) (lf 1876163) (lf 1876163)) (node (lf 8657838145) (lf 122609640030278) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 11074117765) (lf 3178821) (lf 1062939679260966920) (lf 11074117765)) (node (lf 1368103) (lf 1117015865977405536) (lf 1368103) (lf 1368103)) (node (lf 1843407) (lf 116553870311468) (lf 1843407) (lf 1843407)) (node (lf 7584211047) (lf 990868890211549196) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731956871) (lf 3342697) (lf 8707691942095406694412) (lf 9731956871)) (node (lf 24741897609229) (lf 1008885487811166224) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134423) (lf 16107044928) (lf 14430134423) (lf 14430134423)) (node (lf 2023543) (lf 1004418176631062564) (lf 2023543) (lf 2023543))) (node (node (lf 5838675991) (lf 107212584878104) (lf 1098959680724336660) (lf 5838675991)) (node (lf 93696104730989123407855654) (lf 8265069170114444247064) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 105180088500219139439820828) (lf 1135043453861691456) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 16980599021) (lf 1099000916571226162) (lf 16980599021) (lf 16980599021))) (node (node (lf 10537312397) (lf 14630469667) (lf 1062950674377506872) (lf 10537312397)) (node (lf 1564847) (lf 819747495453573160) (lf 1564847) (lf 1564847)) (node (lf 7047258149) (lf 122605478772744) (lf 7047258149) (lf 7047258149)) (node (lf 3178761) (lf 1004423676739420234) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9739988966106397196292) (lf 3342667) (lf 129749620391944) (lf 9739988966106397196292)) (node (lf 8486285992611741450374) (lf 6420223621556246741008) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 63228026216531) (lf 1080980466318344236) (lf 63228026216531) (lf 63228026216531)) (node (lf 7584211053) (lf 1004396185324437524) (lf 7584211053) (lf 7584211053))) (node (node (lf 10805715085) (lf 3408249) (lf 8117513225325939146764) (lf 10805715085)) (node (lf 131403384971407) (lf 8855401004873196158992) (lf 131403384971407) (lf 131403384971407)) (node (lf 1843353) (lf 119861129461846) (lf 1843353) (lf 1843353)) (node (lf 9150697582724241866934) (lf 1004403883113906214) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 18143619751945) (lf 107213658357800) (lf 909817289648930852) (lf 18143619751945)) (node (lf 1515577) (lf 10469605404) (lf 1515577) (lf 1515577)) (node (lf 794719) (lf 1135026961187029068) (lf 794719) (lf 794719)) (node (lf 1007735) (lf 1062954527768805432) (lf 1007735) (lf 1007735))) (node (node (lf 1564833) (lf 107214866579514) (lf 990902974870536260) (lf 1564833)) (node (lf 56630687948871) (lf 1134999473396219944) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449927719) (lf 6375915528) (lf 7449927719) (lf 7449927719)) (node (lf 3490073) (lf 1062964968028889170) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309863) (lf 134155384815720) (lf 77978150488493595035746308)) (node (lf 4362346513) (lf 123158389325900) (lf 8707809069770579001418) (lf 4362346513)) (node (lf 99740291233317385788735498) (lf 524332) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726091) (lf 666609717040283660) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624369291) (lf 3424599) (lf 9002677717688710758412) (lf 13624369291)) (node (lf 3825541129) (lf 1116971880478507024) (lf 3825541129) (lf 3825541129)) (node (lf 51132995624981) (lf 123156980039726) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880275) (lf 1004423673115541524) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161436819) (lf 756694357259911184) (lf 8707628896098669903892) (lf 14161436819)) (node (lf 4362444817) (lf 83567179038744) (lf 4362444817) (lf 4362444817)) (node (lf 120410684874907) (lf 8855446061760190873654) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615675) (lf 105014769532970) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698127515) (lf 119859854393388) (lf 8707691956389057855526) (lf 14698127515)) (node (lf 136351858360472) (lf 8265123215508996046876) (lf 136351858360472) (lf 136351858360472)) (node (lf 843877) (lf 8855446079352376918102) (lf 843877) (lf 843877)) (node (lf 1827007) (lf 14966128708) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1089541) (lf 3506487) (lf 945837291111350280) (lf 1089541)) (node (lf 1466531) (lf 981901280086278228) (lf 1466531) (lf 1466531)) (node (lf 59929625468941) (lf 1135007169977434156) (lf 59929625468941) (lf 59929625468941)) (node (lf 110016824881924623630630956) (lf 76972189843468) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 79174300680324) (lf 3473761) (lf 765688907164893196) (lf 79174300680324)) (node (lf 90068884478223274941366282) (lf 131951059927056) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16443482325) (lf 9298239972726016966702) (lf 16443482325) (lf 16443482325)) (node (lf 136905641320661) (lf 828752497765449764) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 86321931657349) (lf 1008913528579162128) (lf 1098959680724058132) (lf 86321931657349)) (node (lf 133603213631667) (lf 131951596797976) (lf 133603213631667) (lf 133603213631667)) (node (lf 68725718605853) (lf 1080980466318344256) (lf 68725718605853) (lf 68725718605853)) (node (lf 70926889558125) (lf 105015306403890) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10478164980977407000588) (lf 963877534318641198) (lf 8707854088174666743850) (lf 10478164980977407000588)) (node (lf 2064570) (lf 1134999473395957800) (lf 2064570) (lf 2064570)) (node (lf 1892547) (lf 12818571332) (lf 1892547) (lf 1892547)) (node (lf 17249018097) (lf 12818645062) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1006706695) (lf 3293509) (lf 990885382684229640) (lf 1006706695)) (node (lf 88859811120685952419553314) (lf 6198790635077291409424) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 15101190289) (lf 131948912148524) (lf 15101190289) (lf 15101190289)) (node (lf 7449731119) (lf 122604942589964) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892706443) (lf 3342701) (lf 945832893065232396) (lf 13892706443)) (node (lf 7315234853) (lf 954842291477512208) (lf 7315234853) (lf 7315234853)) (node (lf 1761493) (lf 14630469708) (lf 1761493) (lf 1761493)) (node (lf 8121147447) (lf 105014367158308) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268893319) (lf 1080971123154092056) (lf 747687705076613156) (lf 10268893319)) (node (lf 101717107957911) (lf 9298140881439586730008) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103053766869) (lf 1008919572671742028) (lf 139103053766869) (lf 139103053766869)) (node (lf 17249050869) (lf 105015709057080) (lf 17249050869) (lf 17249050869))) (node (node (lf 8117288054694580748428) (lf 16107724912) (lf 909828286778523704) (lf 8117288054694580748428)) (node (lf 581699) (lf 92364077531176) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 105014500835336) (lf 7852564549) (lf 7852564549)) (node (lf 3293449) (lf 1062960575552520266) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1138699) (lf 3359055) (lf 1062960569982205960) (lf 1138699)) (node (lf 2751782949) (lf 7822176171160722800656) (lf 2751782949) (lf 2751782949)) (node (lf 102157552558725185994768402) (lf 1080981565829988396) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13577380161132323242088) (lf 860288693830090772) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1812111379) (lf 3539321) (lf 8707854071681992327180) (lf 1812111379)) (node (lf 1071961176664260750) (lf 8855446040869469945872) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51133398278219) (lf 138553498501216) (lf 51133398278219) (lf 51133398278219)) (node (lf 66528306077753) (lf 105014501097510) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10330428900450345598984) (lf 92363473551400) (lf 1062939679261229092) (lf 10330428900450345598984)) (node (lf 31339772715033) (lf 138548935098396) (lf 31339772715033) (lf 31339772715033)) (node (lf 1843423) (lf 1117024657037197388) (lf 1843423) (lf 1843423)) (node (lf 909407) (lf 1099000916973879352) (lf 909407) (lf 909407))) (node (node (lf 1564827) (lf 123158389325888) (lf 990907372917112900) (lf 1564827)) (node (lf 12027664488512300269574) (lf 8855401018067335692328) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 66528037642343) (lf 115461539381256) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473693) (lf 1099000918718709842) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1335429) (lf 3326251) (lf 666609712007053320) (lf 1335429)) (node (lf 10805813393) (lf 136350381572172) (lf 9003002010946742485066) (lf 10805813393)) (node (lf 1053955576127045770) (lf 14362001452) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846250187) (lf 1004392886252634124) (lf 16846250187) (lf 16846250187))) (node (node (lf 42333143965709) (lf 3391835) (lf 738667309400621068) (lf 42333143965709)) (node (lf 101716168335525) (lf 783705505100316688) (lf 101716168335525) (lf 101716168335525)) (node (lf 64327672045637) (lf 95662612414510) (lf 64327672045637) (lf 64327672045637)) (node (lf 16309182643) (lf 1062954525352886292) (lf 16309182643) (lf 16309182643))) (node (node (lf 46730922074131) (lf 107212047745040) (lf 7748461254658811691028) (lf 46730922074131)) (node (lf 7583834153) (lf 1080947480969183256) (lf 7583834153) (lf 7583834153)) (node (lf 9224371956933029609626) (lf 116553870311488) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599019) (lf 990896932791222314) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698111115) (lf 131952334995500) (lf 1098969576328691750) (lf 14698111115)) (node (lf 11584834533905444192282) (lf 783718697226567720) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 942183) (lf 9298167939321234718810) (lf 942183) (lf 942183)) (node (lf 8658067569) (lf 134153237332036) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4630585349) (lf 3522875) (lf 765702099425329160) (lf 4630585349)) (node (lf 10773348921001831055364) (lf 981902379597906006) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 61028197556295) (lf 113254932676652) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104396091621) (lf 122604942311436) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1171471) (lf 3162467) (lf 8707628891700623392780) (lf 1171471)) (node (lf 837765199679471754) (lf 819734302119346192) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1098999269653364884) (lf 136351656640566) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905641205973) (lf 122606552907812) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 702645114753925252) (lf 89620398571544) (lf 8707773011286746021908) (lf 702645114753925252)) (node (lf 1089971177395601554) (lf 83567984508952) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 68725987057741) (lf 1117010363385823296) (lf 68725987057741) (lf 68725987057741)) (node (lf 114852675792889672658419804) (lf 990889780932476978) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 121506572230805) (lf 13087719478) (lf 945853783786160178) (lf 121506572230805)) (node (lf 2064540) (lf 8855220874082240544808) (lf 2064540) (lf 2064540)) (node (lf 1925283) (lf 122610311200831) (lf 1925283) (lf 1925283)) (node (lf 3187075) (lf 129749620613190) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617368583) (lf 3227975) (lf 990893079265738760) (lf 2617368583)) (node (lf 96218610196615) (lf 684626312492679184) (lf 96218610196615) (lf 96218610196615)) (node (lf 1974417) (lf 981897974504865836) (lf 1974417) (lf 1974417)) (node (lf 16175194287) (lf 1098983321835044876) (lf 16175194287) (lf 16175194287))) (node (node (lf 7600842263877932630150) (lf 3482023) (lf 1098955282677530636) (lf 7600842263877932630150)) (node (lf 1433647) (lf 7896134284241535614992) (lf 1433647) (lf 1433647)) (node (lf 15101255833) (lf 116562057658446) (lf 15101255833) (lf 15101255833)) (node (lf 16712130791) (lf 1062939679261450276) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429642899) (lf 878304192388087836) (lf 765702103586127908) (lf 14429642899)) (node (lf 135802102669463) (lf 756690504405811228) (lf 135802102669463) (lf 135802102669463)) (node (lf 139103053717661) (lf 1080980466318344268) (lf 139103053717661) (lf 139103053717661)) (node (lf 139104664527069) (lf 1004413779926663224) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 778273) (lf 107214598144054) (lf 9003002001051137835064) (lf 778273)) (node (lf 1728707) (lf 981877083783823400) (lf 1728707) (lf 1728707)) (node (lf 15906676901) (lf 122607492284424) (lf 15906676901) (lf 15906676901)) (node (lf 3293453) (lf 1098989367538212938) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2885804043) (lf 3490127) (lf 1098999263142838280) (lf 2885804043)) (node (lf 3825541159) (lf 9297915697060171284496) (lf 3825541159) (lf 3825541159)) (node (lf 120410953392339) (lf 1135026961187029036) (lf 120410953392339) (lf 120410953392339)) (node (lf 1990771) (lf 122605479165972) (lf 1990771) (lf 1990771))) (node (node (lf 3422773267) (lf 3391869) (lf 9003074034455920082956) (lf 3422773267)) (node (lf 4362461229) (lf 702645109048705048) (lf 4362461229) (lf 4362461229)) (node (lf 67626072694859) (lf 837769591349788726) (lf 67626072694859) (lf 67626072694859)) (node (lf 13872528070710259417144) (lf 1004423674323501094) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 12416393365) (lf 981877088682983464) (lf 8117477209723059650596) (lf 12416393365)) (node (lf 66524816023593) (lf 1008892084880932892) (lf 66524816023593) (lf 66524816023593)) (node (lf 1843297) (lf 8265096221399022469198) (lf 1843297) (lf 1843297)) (node (lf 2105583) (lf 111063492804676) (lf 2105583) (lf 2105583))) (node (node (lf 1826967) (lf 136347495456832) (lf 1062970465587003460) (lf 1826967)) (node (lf 50033081294923) (lf 9298239969427482083368) (lf 50033081294923) (lf 50033081294923)) (node (lf 13282196226605860044900) (lf 120952655151112) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3440927) (lf 1062970471157170268) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 155653) (lf 3227941) (lf 1098999263142862940) (lf 155653)) (node (lf 2214830105) (lf 116559171977292) (lf 990902974870536262) (lf 2214830105)) (node (lf 50033081278475) (lf 963865983540641836) (lf 50033081278475) (lf 50033081278475)) (node (lf 7315742795) (lf 129755190755336) (lf 7315742795) (lf 7315742795))) (node (node (lf 9597722763) (lf 3277139) (lf 6789068428839538032652) (lf 9597722763)) (node (lf 57727112241161) (lf 79169132527632) (lf 57727112241161) (lf 57727112241161)) (node (lf 8043744303020015894674) (lf 1135039055815114796) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8255332435) (lf 909808494965243924) (lf 8255332435) (lf 8255332435))) (node (node (lf 10403094675) (lf 3359103) (lf 738671709728833556) (lf 10403094675)) (node (lf 7583686697) (lf 6715371531134182948888) (lf 7583686697) (lf 7583686697)) (node (lf 104576584825608357357895706) (lf 1116992771199598646) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249018101) (lf 1099000915765919782) (lf 17249018101) (lf 17249018101))) (node (node (lf 6107144219) (lf 107214597963820) (lf 990882084955062308) (lf 6107144219)) (node (lf 136901614297241) (lf 1080949679992700956) (lf 136901614297241) (lf 136901614297241)) (node (lf 12987084341976450695200) (lf 9150593980134220103758) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056415) (lf 122609640030276) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1597575) (lf 3244337) (lf 909804095508938760) (lf 1597575)) (node (lf 303139) (lf 963883583041880142) (lf 9003002015344788996178) (lf 303139)) (node (lf 42336231399437) (lf 16912449580) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129722712141) (lf 860285394758287372) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 81000833945388945089052676) (lf 3178845) (lf 9002749775282748817420) (lf 81000833945388945089052676)) (node (lf 12349415590) (lf 100065222246416) (lf 12349415590) (lf 12349415590)) (node (lf 12544308438262509879316) (lf 1116988373153087534) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 68727597867093) (lf 860278799299035172) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 83418980732527781374738436) (lf 107212047908880) (lf 909808493555908628) (lf 83418980732527781374738436)) (node (lf 11216124825265393434640) (lf 100065759117336) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 68725987057755) (lf 954876376337989696) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846250203) (lf 1062972119015325738) (lf 16846250203) (lf 16846250203))) (node (node (lf 51129237069837) (lf 11677491246) (lf 93465468239914) (lf 51129237069837)) (node (lf 16845856947) (lf 92364077367336) (lf 16845856947) (lf 16845856947)) (node (lf 1892581) (lf 14965792776) (lf 1892581) (lf 1892581)) (node (lf 8658034753) (lf 122609103093830) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4630683653) (lf 3506497) (lf 945846087204503560) (lf 4630683653)) (node (lf 1026913085091496068) (lf 1080983770423492698) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 16040714443) (lf 131948912050220) (lf 16040714443) (lf 16040714443)) (node (lf 138554371817700) (lf 1004418175020449804) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 5301723143) (lf 3178857) (lf 7453313345080875483148) (lf 5301723143)) (node (lf 3020251173) (lf 927820693310537744) (lf 3020251173) (lf 3020251173)) (node (lf 12618104422856248672278) (lf 14362001472) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1117027414004498644) (lf 1004413778584485924) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 954848893111279748) (lf 107212584779800) (lf 8707854076080038838292) (lf 954848893111279748)) (node (lf 30239992635415) (lf 1008889885857775640) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725718556701) (lf 1135030259721961536) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067245789) (lf 1062947375842844722) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10805813389) (lf 14227767331) (lf 945857082321043512) (lf 10805813389)) (node (lf 516143) (lf 119858042454056) (lf 516143) (lf 516143)) (node (lf 7315726437) (lf 122604941836296) (lf 7315726437) (lf 7315726437)) (node (lf 3318163) (lf 945866978798223434) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208417415) (lf 3244363) (lf 115454224400392) (lf 11208417415)) (node (lf 127005875364007) (lf 702640711002193936) (lf 127005875364007) (lf 127005875364007)) (node (lf 63227757764691) (lf 963886874261880876) (lf 63227757764691) (lf 63227757764691)) (node (lf 8855513644349823500462) (lf 1004392886789505044) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1140957193) (lf 3309941) (lf 909804097522712588) (lf 1140957193)) (node (lf 91277957943849737030778894) (lf 9150539902853831098384) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 2040021) (lf 123159530176596) (lf 2040021) (lf 2040021)) (node (lf 16577781975) (lf 1004396186532397094) (lf 16577781975) (lf 16577781975))) (node (node (lf 1253401) (lf 963877533110681628) (lf 801730900605157412) (lf 1253401)) (node (lf 9076653869361651925142) (lf 1008892084880769052) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1135028616763703452) (lf 1008926169741606988) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1056887) (lf 105015709335608) (lf 1056887) (lf 1056887))) (node (node (lf 1319067) (lf 1080971125167358006) (lf 120952453644356) (lf 1319067)) (node (lf 11953940561512599404548) (lf 981877083783921704) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7986815079) (lf 6375899144) (lf 7986815079) (lf 7986815079)) (node (lf 3326229) (lf 115455701016658) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 155659) (lf 3162407) (lf 129757338239080) (lf 155659)) (node (lf 2214797329) (lf 119857706909772) (lf 129749620686918) (lf 2214797329)) (node (lf 99739700883462732043010058) (lf 1135002771930857516) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7181262891) (lf 134148203995144) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476787339) (lf 3424597) (lf 7748299120674179547148) (lf 11476787339)) (node (lf 31338833158153) (lf 963849490866208784) (lf 31338833158153) (lf 31338833158153)) (node (lf 1744981) (lf 11677466670) (lf 1744981) (lf 1744981)) (node (lf 16846332147) (lf 1004418175557320724) (lf 16846332147) (lf 16846332147))) (node (node (lf 14161207443) (lf 3506559) (lf 7748380189865518874644) (lf 14161207443)) (node (lf 4362444841) (lf 783709901133545496) (lf 4362444841) (lf 4362444841)) (node (lf 138003542139083) (lf 8265069186607118663734) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153058410315284664) (lf 105014769516586) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10537361555) (lf 13086752812) (lf 1098968476817358884) (lf 10537361555)) (node (lf 136351858475160) (lf 8043735265026314502172) (lf 136351858475160) (lf 136351858475160)) (node (lf 17248821469) (lf 8855446078252865290324) (lf 17248821469) (lf 17248821469)) (node (lf 2023615) (lf 6979878975) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1335443) (lf 3309875) (lf 1098955282677071880) (lf 1335443)) (node (lf 1351843) (lf 1080977173353726030) (lf 1098999263142936668) (lf 1351843)) (node (lf 59929625468997) (lf 1008906378532012076) (lf 59929625468997) (lf 59929625468997)) (node (lf 62129722466349) (lf 828739303625916428) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 86321394720901) (lf 3375457) (lf 9002758782482003574796) (lf 86321394720901)) (node (lf 32438747488267) (lf 116557896908816) (lf 32438747488267) (lf 32438747488267)) (node (lf 134705007206611) (lf 9298140893534214635566) (lf 134705007206611) (lf 134705007206611)) (node (lf 13724936101522781798484) (lf 860285396368900132) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10182981046451145187332) (lf 954870333050617872) (lf 1062930883168206868) (lf 10182981046451145187332)) (node (lf 63225878437907) (lf 116558433779736) (lf 63225878437907) (lf 63225878437907)) (node (lf 51133398294557) (lf 963886874261880896) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727732084845) (lf 105015306387506) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 85837127537679366701088780) (lf 107214061174830) (lf 909820590197129258) (lf 85837127537679366701088780)) (node (lf 9224227823600260169882) (lf 1008898681950535720) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876131) (lf 105014367084580) (lf 1876131) (lf 1876131)) (node (lf 17249050873) (lf 120959097602118) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 11074183301) (lf 3195205) (lf 828753594659684360) (lf 11074183301)) (node (lf 30239724216359) (lf 1135030264486920288) (lf 30239724216359) (lf 30239724216359)) (node (lf 1974479) (lf 117653516156972) (lf 1974479) (lf 1974479)) (node (lf 7584211023) (lf 1004423672578670604) (lf 7584211023) (lf 7584211023))) (node (node (lf 11745239183) (lf 3178861) (lf 9002839847275296391180) (lf 11745239183)) (node (lf 59926403964965) (lf 1080943082922835984) (lf 59926403964965) (lf 59926403964965)) (node (lf 16577650839) (lf 16643981376) (lf 16577650839) (lf 16577650839)) (node (lf 8121147507) (lf 990896932388569124) (lf 8121147507) (lf 8121147507))) (node (node (lf 5838659603) (lf 927848735823216664) (lf 9003074038853966594068) (lf 5838659603)) (node (lf 93696104730989123407855638) (lf 9298086838244058185752) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 105181121531399715726983196) (lf 954876376337989708) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 16980599005) (lf 105015709040696) (lf 16980599005) (lf 16980599005))) (node (node (lf 121506572181645) (lf 14631329882) (lf 1098979471933341752) (lf 121506572181645)) (node (lf 11806492703664705568800) (lf 8855256902879259574312) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852630117) (lf 105014366601224) (lf 7852630117) (lf 7852630117)) (node (lf 3211529) (lf 111063493050442) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9740061023700435124228) (lf 3375437) (lf 134148203773960) (lf 9740061023700435124228)) (node (lf 8486322021408760414342) (lf 92368640737296) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 50033618214931) (lf 1117009263874179116) (lf 50033618214931) (lf 50033618214931)) (node (lf 7584211049) (lf 860285395295158292) (lf 7584211049) (lf 7584211049))) (node (node (lf 87970662170764) (lf 3424633) (lf 945832894541742092) (lf 87970662170764)) (node (lf 131403384938639) (lf 8265123208911926280208) (lf 131403384938639) (lf 131403384938639)) (node (lf 2039961) (lf 123159932829786) (lf 2039961) (lf 2039961)) (node (lf 2039929) (lf 105014501081126) (lf 2039929) (lf 2039929))) (node (node (lf 31337759285257) (lf 13087604776) (lf 945846087204765732) (lf 31337759285257)) (node (lf 35737953558569) (lf 116558702215196) (lf 35737953558569) (lf 35737953558569)) (node (lf 778331) (lf 1080987063388209228) (lf 778331) (lf 778331)) (node (lf 1007727) (lf 1062950674377728056) (lf 1007727) (lf 1007727))) (node (node (lf 1826977) (lf 954870335869190202) (lf 111057654333508) (lf 1826977)) (node (lf 47834057990151) (lf 8265069178910537269288) (lf 47834057990151) (lf 47834057990151)) (node (lf 6912794663) (lf 14965850120) (lf 6912794663) (lf 6912794663)) (node (lf 3375389) (lf 1062972121699680338) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1106053) (lf 3326247) (lf 1099008064269221996) (lf 1106053)) (node (lf 6509830161) (lf 131948912148515) (lf 9002956974950468698186) (lf 6509830161)) (node (lf 129207314800843) (lf 622636) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726059) (lf 1004384090159480844) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624500363) (lf 3490135) (lf 6272631652368769122316) (lf 13624500363)) (node (lf 7046897705) (lf 1134986279256424464) (lf 7046897705) (lf 7046897705)) (node (lf 64327135158341) (lf 131953073193006) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880243) (lf 105013293416468) (lf 16577880243) (lf 16577880243))) (node (node (lf 7748434236364146507923) (lf 878294295977984016) (lf 828743699860488212) (lf 7748434236364146507923)) (node (lf 7583834157) (lf 83567984345112) (lf 7583834157) (lf 7583834157)) (node (lf 9224371956933029675210) (lf 1080966172667019322) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8255266907) (lf 122606955577386) (lf 8255266907) (lf 8255266907))) (node (node (lf 12550627475) (lf 123156241842220) (lf 9002839861568947552294) (lf 12550627475)) (node (lf 1531963) (lf 9298140883638609985564) (lf 1531963) (lf 1531963)) (node (lf 876645) (lf 9298167937122211463254) (lf 876645) (lf 876645)) (node (lf 9445859000902036996286) (lf 129755190755396) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 872488965) (lf 3522871) (lf 1062930883167813640) (lf 872488965)) (node (lf 1351717) (lf 1008922877850550356) (lf 1351717) (lf 1351717)) (node (lf 12249124504285601153036) (lf 1008908577555300396) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 110016382146554406048989228) (lf 122604942295052) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 85771571798154) (lf 3490145) (lf 7453250294686092181516) (lf 85771571798154)) (node (lf 90068884532266470469812234) (lf 136349106503696) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14832803989) (lf 12214337590) (lf 14832803989) (lf 14832803989)) (node (lf 139104664576213) (lf 1004403882979688484) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 117108525703317) (lf 1080971122617221136) (lf 7748542319452104507412) (lf 117108525703317)) (node (lf 133603213598867) (lf 136349643374616) (lf 133603213598867) (lf 133603213598867)) (node (lf 53332555767885) (lf 1117009263874179136) (lf 53332555767885) (lf 53332555767885)) (node (lf 70926889558109) (lf 122607492448306) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 10478164982626875768844) (lf 981891932828155950) (lf 9003001993354556440618) (lf 10478164982626875768844)) (node (lf 16912957596) (lf 95668786282536) (lf 16912957596) (lf 16912957596)) (node (lf 1892515) (lf 14965850175) (lf 1892515) (lf 1892515)) (node (lf 17248952545) (lf 6980100166) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1543577607) (lf 3342661) (lf 93465468026888) (lf 1543577607)) (node (lf 88859811084653856798556166) (lf 684626311150501904) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16174932113) (lf 136347495530540) (lf 16174932113) (lf 16174932113)) (node (lf 16175194347) (lf 1062954524816015372) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745222791) (lf 3285391) (lf 990868890010025996) (lf 11745222791)) (node (lf 7315234829) (lf 1008885487811264528) (lf 7315234829) (lf 7315234829)) (node (lf 16711868629) (lf 15033172044) (lf 16711868629) (lf 16711868629)) (node (lf 7986798647) (lf 90166933577764) (lf 7986798647) (lf 7986798647))) (node (node (lf 12282175639) (lf 1135014318682636312) (lf 6789167521225479897124) (lf 12282175639)) (node (lf 135802102669491) (lf 8855446045267516456984) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733455517) (lf 963886874261880908) (lf 121510733455517) (lf 121510733455517)) (node (lf 141304224653533) (lf 101161445670968) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 270363) (lf 16913031292) (lf 8707773031077955321912) (lf 270363)) (node (lf 614467) (lf 927833887450071080) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 105014769303560) (lf 7852564517) (lf 7852564517)) (node (lf 3326217) (lf 1062960569982378058) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1812045835) (lf 3408207) (lf 990907372917112840) (lf 1812045835)) (node (lf 31338833174565) (lf 8264898028930557345808) (lf 31338833174565) (lf 31338833174565)) (node (lf 102158438002440724053245970) (lf 1135024762163740716) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175194349) (lf 1004403881905946644) (lf 16175194349) (lf 16175194349))) (node (node (lf 3422724115) (lf 3187075) (lf 9003001976861882023948) (lf 3422724115)) (node (lf 1071961176664227982) (lf 9298167898639304491024) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51133398278171) (lf 136355548954736) (lf 51133398278171) (lf 51133398278171)) (node (lf 13872528070710259515496) (lf 122606687141926) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10268893333) (lf 927833893154439208) (lf 1098968476817063972) (lf 10268893333)) (node (lf 66524279136297) (lf 85767007764508) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827035) (lf 1135039055815114828) (lf 1827035) (lf 1827035)) (node (lf 115457138689183988937637950) (lf 12818366532) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1826971) (lf 131954482479168) (lf 115455700910148) (lf 1826971)) (node (lf 12027736546106338197510) (lf 8855419032465845207080) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66527500754985) (lf 115455096930312) (lf 66527500754985) (lf 66527500754985)) (node (lf 3490077) (lf 120959097700444) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1597573) (lf 3506477) (lf 738667307118723080) (lf 1597573)) (node (lf 10805780625) (lf 138546787221539) (lf 1062960569982451786) (lf 10805780625)) (node (lf 1053962173196812426) (lf 14630469676) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846250155) (lf 860278797688422412) (lf 16846250155) (lf 16846250155))) (node (node (lf 42334217707533) (lf 3440987) (lf 7453223273088327909388) (lf 42334217707533)) (node (lf 101166412513444) (lf 7822203192758487072784) (lf 101166412513444) (lf 101166412513444)) (node (lf 51132995510293) (lf 954858784151830574) (lf 51132995510293) (lf 51132995510293)) (node (lf 9224480056519836713138) (lf 1062930883168428052) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15944596496389) (lf 878297594512916496) (lf 8117396136133673811988) (lf 15944596496389)) (node (lf 7583637521) (lf 1116976278525018136) (lf 7583637521) (lf 7583637521)) (node (lf 9224371956382669815962) (lf 117653516156992) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599003) (lf 1004423674591936554) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698373275) (lf 131948912074796) (lf 9002956955159259398182) (lf 14698373275)) (node (lf 11585104751532957909018) (lf 11274649640) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 942187) (lf 9298239996915272777818) (lf 942187) (lf 942187)) (node (lf 8658067553) (lf 134148203995204) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1409392645) (lf 3350935) (lf 801730896981164040) (lf 1409392645)) (node (lf 10773348923200854310916) (lf 1008923977362178134) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 43435743043599) (lf 116553870213164) (lf 43435743043599) (lf 43435743043599)) (node (lf 1135039063399416036) (lf 909804096918732812) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1140973579) (lf 3195235) (lf 9002776796880513089548) (lf 1140973579)) (node (lf 1053944579064422562) (lf 7822239221555506102288) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1761367) (lf 116560715481146) (lf 1761367) (lf 1761367)) (node (lf 139104664461525) (lf 105014366879780) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7822122132367603810436) (lf 107212584615960) (lf 9002920916466635718676) (lf 7822122132367603810436)) (node (lf 1089973376418857106) (lf 1008889885857677336) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 53332555702301) (lf 1008926169741606976) (lf 53332555702301) (lf 53332555702301)) (node (lf 14020102025499227619420) (lf 1004423675128807474) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10537361549) (lf 1597504) (lf 97863514751026) (lf 10537361549)) (node (lf 1564735) (lf 100066832859176) (lf 1564735) (lf 1564735)) (node (lf 1990851) (lf 14966128703) (lf 1990851) (lf 1990851)) (node (lf 3195139) (lf 129757338239046) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4764852231) (lf 3260743) (lf 101162049536008) (lf 4764852231)) (node (lf 127005338443943) (lf 684626313297985552) (lf 127005338443943) (lf 127005338443943)) (node (lf 16175079569) (lf 1008919572671741996) (lf 16175079569) (lf 16175079569)) (node (lf 16040943823) (lf 1098955282677751820) (lf 16040943823) (lf 16040943823))) (node (node (lf 1187857) (lf 3506545) (lf 990868890010042380) (lf 1187857)) (node (lf 3154468903) (lf 8265069165716397735952) (lf 3154468903) (lf 3154468903)) (node (lf 2040023) (lf 117661569302606) (lf 2040023) (lf 2040023)) (node (lf 16712130775) (lf 1062972118612672548) (lf 16712130775) (lf 16712130775))) (node (node (lf 12282159239) (lf 89620667269148) (lf 8707628904894762926116) (lf 12282159239)) (node (lf 100617327796375) (lf 8855193845887406506012) (lf 100617327796375) (lf 100617327796375)) (node (lf 1135030266232520916) (lf 1117009263874179148) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16980549869) (lf 1004418177973239864) (lf 16980549869) (lf 16980549869))) (node (node (lf 221207) (lf 927848737836482614) (lf 1062950674377801784) (lf 221207)) (node (lf 55531042086981) (lf 1008898681950699560) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443547813) (lf 105015708942344) (lf 16443547813) (lf 16443547813)) (node (lf 3326221) (lf 1099000918181838922) (lf 3326221) (lf 3326221)))) (node (node (node (lf 5033287691) (lf 3539279) (lf 129749620686856) (lf 5033287691)) (node (lf 2751782921) (lf 783705503087034384) (lf 2751782921) (lf 2751782921)) (node (lf 133605361361107) (lf 1080987063388209196) (lf 133605361361107) (lf 133605361361107)) (node (lf 8255348851) (lf 105013293137940) (lf 8255348851) (lf 8255348851))) (node (node (lf 5570256915) (lf 3416479) (lf 6272631656766815633428) (lf 5570256915)) (node (lf 3154485265) (lf 8264843990133075312664) (lf 3154485265) (lf 3154485265)) (node (lf 50033349713947) (lf 100060658925622) (lf 50033349713947) (lf 50033349713947)) (node (lf 13872528070710125199416) (lf 105014501376038) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12416458905) (lf 1080956280485314600) (lf 909817291662245924) (lf 12416458905)) (node (lf 66524816023577) (lf 1080949679992602652) (lf 66524816023577) (lf 66524816023577)) (node (lf 70925010313249) (lf 8043744299713359953998) (lf 70925010313249) (lf 70925010313249)) (node (lf 2105567) (lf 111057050353732) (lf 2105567) (lf 2105567))) (node (node (lf 1564815) (lf 136352529055808) (lf 1098999263142838340) (lf 1564815)) (node (lf 58829174317131) (lf 11677319212) (lf 58829174317131) (lf 58829174317131)) (node (lf 13282160193960349040680) (lf 122610311200776) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3490079) (lf 1062970465587028060) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 90119) (lf 3260709) (lf 1099000919389798492) (lf 90119)) (node (lf 2214830097) (lf 116561319460940) (lf 111057654333510) (lf 2214830097)) (node (lf 58829174300683) (lf 1008901980485435436) (lf 58829174300683) (lf 58829174300683)) (node (lf 7315742763) (lf 129749620613128) (lf 7315742763) (lf 7315742763))) (node (node (lf 10403029131) (lf 3293523) (lf 666609715228344332) (lf 10403029131)) (node (lf 3825541157) (lf 79169937834000) (lf 3825541157) (lf 3825541157)) (node (lf 8929188018558074372242) (lf 1135043453861691436) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8255332403) (lf 1004413777510744084) (lf 8255332403) (lf 8255332403))) (node (node (lf 12013707411) (lf 3383707) (lf 8707601874500905631764) (lf 12013707411)) (node (lf 4362461201) (lf 756688304577249304) (lf 4362461201) (lf 4362461201)) (node (lf 121510733439179) (lf 954863182198439990) (lf 121510733439179) (lf 121510733439179)) (node (lf 141303956283577) (lf 860285396771553322) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3959644179) (lf 107214866432044) (lf 8707854084876131860516) (lf 3959644179)) (node (lf 136901614182553) (lf 1134992876326453276) (lf 136901614182553) (lf 136901614182553)) (node (lf 1585337444088922144) (lf 8043744303011894837332) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2056383) (lf 120959097602116) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1204363) (lf 3162419) (lf 990868890009567240) (lf 1204363)) (node (lf 319523) (lf 981897981551394894) (lf 1098993765584797778) (lf 319523)) (node (lf 59929625469003) (lf 100059853537324) (lf 59929625469003) (lf 59929625469003)) (node (lf 68726792478797) (lf 801717705861644300) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 81000834017446539126980612) (lf 3244381) (lf 6789149493632830849036) (lf 81000834017446539126980612)) (node (lf 12349415588) (lf 9664200720) (lf 12349415588) (lf 12349415588)) (node (lf 14832804051) (lf 1135002771931004974) (lf 14832804051) (lf 14832804051)) (node (lf 112434676557187077582389332) (lf 1004393987374891044) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10182981046451145187346) (lf 89619861962768) (lf 945837291111743508) (lf 10182981046451145187346)) (node (lf 1466419) (lf 10201071640) (lf 1466419) (lf 1466419)) (node (lf 53332555816989) (lf 1008919572671742016) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846250171) (lf 1098983323848310826) (lf 16846250171) (lf 16846250171))) (node (node (lf 51129505521685) (lf 13087653934) (lf 1062942977796112426) (lf 51129505521685)) (node (lf 12550758555) (lf 927833887449907240) (lf 12550758555) (lf 12550758555)) (node (lf 1925349) (lf 105012756471820) (lf 1925349) (lf 1925349)) (node (lf 8657969249) (lf 115461539381318) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4630814725) (lf 3522881) (lf 990882084149297160) (lf 4630814725)) (node (lf 1026913085091496068) (lf 1135026965952036954) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13893197967) (lf 136347495432236) (lf 13893197967) (lf 13893197967)) (node (lf 138554573168868) (lf 990868890009985036) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 5301985295) (lf 3211625) (lf 8117396131735627300876) (lf 5301985295)) (node (lf 3020251149) (lf 954842291477413904) (lf 3020251149) (lf 3020251149)) (node (lf 12618104422856248573974) (lf 14630469696) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1135041812513980628) (lf 945860936114782244) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1237015) (lf 83567984271384) (lf 9003001981259928535060) (lf 1237015)) (node (lf 65424633258023) (lf 1080947480969445400) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725718491165) (lf 1117024657037197376) (lf 68725718491165) (lf 68725718491165)) (node (lf 16980599029) (lf 1062972119552196658) (lf 16980599029) (lf 16980599029))) (node (node (lf 121506840682637) (lf 14228676692) (lf 990893079265837112) (lf 121506840682637)) (node (lf 1564859) (lf 123156577386536) (lf 1564859) (lf 1564859)) (node (lf 7852597349) (lf 105013292728328) (lf 7852597349) (lf 7852597349)) (node (lf 3326211) (lf 1004418179181199434) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13745036271623) (lf 3260747) (lf 120952453627912) (lf 13745036271623)) (node (lf 6715398561535624495238) (lf 7822122127965194256400) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 47834460741651) (lf 981901273039798316) (lf 47834460741651) (lf 47834460741651)) (node (lf 1974385) (lf 860278798225293332) (lf 1974385) (lf 1974385))) (node (node (lf 2214731785) (lf 3252619) (lf 8707773006888699510796) (lf 2214731785)) (node (lf 96218744414351) (lf 9298113855443775946768) (lf 96218744414351) (lf 96218744414351)) (node (lf 1745049) (lf 131955623329876) (lf 1745049) (lf 1745049)) (node (lf 16577781943) (lf 1004400584578973734) (lf 16577781943) (lf 16577781943))) (node (node (lf 13745439023113) (lf 1135014318951071772) (lf 828752498369429540) (lf 13745439023113)) (node (lf 9076653869361651826838) (lf 1080949679992438812) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1135030266232471708) (lf 1080983764853276748) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1056879) (lf 101162049855544) (lf 1056879) (lf 1056879))) (node (node (lf 1319063) (lf 1135014320695902262) (lf 6979895364) (lf 1319063)) (node (lf 11953940565910645915652) (lf 1008898681950797864) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047274567) (lf 14965833736) (lf 7047274567) (lf 7047274567)) (node (lf 3375385) (lf 122609640210514) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 548875) (lf 3211559) (lf 134153237332072) (lf 548875)) (node (lf 4362346521) (lf 119859854393420) (lf 8117513259410799607882) (lf 4362346521)) (node (lf 99740291179273090748661770) (lf 12214255660) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040960235) (lf 134155384815624) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624270987) (lf 3359063) (lf 666609717644263436) (lf 13624270987)) (node (lf 57728185999397) (lf 1008885487811002384) (lf 57728185999397) (lf 57728185999397)) (node (lf 51132995625029) (lf 11677564974) (lf 51132995625029) (lf 51132995625029)) (node (lf 16443662547) (lf 990896931314827284) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013756563) (lf 1597475) (lf 8707610881700160389140) (lf 12013756563)) (node (lf 3020234769) (lf 10200907800) (lf 3020234769) (lf 3020234769)) (node (lf 121510733373595) (lf 8855392018564662329398) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056315) (lf 93464864260138) (lf 2056315) (lf 2056315))) (node (node (lf 10537361547) (lf 116561319460908) (lf 9003074047650059616292) (lf 10537361547)) (node (lf 1116994424628641944) (lf 9298113862040845713436) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 2105569) (lf 9298167936022699835476) (lf 2105569) (lf 2105569)) (node (lf 1958111) (lf 12818645060) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1597587) (lf 3359031) (lf 828743699054886920) (lf 1597587)) (node (lf 1368227) (lf 1135020368882270286) (lf 9003074078436385194076) (lf 1368227)) (node (lf 51132458639373) (lf 1080963973643681836) (lf 51132458639373) (lf 51132458639373)) (node (lf 68726792233005) (lf 1004403881369075724) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 702640716170477700) (lf 3408225) (lf 6789167508031340363788) (lf 702640716170477700)) (node (lf 58827831894059) (lf 119856431841296) (lf 58827831894059) (lf 58827831894059)) (node (lf 121510330785941) (lf 8855446057362144362542) (lf 121510330785941) (lf 121510330785941)) (node (lf 13724936103172250566740) (lf 1004400584444756004) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 86321931657363) (lf 963877532305375248) (lf 1098959680724041748) (lf 86321931657363)) (node (lf 11289920813158002606098) (lf 119856968712216) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 68725718605901) (lf 981901273039798336) (lf 68725718605901) (lf 68725718605901)) (node (lf 68727732084829) (lf 97862910771250) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10478164982626875818004) (lf 107214061273134) (lf 8707773023381373927466) (lf 10478164982626875818004)) (node (lf 16980074653) (lf 1080956277062205480) (lf 16980074653) (lf 16980074653)) (node (lf 1925351) (lf 122606687084582) (lf 1925351) (lf 1925351)) (node (lf 17249050865) (lf 120952655151174) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 90169886736517) (lf 3227973) (lf 91266444738568) (lf 90169886736517)) (node (lf 30239724199943) (lf 1117024662070427760) (lf 30239724199943) (lf 30239724199943)) (node (lf 1695889) (lf 119852807847980) (lf 1695889) (lf 1695889)) (node (lf 7584210991) (lf 105012756545548) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892722831) (lf 3244397) (lf 76970512121868) (lf 13892722831)) (node (lf 59926403964941) (lf 1116971880478670864) (lf 59926403964941) (lf 59926403964941)) (node (lf 1108007568553951382) (lf 16912449600) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121147495) (lf 990882084351082532) (lf 8121147495) (lf 8121147495))) (node (node (lf 5838921751) (lf 963859940656201752) (lf 6789149506826970382372) (lf 5838921751)) (node (lf 93696104730989123407757334) (lf 8855392002071987912728) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103322218715) (lf 963883575726948428) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304224719085) (lf 101161445654584) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14832345237) (lf 15033983072) (lf 1062950674377523256) (lf 14832345237)) (node (lf 1597507) (lf 9150404808059149271080) (lf 1597507) (lf 1597507)) (node (lf 7315693637) (lf 90166329114632) (lf 7315693637) (lf 7315693637)) (node (lf 3227913) (lf 111057654505546) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9740061028098481635332) (lf 3391821) (lf 990902974870536200) (lf 9740061028098481635332)) (node (lf 8486322024707295297670) (lf 756683906530738192) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 63227757748243) (lf 1135023662652096556) (lf 63227757748243) (lf 63227757748243)) (node (lf 7584194665) (lf 801722103908155412) (lf 7584194665) (lf 7584194665))) (node (node (lf 1204243) (lf 3449251) (lf 9002956940865608237068) (lf 1204243)) (node (lf 855780147877691534) (lf 8855419019271705673744) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1117015867253227672) (lf 131956025983066) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 66528440393833) (lf 91265841004582) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10330320810210796666888) (lf 837761900606865448) (lf 990882084149559332) (lf 10330320810210796666888)) (node (lf 35737953558553) (lf 123155772080156) (lf 35737953558553) (lf 35737953558553)) (node (lf 778327) (lf 1117015860944044108) (lf 778327) (lf 778327)) (node (lf 1007711) (lf 1062972119954849848) (lf 1007711) (lf 1007711))) (node (node (lf 1269911) (lf 1008913531397734458) (lf 1062960569982206020) (lf 1269911)) (node (lf 56630687883271) (lf 8855392010868080934952) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040911015) (lf 111063492804616) (lf 16040911015) (lf 16040911015)) (node (lf 3391773) (lf 1098993770618060882) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1138821) (lf 3162411) (lf 1099008059235991647) (lf 1138821)) (node (lf 6510092321) (lf 131952334995532) (lf 990902975675990090) (lf 6510092321)) (node (lf 1053962173398212802) (lf 13825065004) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040943819) (lf 860277698176778252) (lf 16040943819) (lf 16040943819))) (node (node (lf 1155085) (lf 3539287) (lf 6789140486433576091660) (lf 1155085)) (node (lf 7046766601) (lf 95667175669776) (lf 7046766601) (lf 7046766601)) (node (lf 46734814781461) (lf 819750793988456494) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846315731) (lf 81370840555540) (lf 16846315731) (lf 16846315731))) (node (node (lf 1220629) (lf 89619861700624) (lf 828743699994705940) (lf 1220629)) (node (lf 7583670289) (lf 927825091356885016) (lf 7583670289) (lf 7583670289)) (node (lf 8191345281055680184474) (lf 8043735281518988918842) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255135803) (lf 1004413778987139114) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698111123) (lf 123158389325868) (lf 945847186716393510) (lf 14698111123)) (node (lf 32439015923739) (lf 8855446047466539712540) (lf 32439015923739) (lf 32439015923739)) (node (lf 942181) (lf 8855446081551400173658) (lf 942181) (lf 942181)) (node (lf 2105473) (lf 129749620613188) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1409359877) (lf 3359035) (lf 1098959680723648520) (lf 1409359877)) (node (lf 10773348923201055662114) (lf 1080980471888609364) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 12249124504285601103884) (lf 1080966172666970156) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 110016824868412175078228012) (lf 105012756267020) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 85771370446980) (lf 3514795) (lf 8117333081340843999244) (lf 85771370446980)) (node (lf 102816082649227) (lf 138548129792016) (lf 102816082649227) (lf 102816082649227)) (node (lf 16443416725) (lf 116560447045686) (lf 16443416725) (lf 16443416725)) (node (lf 139104933028069) (lf 105014366863396) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 117108257235077) (lf 1135014318145765392) (lf 8117477200926966628372) (lf 117108257235077)) (node (lf 837769598262853778) (lf 819738699360550936) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 68725987057749) (lf 1135023662652096576) (lf 68725987057749) (lf 68725987057749)) (node (lf 70926889492573) (lf 1004418177570586674) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 86322065875085) (lf 1008913530592428078) (lf 1062942977796407338) (lf 86322065875085)) (node (lf 16912957596) (lf 783718698434543656) (lf 16912957596) (lf 16912957596)) (node (lf 1990891) (lf 122609103093823) (lf 1990891) (lf 1990891)) (node (lf 1157563659344281824) (lf 14966128710) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 2617319431) (lf 3162439) (lf 1062942977795899400) (lf 2617319431)) (node (lf 88859811120682653817520134) (lf 6420151563962208682000) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1974497) (lf 138546787221548) (lf 1974497) (lf 1974497)) (node (lf 16175194343) (lf 1062926485121916940) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892706439) (lf 3408241) (lf 76972793823244) (lf 13892706439)) (node (lf 59926403915789) (lf 1080943082922934288) (lf 59926403915789) (lf 59926403915789)) (node (lf 1843415) (lf 16107044940) (lf 1843415) (lf 1843415)) (node (lf 7986667575) (lf 122606553202724) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429659287) (lf 756694358065217564) (lf 765702101170208804) (lf 14429659287)) (node (lf 101717107859607) (lf 756690502258327580) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103053766813) (lf 981901273039798348) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249050861) (lf 122607895101496) (lf 17249050861) (lf 17249050861))) (node (node (lf 270359) (lf 107214598045750) (lf 9002956965054864048184) (lf 270359)) (node (lf 680003) (lf 954855485616947240) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 122606955347976) (lf 6778560549) (lf 6778560549)) (node (lf 3178765) (lf 1062972121162809418) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2885787659) (lf 3440975) (lf 1098993765584617480) (lf 2885787659)) (node (lf 22542605918217) (lf 8855193839290336739344) (lf 22542605918217) (lf 22542605918217)) (node (lf 102158438020455122562727954) (lf 1008926169741606956) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 17248952557) (lf 105013293121556) (lf 17248952557) (lf 17248952557))) (node (node (lf 5570207763) (lf 3219847) (lf 1062926485121990668) (lf 5570207763)) (node (lf 8781505959233624260750) (lf 9150666003643397701648) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 67626206978123) (lf 138554572243056) (lf 67626206978123) (lf 67626206978123)) (node (lf 13872528070710259515448) (lf 1004413778718703654) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12416393367) (lf 954855490918711336) (lf 90166933372964) (lf 12416393367)) (node (lf 66524279136281) (lf 954848888547180572) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827031) (lf 7896161339924160348238) (lf 1827031) (lf 1827031)) (node (lf 2105595) (lf 6375915588) (lf 2105595) (lf 2105595))) (node (node (lf 1237135) (lf 136347495432227) (lf 1098993765584617540) (lf 1237135)) (node (lf 12027736550504384708614) (lf 8855446054063609479208) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66528037642341) (lf 122609640030216) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522845) (lf 120953259155548) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138823) (lf 3408175) (lf 765688905285599240) (lf 1138823)) (node (lf 15100813465) (lf 138551552344140) (lf 1098989367538286666) (lf 15100813465)) (node (lf 8634058124478159274122) (lf 15033172012) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15772246187) (lf 1004393985764278284) (lf 15772246187) (lf 15772246187))) (node (node (lf 42334217674757) (lf 3473755) (lf 8117306059743079727116) (lf 42334217674757)) (node (lf 101166412513444) (lf 8264925050528321617936) (lf 101166412513444) (lf 101166412513444)) (node (lf 64327672045589) (lf 981880382318706734) (lf 64327672045589) (lf 64327672045589)) (node (lf 2007157) (lf 1062972117538930708) (lf 2007157) (lf 2007157))) (node (node (lf 46731190542357) (lf 10939924496) (lf 828743702276407316) (lf 46731190542357)) (node (lf 7583834129) (lf 1134990677302935576) (lf 7583834129) (lf 7583834129)) (node (lf 1810525) (lf 123151745384512) (lf 1810525) (lf 1810525)) (node (lf 16980598971) (lf 105014769811498) (lf 16980598971) (lf 16980598971))) (node (node (lf 1286173) (lf 136350381572140) (lf 1062940778773151782) (lf 1286173)) (node (lf 11585104751532957843482) (lf 819747494782402600) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 876579) (lf 9150666047623862812768) (lf 876579) (lf 876579)) (node (lf 8658067521) (lf 134155384815684) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 2483134469) (lf 3375425) (lf 828752495148040200) (lf 2483134469)) (node (lf 125905424130181) (lf 1080981571400237142) (lf 125905424130181) (lf 125905424130181)) (node (lf 12322920488879339946054) (lf 117653516058668) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1135039063399416036) (lf 1004413776973873164) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 3154255887) (lf 3228003) (lf 8707664920497642422284) (lf 3154255887)) (node (lf 1053937981793255562) (lf 8855256889685120040976) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 65426781003847) (lf 622656) (lf 65426781003847) (lf 65426781003847)) (node (lf 9298276040563618513108) (lf 90166329393188) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 954848893111279762) (lf 878297595049787416) (lf 8117513229723985657876) (lf 954848893111279762)) (node (lf 8929061901273685835922) (lf 1080947480969347096) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725987057693) (lf 1080983764853276736) (lf 68725987057693) (lf 68725987057693)) (node (lf 14020102025499227553884) (lf 105015306682418) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 14832345243) (lf 1597516) (lf 9003074055346641010738) (lf 14832345243)) (node (lf 532543) (lf 11274813480) (lf 532543) (lf 532543)) (node (lf 1990819) (lf 134153237332063) (lf 1990819) (lf 1990819)) (node (lf 3219847) (lf 134153237332038) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764917767) (lf 3293511) (lf 1062950674377408520) (lf 4764917767)) (node (lf 100616656707719) (lf 8264825971336519286800) (lf 100616656707719) (lf 100616656707719)) (node (lf 131956429406352) (lf 1080977167783411756) (lf 131956429406352) (lf 131956429406352)) (node (lf 16040943791) (lf 1099000914021089292) (lf 16040943791) (lf 16040943791))) (node (node (lf 9346855575561) (lf 3178869) (lf 1062926485121712140) (lf 9346855575561)) (node (lf 7449468971) (lf 8043735258429244735504) (lf 7449468971) (lf 7449468971)) (node (lf 1761433) (lf 119860592590926) (lf 1761433) (lf 1761433)) (node (lf 16712130743) (lf 1098983323445657636) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429642887) (lf 107212853313564) (lf 9002776810074652622884) (lf 14429642887)) (node (lf 135801968418983) (lf 10469343260) (lf 135801968418983) (lf 135801968418983)) (node (lf 1008927827197329564) (lf 1135023662652096588) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 16980549853) (lf 990896933730746424) (lf 16980549853) (lf 16980549853))) (node (node (lf 778267) (lf 963877534855512118) (lf 1098979471933636664) (lf 778267)) (node (lf 46734412128261) (lf 1080956277062369320) (lf 46734412128261) (lf 46734412128261)) (node (lf 134156258156708) (lf 101161445556232) (lf 134156258156708) (lf 134156258156708)) (node (lf 3424531) (lf 990907373118521426) (lf 3424531) (lf 3424531)))) (node (node (node (lf 2885902347) (lf 3162451) (lf 1099008059235991560) (lf 2885902347)) (node (lf 7046766631) (lf 9664036880) (lf 7046766631) (lf 7046766631)) (node (lf 120410819158163) (lf 1117015860944044076) (lf 120410819158163) (lf 120410819158163)) (node (lf 7852679251) (lf 81370236370964) (lf 7852679251) (lf 7852679251))) (node (node (lf 5570453523) (lf 3441021) (lf 738671707312914452) (lf 5570453523)) (node (lf 7583686701) (lf 8855139800492854706200) (lf 7583686701) (lf 7583686701)) (node (lf 67626072694811) (lf 954863182198341686) (lf 67626072694811) (lf 67626072694811)) (node (lf 16712130805) (lf 122606687420454) (lf 16712130805) (lf 16712130805))) (node (node (lf 828750302635278484) (lf 1080971124227833896) (lf 8707773020082839044132) (lf 828750302635278484)) (node (lf 66524279021593) (lf 954848888547278876) (lf 66524279021593) (lf 66524279021593)) (node (lf 1585337444088922204) (lf 8265105228598277226574) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2105535) (lf 122609103093828) (lf 2105535) (lf 2105535))) (node (node (lf 1826959) (lf 113260637044812) (lf 129749620686916) (lf 1826959)) (node (lf 43435877294091) (lf 95661806960684) (lf 43435877294091) (lf 43435877294091)) (node (lf 13282196222757368004648) (lf 12818645000) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3522847) (lf 1062972122370768988) (lf 3522847) (lf 3522847)))))))
set_option maxRecDepth 524288 in
private def p33867 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xce61198338867b08cc19e42c384620b0a20dc3d9083510761ec841c89130f6c244451d8aea147228cc5750a31145e2ba85168a3715d428d524787b2491a9a9c5db258d4c2e1ed930aa5ff08c497f42478bba091a956c233255949fe1e4927ea6a305c49a7c8b10fd323bc3f44cf588b633d2179c26704da17bc179534d837208029a5c04507cd4d260959347a5b60f9a9a2c5b10d814d0e4198895916e2252418c8ef10614d060318200a67f196c33c533d8d564cee1f3933990a62392888c0f51681442e8859110a66f12d409f53358fc62392999c6390c761702998c19b02894cbe3ca82ed04014cb606a80d100610f9e1e883e6a32f15ac3d58582a21b0c3c1888acc890f0f6c243510ba21644342509196a217126424a910aa6570f2c0669266a653169405c532789424c9624c91f2a647128424c91f4a643066c0648200a63f1e8c2b7910108c6226444d890711fa22b4448858303ae131298ec20b117206bc3fbc8490fed44060c5871708c6140a87fd10122da43fc249916e8b0f15ac2c3531b8cae19542e05319831a00c298bc8b111db23bc4764b378ad6082c29c8582960b2cdc98b8b0706e22c1298bc37d06ee2f2a59bc37f06ea0dec59b53159a6634e42318d3ea1d3108c21890e8a33b451c8fe84972449466e3bc87810ec52d061e8804502524b6c1f344878d36121a585cb4116154446888919d092e466a989cea31fe6125c7cf44878226121a988c7af25624c242e04bcf83ca07bc0bf481b907a206a5a0cb4106f20dbc5e74b4197c20dcc6824b3983da07ec0bf4b0b96722c2c1b68b40a61f0424244530d8aee15cc277530b8aea15dc24153098be217bc3ca432f84560cba983c21902fd440e1ed8109090d44069839101091e440a983c49d092e4602958c7af25614c161ed8486a607179c02c85ff00de4c0646487d391561f4a97fc61f012a0b0217ac3cb05e9092611685dd04914bf62e485fea5f7198432f85c087c70f441f150d1845201dc15a4817859e205a65dccbb21a2435421190f2a1a332ec868842121b1439e2e483e6a1a3109c65dd0e721c610b48684b35966a4bec65a837d19754bee1b7837719992cd659a8b2506e22c9a6bac04d0275359e6b38d750a4a35b297cc29704fa42a297bd05104fe41f297ac3c70d1a1a441d652f3885210948fd52f180824bb2977c22901060ad2972c22d25c94bb62e783e8902f10c42e7860707a208a403b8041056a205c1f448539156214a975c5dd0d811f8e45587e2a5d3012c12052e786fe1aaa972c04b04914b8e384817b07254b862ec875d0d814b7e3af92dd89661b0a96dc8550fcb20f43f252d9a0ea41ec24a9066a5af10b4217902a84cb1e1c3c1878104ca0da40fb82f691af23ec47e88d6a5ab1e7c1e645858ad61e9c2c252d3848a1eb43ca52d181060aca413c8f5104d4b3e967862b0c5a35c2967cc510c523202123c22d009a091a966c11309150d361e1834ca59700ec1f2806b0f9b1f3442652c980760f92963c04b01714b160458418a58715dc0ad8031031a0802960c56b0b0a06b495fc8af0fdf23f43f742458e361c642e040b9845a091205ac0b5002e02e2135c22f04d54af6045841aa577022c20e52b98e4211f428c52b78c26190295ac845116b22dc45a52b38e2e062c1ce4727878e1c9c958c6550f294abe2ba83c70e521e52956c69b02260cea955c68b0b821b6c36252898b464a2431b52a9894203d409552a78b9608ea952c5ed00c20fda951d23f254301b494fc8030f9b23dc3e6529d80b20594037529b844a200411d52998e3e1e5294bc1d1016d4a5644789070fcd4a4e148923ea5231ce42198636a51f1eec425528d8ec2190a945c28b058a48fa944c8cd11ea22ea943c739093e1ab2942c3a704014a0e1f292818c6e49f642788cf91ce233a40bd27d102d49fe374816106c9218e431927d91ea212a93dc1ab015108e602082290596175c11c52798d321ca419e5277893203dc09552758baa08f2939c20b03c6160c3fc8907115949c6095926f900e1f8646a87e0a4db052c36881730df61fae3f588b711e149ae25b813ea4d307a40f382f50f120d9a933c65b05e9051638e8518827f051400c813ea4cb499416982d12055499680e82d52095498e04480aea4bf0f6492f52618c0a109c31b525f8c3e025420d525d820a040c1004871845a0a6c120480d90e22032925c3cb05e52056119924a8f931f2440a485f9156217a42bc8f510c51eee3dd8856a4b70554100525990ae21c647a88c48fe71fcc46d8870918f23d440b488582ae08023e0c7c1110921662f383f48f7f1efc463482b8f8220aa414c7bf10b1203e40788f71051495e47b880e90d3176c8ff42ef87960bba3e2c7c510d1495647a880ca4a708b41244647821212ac0a1415f843602b40e9415b82b6057c01846438c8e169c321415982ba0564018525182a60544018524f8e3a064c28c524d906e241c47c46c9820e0cea361c6c90b521b0a85dc2d305a20b1485d518fa31e0b54852505ba18e039482d524b820e1a4419d5249a492471c21291d0a49310a421791c2a48f063c0c9841ca48b49148ea84312385491621584252395490e24d848f23ad49061a8838ca47f089411c523d845e16c4199826ea477283c2318a0aa4731dfc3be923780c6019410052358092050a919c2170799) (ReplayFast.packedGroup 6 0x1c4c9bc4b958a7614f42918b94a80f113c92f4b8f8a7614f429a8b8ea80b1e8c666c2111999500e00a801f016d4eae1e38191040148f691e93aaa7b3053c9ec540181124ffe30a82bea7fb1a4436253fb829e1b5c0f1883306994fe606a826305e94b462b5814b25a2161a9fbc05704ad4f6e33193daa7eb0bbc9f9c1f706d14fc619c85a925c94fbe30e82c0a7db117c99380d90cc64bfc22452b184164ac29f5c7110e7d240e48181b4a4f31e0493c8364a7d311049f3c87911654f960838336a7c74d5c9f0d2f30e794c463ce9310a7bf4cb417a53dd87b60f6428b53db81b20bd29ecc6d706994f5e3fc887ca79f1de43bd93cea7ab05ec09f53d38fee1cf29e8c7bf11754f3612c82f105de1e249e653cf84b20bd49e6c1f706cd4c9e06c9326a7970f949e4c0a7278f1f7442a53c58bfe4f0e3df884ca783092c15253bfa5e64d5a9dec5a70b6e1b129ddc5dd04854ee62ed9252835b047c0d653b7913622ba9dac7f510894ece9c583e6a763223c4568586a58702b496153af831a063c01853ad8d1e440a9d5c35d067521d644d8874a75302a431b87dd11a54e9e43984408dc31b843ca53a587f64e8e32984408d2b1a543ca53a1809a494a9cfc5ff273b1efc401539b809a05fa1cfc1830e260e7a9ccc615057922162bb8884a72f23544205395826604bc018539390f623029a7c8bf1126131a67ac8b50afd33362c3934f02e5308e12582a0956b2ad467a8c23062a33329c8c2ef05ea197c1604ab5956a308c1898ccca71f1fbc4578580a71b08ec9c5c80b10a94e2610e9381270f07dc0bf53858e2e0fec28253838e5214729c0c21d01d91b560aa83648c97209c3ff832f0daa192c45e537f80320cea19ac049016106563918195066a0eb29bec3171569240e3f887e902e11fde3fb8902a6f705541b353798f3a14ec3179310a6ef176c12153758326146a9b9c19d0e52146a9b8c84526df22d42c3536d819a492a9b5c6bd0ec54da6066932ea6cf4ad49ab5365830606c29adc7ab26b54d8e04580b6a6c306c495fd2bf26ad4d7e38e851aa6bb1ee4425535b86f221229acc1850e22118c281532f8cb6492a993c66324954c863e08850a63f052c2625311a6ae1cfc979c8d5115d4bc642987faa5db052c0b852d5917a22b2968c7c711594b2e3e187faa593078c46052c18ba64cf2958c79d0a7e4d5a931d263015e034417752a98cb60bc2953c1130d360cf2948c22f26214a2e2e9929aa50f0f2c99752738ad649ca941c3d125050bce11782f2a4eb1b4498f526984164b02919c3d12595160e3d18582a21b173494351018b9a4a42873c30d22192c2e24f9326921b15d4990490b8ada4402484c42b25e5241e21892f0920b00ec87348fd8e364ac247dcb05161523de1df92d491eb0f4497648ef87a24b22473c60d25a1238e0f5926890b30f4c42c48db808649d245bc225254d22ae02292a89143172c94542b584520ad2159c2290565104e1ea841287e30f4c1f843f787a60fda1a7c3c3069d095e113825684a7089c1294255844e0952207c3d5081d0d2e1e1834a86930f0c1a442e5878a0b9211dc225047508de1128236856308a4158423d844a08f2198c22b066121261df9232879b0efc1e643e587a20f921f0c3d107c10fa61e883e888eb0f5c23a43f387a60fca1fac3d307e911c61eb847088f30f5c23c447387ae11ca282c56d0a0911062b884408ff321243fc48479092211a41dc849107520d6424883483c722dc0f147f5916e1fd243dc8b710f520f645b88a0802720f4009480b907a202a3eec83d0fb91f5641e87d48f8722ac3e147db91561f6a443c8ab110d236646d88d890f3236c43c410191de0402446c8ef1119224e477889291ab23f447d489b91fa226a437c8fd10dd20e647e8838917b241c45e47c7920e1f1a44cc9071131223e483888e90e7241c4394837920e20da417c907105d230e46a88e29153235445448a791ce229a432c8e710c9209647388248fb3239c3ec482391ee208a3ffc8f50ffd1ee647a87b890ff23d443f477592121dd2460c90d0ee922fe4858774917b24143ba45a3917e168a45dc8bd0b451ffe45d85a28ffb230c2d147fb9182168a0f1c7fd03c51fe63ff81e28fbf1fec0f147c78ff2078a080c7df0201004e3e380128f871f0c00947bd8f7a004a3dcc7b900250e6e1e0839a873b0f041ce439f87820e7a281c56d0a05130e2b784c2898b15bc26244c78ade131a21fc571087d110e2b88442881b0f54206441187aa1042205c3d5081511de1eb8476a6af15ac2c1457f8ad615fa2c0c56b0b014cc62ba9330a32f085c8cb41458aea0512987c3db261d4ba611692e8a6ab08542c252ef8c1a4bba962c3d925894b3634d92cca5770f6495d5279846649e2959c3c125654af61ec92bca54b0f4c95252b98aea4ae2933c3cb24cd493e2ab924e90e3013443842f187960bc217bc3cb05ed09061168240848708b412144498af2112215dc23105750afe11882be857b08c415e45158aea145220fc3d9083d10661ec8418882f0f6420b46c984661b221b1c3c906c50d9e1e4836686d30f241b4448387b6120a1d6c3c7075909b6117826c84d308bc134426f845e09ba160c23105810cde1198336867708cc19d448b87b6122a242c3db0909099e1178266899f15dc267436587920d9219fc233067d)) (q (ReplayFast.packedGroup 6 0x10c42468df9298e370245dcfad008e0f449d6822b11761ff4414880b10b209c445b485987920f2c133826900a2007c2d78de91bde106c21c88589f5b0b4c7d653ad8bce37a27d6c423008e08f46dfc80910a60f9267dcdcd0d0708ac1e383c907961a0c138829104ce09a475b8ebd1dbe3b64028801f0b5e16c42f083d100760b0c754860706563b0c20d843910b21eec414884b117623bc34494c91d8d0cae30383d104560f1c1e4842301060f9442587ff0f720cb41958cfa8d0736fc3418f751d7a3ee47d0c0471f5a3e8421194b507c93eb602394b71e260b3491f8809100a200c3e98853119e1efc1f388ef085a3eb4337848d296e3c4c30381f907921e341e585fd0c0218cc2f086ed0e5609bc028806f02ca1624277855d0a0e133a341c3bd275a3adc6d68ed9295e1a0c76154af8076179c02c83d30456108c30283e51096215442687bb0ffe1f54a574683807636b42f3805907a608ac1de94b71d52181ca5888c90ff617f42ff867b0d121a1c34187a10cd23b1c460889529920f9442588550f761f541fb942500dd53261e483cb085a10c47668e17095a531e283808b0912107401085af04dd52c6a5b8ea90c0e00ec2f3805907a608ac42f87d310a621641fb806f07ce23bc21c84bd02ca123421694911d9a141c2c48ec709de1a2437687ff118a51629d6c5e700b20f4c11587870f2207f41de81f300724eb46d98f95116e52c4400880910063c343dd87d30f7e52dc1fb806d0bfa11247bd84bd01ba199c30287ff08be19ec34484e30b123e0428d8482a98b00e4a5a53ad8072179c02c83d3275a241442a884d0faa202c3df94c380da48fc18b85fca75b00e49d694c1916e52fe2f394bd900652ee3df944ea75b123401c85e700b252e43dd83f7097a22dc40488030fa61efc03785ff02ca1bb427785891ff612742478e9b275a3fa2a5cc039100222daa5bc3c70796187c04a82c2a89f19bc2fe4dbf878e0ef41e58f9b1f7e36fc76f901507a2011ca588f27296a23bc21884231cb63f64045944ea96b2154a59c80b116d52c62f380590456181c166923f1002202440187bb0ffe1f4ca57c7bf10b20fdc34486870d0601bc2fe85ff0c9a50943d094ad912a2302a55c039116d52a62f383d30f761ffc42c860d0c0e10e420d8fd2a94f4e742fe54a58c0e1ffa94dc7b92535528e2d8833ea73f172c9cf88b6a9434a7c037549fa53e48faa4eced305363d92a4dc8290f79526615d8f06a92f0af4783545f81ea517aa4ac7c31011524e021816d28bd52461e483cb082e1064a47c5af291b007c137548b8c264aeaa44c5e707e1521e28392baa90b12841f3548387920f2c64b8377164552061e383c902261a6c19f547f8c2618f2a3ec8cf0c6551961e383cb28c951d60b69302a5cf0f24618cc4706de30c2780c3c707964e6277ec68101ea3bf4197882d104e1f8c46f92e702513bf61b9837502524cd43554ea58b8a387633786349ba7072c1d844e1a8ea51f42708ea528fe374c3c383c70efe4b941d885dd03a21d8a6e9d47d1c3a3c043c881fd0efe07ac6e980ed1dfa19e4072866f156551fe1e383b2a8fb0f1c1d984e128ce3a92a3dc6910671519ea3c83c703d607cc3b09466a8f3176c9725475a8ea51de1e383b0a8eb51d41e384e11d4a01343c3877f24a6176c0e78763076551d62708ea528e70134124547180ee02a2a37c5cf250551b622792bca8d316242b3544f8c3e0b0a779c3c902f63bb6384838c89c3513c27082711dfa3bb402388b71012200c3e987bf1dda138413883c928d20e340b28dd300de0164779546b8eb61b0aa34cefd09c209c437694591de5519e0e983b0a8cb022415d546386521ffaa30c1ab0255517e094926f116d51762f3805907ed516e094926f047551662f392fca8af04240a0544f846a0a7c270544d8e56067c1da4ee98b52006405c4c89a8960e2a270c4e107920f2c65a8bbd06023222733c6810d552f0e3ae83b289c30f24774838902ca0daca278ea5289a1bb40bd84e11cce3bf46e980430b960a449818bc30dae053ca149343a686131aa2ac68f261d3ba6774945109da5132a28d45106da0dcc593545196060dbc5df544fa89a07e40f59451048e399c6e98709289e3ba2a28d44d07925144a29c4ed07115146a26877f0f1a1c32a27c17f02da2c0c1b68b26a89b0f2455a838b1dd20dc41ba8bbea8971dfc1e4878d0e1a05ec1c454498bba02e241fc82f107d511e118822f05e151163d986788d2b1a6434a473f8e261cfaa21c09b040e06c235ec6b50d7a4beaa20c25d0b8150fe06393a2a87b1de43c48678a8771b440a584c6a7d3085406093e90b0d50e601c828d0baa50de0379435a53e08eaa19c14b0f460844a18c1710fd222c42c3542f833a1ca428c53e38f3a4f8aa16c0c9019600c2a15c1830e260e7291cc77b24720bd2a14c6d7029e0d3aa13c53f036150960a586d10989508e2eb83e6a5e74bcc3a05421a8420a5c1449166a8434174145903e906b161ca0e88351171505604480b6a59f50549678c7ca83f082c0c2852726c150161bb9404a83b0ddc0a4941b8da60d3aa0cc2d505a64282a0bd18b05a243daa0ad2cf1b4218bc6b6434990620d22a09c161099d50463889310a81f1b4437b4c2b8292052c615540582925012a06ccbb121247ac2189218a81704440868200a813) (ReplayFast.packedGroup 6 0xf2c2d285dd0bb609a41378271053608fc010870d1e3e2cd40bf81430c023dac2188f3fa02a3cfc7dc4f6b9c6e396c79fc6f328b13c7e7b58f530bce513a300c1f903d60f2459a817f039a180480a849b1ff51806216866f20061bcc3004dffa8a60f241e58f8f1bfe00ec78f90091e7e1f54a4b88550b4a17741f383e504d2403c24d84a1092a10c411f8ff51d2a3f8c72781d10c8d3cfe7d98dff00b200ec3bf83c90f1a0f2ca4885a50bba09a4138829b00de1c340b28f3ea9233ecc6ff8059007608d4a478271293a01bc0b693a11d293c7ea348f1f0bb65242a51c5af0c89525ea348f1f2923523c14d8235293a494c6ff81f903fa07ac026804b1d2a05fc72780ed02da0b1c0728a54a91f0f241e58267002a02e2a34c3c707920f2c15e948f0575514ea298f8f0b9e40242e98627201d514e2e285c91da73e547698f011e1a07f40f594791c6203b41638a7e9da7378c07294791c610cae1958ed30b96172475b4ed39f1e175c769432b86561382a28cb9b060e2e8aa25c5af0c7950de3ae8fd38bb21afc7d3c5b70c793d960a5940f0fd71fac0b84def8cce17f26e6c613257936b62ec875b0d7d1896283848286570cac3128eb71b5a37bc276832b0c4a3adc6d68def0e1218947698eb10792373414c82a71e6751445de4def879237bc59a838d1d6137be2ec8eb729923ab40b28def1cc23af625b875d0d8537be07a8b41091a125c362868f1d8d36b676994c91d5a0f2476f8dad156a1bcc758838d02ca05ec8888e609b5b53247568edf0d0208ac769877f07921e34376870d1b5a512c1c494371cc136b675e8dcd00b200ec2f383d104e2516446288c90f761ffc3e9885307ea180c03683e508720ff40728ec3257a385a312c77f07921e341e58def0c4a3ecc7ba8fbf07a2011c6d686ed0e1a37a4148823b1012200c42987bf120a4bf42468495094217847d38e7d04de04240bd8015028136b6a648f3307922ad43798f53071a05ec0b291111cf918961e483cb1b5a3f4c80786251e7e0594a29827104ce0e2c0288dff28723d92a29c047047620243e981651fd237fa79fc3c9166a0e347b246259fa6403ca648f3f0d02011c3bf878d0dda1c346ff80590c4a09c411d8809100e1f4c42988c300da0f9c35480e5091a126c250872b1c9e3fd474a81cd28d1189680783c90c4a0e2474a943782ca444625091109fa70f247e994370dda2164138945290b3011c42c823aa86f011c1e4838d07160594138823b10121f4c42983e71fd2382c250817b1b8d3fa602c806e9fa7179c02383d30efe0f243c6870d156a3eb402c82910476200440487bb0fa6214c1fb806f120a12f40b2848d166a13bc7b8858909363d7a7d6ce0b0de637726d6cf8f1b5a378a7d0c70d1c0b1bcc55a4df9808605b414694369bdf189c1954dd981ca01b26d6c5e707920a4401c80590476202440187d30f7e01bc2ff81650dda2cd41c68f4c99f718f4644c5b70d8122ee347810909624c12341c01500420502313c3c7178518961e48c8886570cac7ba8f8f1d6e3e542f38de3052200e4a5e823a86571a0c313868119f60cac75e8fb90c4a0a447d046259f723eb445d8def0c0e52dc789432b99f60cac76c86251c09216640187bf28b1189602385e70d0208ac1e88059052252e4a6287bb0ffe0f9c1f283f50936125421c83fd1ff63fa47e9850729210cae67d85e70d0208ac1e883c707920f2c3128dcd00b200ec6d6827104ce09a400f85af05863aa4303832b0ff63b0c42f8859083536b66d685e704560f441de94af1d8652dc754860729621fea312c681078e0f241e5862504e20a4413382691176007c2d7860705863752313c6830c4e3b4c79f8047290237e47f182712945189e1e88dd91d7a3ccc7dc8225008e52046fc8fa704e219fc24a823b1002202440388531186241447a86ad275a189c3ff4dd99bb252046fc8271292e3b647f4804729471254a4cd3b30475525e6fc82712902179c1e883c707920f2c3128ec70cfe1254a4b826f0b5e16c419f8027020e0b0c7308ea9008a08a430392f107cd525e1e883c707920f2c028801f00420cfc6e685b7120a0b0c4258ea9045252a26fcc3c707920f2c13382690042528a312c047044a179c1e8823b2516202440188530f7e0f9c1f294590bfa1a8431287fe8d071a0ca4b8df89e8701640b6806e9e0f125c9d94dd987920f2c7968f331d5a3d0c0238dd904ce09c478388b6a92f0f1c1e483cb296a531ca648ead1e86011ca4c85af1bb2099c1388f07247e0b34a4b4f0784e252fa6ecd4990b5e011c1e383cb003e0b0c6ec8f07052252fc166923ea933011c1e383c9079609a41378271003e52fc91f82cd293153261e383c907960ce419b85b1004209baa63c3c707923e6ca3d8f2ca96b0f1c1e48f3328f63efa6fcc3c70792403ca3d8f3e9be7214c1f346838d063e3c67dcdff1f660164769804720120f241e5828905a648fc40088090f761f4c429806d11de0374072842d0846393c7fa8fcd011633ec137801503a202c267dc5af0bc24af442cc43907e9029e03b80a68d071a0c67d8de31c0a3eb46f794b710b2181c6ea48599f5a37bc45d867b0d12011c1e483cb296a09c4133826910b2007c2d78df30f761074425850707ca10b46fc54b5a96e011c1e483cb1baa37cc166923f1012214c1f283e7085a))) (q (q (ReplayFast.packedGroup 6 0x20043ff86030c1a521c7414e7384ce17a413c85d7008e126c2478ea11d121a3c74d8e73068608ec40092551d853a6e2eb80470e121b0c970872b1d360b34303842d25053b1e13382790bae011c1e480f5093a128411d8801101249543f19477033e0744091900302ca3bb413385e91ebe0d0c761c2dd04a539a6a328e69093a128478d8e611e4d3ac61e38809100e1f8c461812b289a1ab2756c3cb1986324417d8c18855b0cbc1988343072e06c49da88f6849f0ab42eb804707a2089c126824f2535393e07f8e4e9d53175c023823c9cc30f1c0e8875f0769393e344847684a3099c11383c70796094412787fd0f72180c03982c29c2f0c2c12a48e58e121b1241ec7090d850b8e42388f285c3099c1de82e105c64b22323c3371d5a3adc41e86471d61234625a93d48c8f385c1e386471ba63982323ce170c8e03d476188e511a23b7c3408e4e91a323441e3946507663aa4395875f0eba3b3476c842d0b9e181c16486369d8701141e387e310a63b0c76f83b30ebe1d747668ed9085a23d2761c3c71156067c1d84e4f8ba601141e386ad0e560edc720c19f269137ce99d86ac80b7089c03d805b0025191e3238497092a39847798ede8c8f3b1c1e386471d9a07441d84647893a398402486469a2f169c2db86be8c8f072c3234ca989e611da41ecead04ce0d0c1b5826704960f2414e827b177920b6129859b065d0e766f9882c866f0e7441e83371c2d1e4e42883e6866f52041e383c907960cdc9f28339004e16dc34882c31d520ecc7638eb71cc2125c3c383c70f261dfc1e583b103a2493c76684bb0ec6522c76184f31a2e32a41558c66907b0f1c1e48fad067216a441e92e51cb520f61e383c9067216a47b5883d25ca384241ec3c707920cdc19c85a90b6e0f2c01382c30cf6390441e8e4f25ca38c2727c4a125ca0f4413382271c42181c6e08e4f120a17a49784e419c8239541e383c927e139067b58e0b878e519c1d94da782da2d0241ec39d107a174c2e68eb71c6251e47ca483d873a3dc42e78fad1dbe396ca3c9014873b0c9c1ce85d70baa531a1cece0b1f7e0e747d68e5a873b3dd47b58f071c163efc70894811c82125c07b8da7008e19fc7c0823b107a202440387e3118604a409586ab040a0e727dfc3c707920cdc7dcc019004e02ca7d9c0471f0208ea67cc01f016520de00c802701610e7634f9481064e0f1c1e4837706fa33e467f81830976147c0d887ed106e0e74a15867d0d59382e7ba8f6b1e0e3e040238e951c161284a4c4e0b9f5a0374a4082671fde382c24b8fb2907b20f411d4fb380ae37527d6c3c7079251ea7c0c27304cd3dd67838f8e907b19fc24c80f707ae099c11383bd10022024403887f0fc6230c23a847724ee04a435586ad0da2052c3888533030a08143cc86fb24da23c402b883d03c61ee403e85049ee30c9ca634f6b878e0f249f24f07878e0f249f28f069eb31bcc3554f079eb252041e383c91e0e3a247b5849528f63a827b5c047078e0f241e583370672009c2db82c31cd20f9c42a880b11413c1e7ac804704ce09e445b880910a65214023826704f222dca4083c707923c1ca3d8fee9eb352047c083d71c62099c2f48279064e089c1e383c907960cdc9f28339298e03bc0138e770cf616dc0218499058622dc786880110fe1ffc23b86070c1a13c47ca948b1ef53d4e16e8f0c9e7f181c8804f1f89e61042789c0a90a664982784c2fd0626328a769c5e70bf939f634793049c6f0dbc5404dbf9b7e08ea6ffc1cb016d378e3e683e69bb3011c9d9923e9bab00ec1f387cd00d9138602394988657073c0a1426789c2099c1954dc789524c12300c85f0ff50abe14c803b10aa21343ea87bf00de0ddc97e426981ca2aca133cdff28a651a41338271053609a47a68f751bc6016415788c90fa61804019804d00de05b473b46019e1a3d343c8877f0f1a09247cd870d0de6494c2ed8f950cf219bc1648c82855f3dd42f3827128a617f43378ed284d3099c14d827107920f2c15786010076371c6ea8f5304d2016403680dd0166007c13785a524a537561578267053618046e3803b04e20f241e58dd91baa01bc038805101ca09bc71b85a525c937563bf83c90f1a37526ecc77f0f1a01647f4806d1bb209243864dd982ca0f246ec92e71bd30ddc1be8c269bb30f2c18982fd290632926eac16504921c3459a4dc78076099c14d8271009a012c1348dc701ca38447a18e369b8f01b4038805902da39f2134cf531c5601646ec426787920f2c133801504d1180630085dd24a651a46ea81fd03d60f2c0258dc101da0b1c541ca7f17fa0c1c60946018efe1e343868fad156909a61e483cb265209a2157c7d511960abc019803b008a4eb46e388711bba09247d6829525f90abe3ea88cb10aa51a41f383e50c02523c138829b055e2a0c7a98f1f0bce17f433386430c821d6c3098f5f08423d62541c7d51196523c14d81f903d60f2454186ed24a64e6c59a4a83a91e09c41e483cb25fa1784350c26f002a494a157c7d510aa0f941f3877f0f1a1c3497288cb07a20f1c0fe81eb079603b46f48f711bba3d4c7848e2b0bce516411482c701ca1a845418a7d055e1ff26f4c1fd03d603b47b58431084a3cfc7d98fbf1bd23c4c37982c701ca2a4a7d9c5e728b217f43798667256e3f62300c48d03f21dfc0f583c90f1a) (ReplayFast.packedGroup 6 0x12347c98817072a0ed296dcf751d323ac493688d30f0a1df47f1526d9eea3a642b98575039e4b6c2af872b091a49b296dc5730aea158a469c8d31dad0316395900d033e03149d452998ae615d42ae48d39d62403446984311f25234e01f8b491eea3a64758900d05ae174495b8f2100ee181c94c819f026a073c0548ff90fba1f6c46988090c6e440491f872b20261b0c3848f69051a380a94cc03f1d62403416b85d1256e3c8403b860725321f5c3ee87db118e234c40482b30c6a0c1491f52b78aea15e404a861f083d4a6601f8eb1201a0b5c0538f9307ae15cc2ba9299091a123c24a8ff920264a6e3af8560a53301dc303803f05ae1744483884b10aa231c40582b3060648fa7bacf7524c33ac48064f75a4c23e4c01e80f707ae125c7ba8906a4c315cc2ba819f03563fe4930901325031d7c2b1526183563fe40cf849924c249b67cd8f92a4c315cc2ba92578e56158a886c4c1097e10f421d92c89f673c7c7f34b498aea3ecc2b98b490e56158c0cf855d091a12d425384b31d323e4c7f39013008a174c07b934702492d4e1d08f2096932d2459480c5a01a03147c94b4d83a2394a062cf6b08463f42061c0c3018a1ee25a4c5750af23ac47e8910d16a62d341fd8b48a21b1d847d950d19d8e51e40e950158bba4b92807c3a1076540269628fd0a00715dc2ba8ec29feb0e841d84fef9d8e3f8ea3987629fb310bc1f44fbfa66a1ab27d9cff90ae615d45988b2f0a462ca27d6cf6b1fa13e6e2ba8579258a105c92f8eb11ca6180c790900d059e3edc1e985cf1ed64a044834f878aea15cc7c0c1cf0abd3dd696d81249ee31e3c3be86789ed715d42bc92c51d62394c218900c9ebf105c7e84f538942125c8098ed91fcd1f3e3ec87ce9e9b16dc3224f4985ba095279cc10909153a3e7478e529c5315dc2ba80ef01ee03d47228e290d36122a793c75b0ab93c7e2bb85751d993c6e0838d749e0f123425084971cbe391476cc68f26153b3608484849d870f6c9664e8f9d1e09c49bb828b1c353a560e785609d1f3b342e48f071d863ac44258855109a3a3c92a88270fca1f5440587bf1c9a3a5476c8f1a9e0f3b342e483e5109621544269255104e1f943ea880b0f7e3a547838f1b9c2a3c6c7178f1f0476386a78fc5db04860a6c6e28e1f0bd2015c70bc5fd1c2e01b278dc6ed0de6397c3ae92e10d8619ec3478691091a391471480f7065e0ddc0944f079d9a17241f2885510163b1c70d923f1b8a38ec776c84d0f7e21543ea85e700b217f476fc31700d93b6625a8e9a9d9b011c0228e1b1c2a3b1e2ed93a09d873ac47478e4d1d36123425a83e7008a3852758c5750af23ab630984169d3715cc2ba87610ab93a56a2c8e3a9d1f10842178e3e9d131e743a046878d0e1c4c198429f845e08b414f4e838ad614dc3528583262e1bda73bc7af253139ce1c083669cdb4f0c2fe4dc7a816371a730c297289d396e03082549c5701e42148f1e9c4b0b2c82b4e218b3a11da6d9c4610a3e36ca708c3a10581370638e85149b67145427984291aad32f630a8644991718543204bc38c26106a4d5c61f083926960b284ee905b05f40bb8200904b15740c98566901f15742b387ed832614723dec5e900ae0952325c3a106790d1603c86050689191e2f3805907e9189e30382cf21a117ae1a8826c877b17a49fb43998bce17fa1a3d2570f790d16215840e86870d4419d43378fca04a2191c43107c90b8e374941285c30124156c14304af009c05b424fa6420fa2126c24f049a191c12b85d71f65095e2eb8047091a4eca129c7a5079a0b8c37b424f849a1234323833704ce0f1c1e48f2d1c6239dc02180f504a60d0c1a283471e9a51947868257049e3e54166823d10121f8c0958129033e05941568f9b076a1ae41c642ad80860cdc79680f51c62519478682cd047a20243f1812b025208144028825100e230c40088270c0e36cc1338227077a0f2c34083310d5a44341cb83990e660ab40d882e113561fb4139864b0645093e07a82670c4e3e6c3408273049d095e1e385d50ba23e6c5e18f9484a7099c139804301ea099c65e8252849b191c19b8267049a3cb47188e7728ca010c07a8f0d04ae3e0416e825286531754340823b065e209c40042538652200411d85970b260cbc407825286534954413882c84af191c12b8e3128ca3c3419b8f2d008636cc1338227078e0ef41e483cb06860d1c7a68dc11c223e6c38489a519163234361838b156a0e64194875d04e21e947ca86f70ba2181c474823b117a20042f587fe9c23127c7c381d128ed37061338e31197b51947a942579c62095c1e58c9084af5194128cf0d05ba099a127c0430baa3ac411d424d8c8e0cdc13380470bae39847128e1101ea093412b8e2a849b093424e84a11c92396c3af883c849b0cdc712824f1c4203d42eb804707a2099c1e383c9079632dc65e8c910652093411d880110160942127c0f51b82099c1e383c9079632dc65e824f1921370607a85d7008e12742508e491cb637047158e698e124b7a6e0c26704af0d0c13a823b10024954413832f0b36095c02b8dc09cc33ab47348e6d093a128479c8e611e9139a67568e691ce63a0c24e8e949d073ab47348e731d2a3fd42508e61201d39ce13382790bd23b1c7398e8f1d0639847504e838bae011c1e88267044e1a0424a823b1d12)) (q (ReplayFast.packedGroup 6 0x15d42bc9009066e01742598ff902de12a47f385770aea13cc6b0416f9f2610847d641698f9e01b202ec05d1f2501f63af855c80bb0cdc76c8fe70ae615d402e8f53091e3a647fc875f1d29017619b807d00ba01140238e9928e63b5a03ec3370b86173c806875d1e9a1b1a03ac75d0d8d017619b8ed91fce03140b285730aee0f9c42a880b09de1c247b4805d01de03dc07f8e991e821a4419e8141009201347298e031dae4ecc11c8b5280bb0f9c4258b4d1f6e0cdc2bb8ed91fce0f5c2ba857900ba35e45188d8701860fb43dc807500f902f695b8fd080fb15d42bb8d87018a052c2bc8d79042236f42b487f910fa4b443b3844107fe355a03ac5750af201d404090091ca501761f3884b1f6e0cdc76c8fe70ae615d402e807d09ea13f47fc8fd11f361cac2ae407d818a2d3410883370ae615dc0b284ef0e123da476c8fe71b7a15a403e84f3087a16044568e0302d21f1a03ec3371db23f9c7e892b71e4208a403e857719c101f61eb846b0c95017606283370ae615dc0b284ef0e123da402e8e9902da380a03dc7a70f3a18c202ec3371db23f9c2bc85771aee11ac062814b14420f9c4258b4d1f6e08441eb8dbd0ad215d408b807b00ba01641f7816f0ffe1f9c30187c709fa3d7a03dc117018a15e42bb8d77029628841f3884b169a084419b857302ca13bc3848ed91fce0f5c6de85690f72062405e816f0fce1f1c03e807b27aa3f4205ec5790aee35dc06282111ed20cdc6de93b31baa02f496887ab1a492d362b98ce48c9715d42bc83ed07d61ee43ff8073080a180c20f8fd0866f15cc2bb857520260cdc7c98f6b0ba63f4421084251ff2394c3258b4d0abe15740cf81cd0e563a640228e411fce0f6c966930b1e8219ec9364e418cfe3efc93b464b9f260cdc7b58fd108423fe480985d30ae615d42468e030076192c74c84a71fce19fc07b93e50d5a1cac7208562a7cb3e4c7019013007612342e9933a8c973e4c19b8f6b1fa2108425a8ff8866f3e4c8098337091a2d3219bc3370076380a19bd0130ba60fa442888c30c9619fc19b86aaa7ab4adc790534984224d5c45888ad0fd222643e381730a0a01f406f80a4866f0314809864b066e045c23081650dda4c349a484baa7374c5c37d53498ae619fc2e983e910a2230c42a87e524c315d493b86ad1077067c92b4337a026192c33f83370ba60fa442888c3018a059474c92610dda1ab441d8b491ff14986809864b0cfe0cdc2e983e910a2230c353883b1d321cac7fc85730aea12d42ae483b89e61ce49308fd08c970cdc80985d307d22144461884b104e21540628dbd0aee15a42ba8fe707b64b347a0805b1f663a6202dc6810fca174c1e888ab01ea1ab43558205030a1a1c198832f0a66140c0a4889d114620c441d87f9283a016c1cf4337a026174c1f48851118621543f2884b104e0f440628dbd0aee15d419b8fe707b64b347a0822b0d02192c7fc8fb31d3222ac07a86ab040a068c19793350a7e1ab299ac5730aee15a42ba85791b2236040a794250186224c3ef464ba026214446188550fca174c325872b094e15dc2ba83db259a3d042b98f1f0ac23a640cf88aa8c97404c2bb857507b64b347a086810d590cde80985d307d22144461884b10fe03140b2867f08e211dc07b8e99066e3fe499a864b0d4e1bb45a45335818a05943be878b06d61c345a4c4b52619192e7fc8e99018a15cc2ba83b5096a36221dac14b04221e749a89356866f404c2e983e910a2230c33f8337201a174c1f4884b10fe19fc23b80f71d3211c442888c310aa202c06285730aea1aac7638ed719da08ec1bf9432866f174c39c86ac818b0ed47e893350c0a3e4c21180c51ff24d247f384f3091e2d2419b90130cfe11dc00680050822218c47a4337866e192c76b4b498846181444187c110ca2144208800311e90cde2ee83371d323e4c0628ff926923f9c24783b51fa213cc99a84231692380c01d84b72735192e19b8e991f2603147fc93491fce123c1da8fd109e64cd42118605008e23d4425885710fe104472780831e823c8434881070c950cde7c980c51ff24d247f3848f076a3f4499a8423008a03dc19b5349818a3fe499a83b51fa23e4c21185770aea0f6c9668f411f663a64022849d01ea0cde19b88f49f6712ac78f40c5a69203125a6c4a1092a3ecc74c40c58ae615d42af8b4d0aea15cc2af855d266a3e4c2e783b51fa21814311807900820b5406253b58ae615d40e8855ea76709c414682471dad4eb62d294a2a66b4d2499a53a999aa2dac2938cd2a66b15dc2ba93a91fce0f6c9668f1f090a4c2c76c8f411d3203bc33d901324da3fe424f8f930ba62d02936c5730aea49b42ae855f1f261cac0cf85d30d5a4cd445553a9a01a4ea474d8ff8a7534eb480983b51fa213cc24893a8a75b403479393ad1ff13c9e2b985751e4d4eb61da8fd109e64ea42478f92a7530ed47e885751aae10847c9539b9db23f9c1f1884b09da21fc9fe8e4f1e814d262738b48a5331d6c2599298a6531d6c2b9857509721572973c42507d14b6e3958e94a4db12847c94f7585a23b5a1dac3b511a63f9a79fc2cf1e7d234e2bb85750af2106420b80270b6e122a19bc33710a90ed62ba8579076a4b1472943b5a56e3c845a48f751d323ac480688d3059e49b47fc92db076a51cc8098739092231ba1dacf21026a) (q (ReplayFast.packedGroup 6 0x17241e88fb30ad201e40718db91fe6015424d89051096215442687bb10ae1f543df8411081e13dc14b8fab0bce016421d80df07ed038e2178041091e38ac43183e880ab3ecc6fb400d8312031400880131f6616640068fc71fe601e430286090c163fb46fb8fb301ca015206fc5ff00de1bbc37894ad28490156217849b01be01042e483e910aa1f74071884d0f7e36e42b480a5034a3b1c76582910f8a375437786f100aa4b2206fc5c900a6037c6ea829105320a147658f5d10e23be2006c59d0b3206240628011085e010400985c90ad2123c1f4884b10aa21fc3ee872f1b6e3f746f8846d1c9e11c423b800d001203e407e82390ca205a477b80e3055e037c6ea829105323b144388f5a855f4f5c22040e3885e01040d480e3014905a64259255085e010414283bd04aa05a415780c727f511b621780410b92123c1f4884b0f7611b43238fa488db1c546db842f0082172424783e91096167c1e88569144228c423680c3140528c62b985771ac5280e3288db70ae615a46ac84e51ade1bbc3788a03118128863288715085e01042e4848f07d22144461859d0a4a1a9c37786f1117a23044568a0303b2161a501c87b088122de23683ed0f71219e14888b68f8b172414885fe8e6b15cc2ba8d6528662d0a397c0c50312004421784f30aea334a008cfb300263dfc7cf8f850b8e19fc248872f11c2004430287351f323b1c75d401189e60f5471588670f8a1f043fd801108ed23862f38f788e6b36c400986ef0de200fc248867f1bce0a4439a94b311111cd630485690c16230444a88b509e610a403c85730aea15e423884770012053407e84c702d2161c8868d8082d306a4071816901491cbe7cf8fb31f0a124433f80130b8e36c42b48a031d76089439785990d5623843df828b0bfd1cbe24884f30cfe171c1ea8e2b10ce1f1446187c10ff61a9c23884770bc617942f3872f0e6a05349a74a0380f210a42e3849109e619fc1ea8db10ad228842388477002205345018e2b10ce1f1446187fb0d4e178c2f285e70e5e1cd49a74a21910621942088a038c0a3b1c7cc44f989f213dc964487d8aee15d479c44f59f663f820c4c0c50312004c27a848d1bfa0a5c00980c5200e171c0b78fcb1f1610941f4884d0f7e37f47d880590ecf15cc2bc8dd50bfa192e06e866708bd06260c484f580823e2a0c4d0071e3e3f8400985c71f9601e427a81891f16125421285770aea15e46aa8d571a9a0fa423684030ece212a27ac07907aa401c0098fff08563c7c7f085c70aee15d47c58dfd092a23bc6aa8d57140621f44254189844a3b1c768416f8bce3ec2062c013018a192c0c4816f09ea3e2a43ec46d0f723ec402c8dfc8ecf215c1ea8767081d13d621280410026172476c8fe100f20f542bb85750af213d46aa8d571a9a280c1f4846d10961d9e3dc83ed1f6113d621284f48b2b215c42583e489eb3b647f084f50aee15d46278463189913d6a398ed105ae0b2c7ff80bd1e3905be0c480791db21e14214887d0b92010451084f507ca215442787dd02de3fb42ec8595015251cc76582cb00ba3c622cac5730aea14b42ca44f588523b6427a87671fd928862478db290fb10a476c87850ae615d47c284f31b66359429b8d6b0eba3e64627947305ae3aea3f3c6150c7d062676c8fc71f963dfc217848f03123f5c3b3c5730aea355c6ac85250eba357a0c4ced91f8e3f2c7bf848f085e0624625416f90ca1f640b7464b9db2025c0f681f50aea3a4c74381d31d1a13cc3258b8d091e39ea325ce871d263b6474684f308521e146d985730aea165629c8d64818b025c00981ed03ea123425b8e931d0e074c0628e9f1cf617240208fd90b2a212a2d0c4f31c9d16563ae887f10ae12341dc84a91d1a13cc7158e4f0c1a39c41d08e6a818b01e4214848d002615dc2ba85c50c0a1654746868f1cf6122c02083e90032212c42a884f10ae1f744678411018a0b5c1248e648b2b18141ea848d1c56215c42589071cf513d6219804107d2212c42a884f10ae1f740b7c8cf02dd0fbe3488337820e0cf20c4c2d728e63b120b7c0790c0a38ac20880c505ae51cc76540c580f23c4a05ec5d900bb1d7465e4013866e004c72983ef00ba3a64a398f7480bb06247c980131ca6010402e848d066e13d47fc816f09523f9c07b859507d2212c42a885710fe1f7423b80c50b3a3c8471580bc8b2b017419b8189002613d42548fe701ee3fe47c98e53091a16542cb85cf08ee403444188651c563ac47e844f580ba12cc19b43ef80ba0cdc25983ef09ea062400981ed03ea15d40e98b6289eb017425b833687df017419b83ef096e3a621f7c0131ca6017419b81ab09663fe2062c16f0026394c03b82291f2601041e880c5035603dc05287b900ce380a0c4cf930026394c020805d091a0cdc25484b3096e3f9c7fc8e9902de13cc0d58fd1256e3ac4790900d059e51c49e388f48027017419b84b31ff212a47f3807b1fa213cc03d8fd100263eda03dc5750af24b12009c05d091a0cdc2548fe71f2612dc74c804509663fe40b783e3109621fc07b84770b420f4442a818907de0fb400980730d0a165c2ce8e4f1e8203146de856901060204790807b201a1854708407b909e233c42888a900f6152c2a482050e6e443203dc21100f644321f7c05d066e12cc7fc816f047315d42bc8d508313) (ReplayFast.packedGroup 6 0x15e420b80a909824b3c33784f78a46359a260cfd709e63fb2054cc7b1b3a0bfc6564055814e003400987850efa15dc2ba85791c2a004474f8e930b8a02a475187630e724b1474383d50c0a109c50e8a1f1ad613cc74692cd1ce21a042d188cf00a902a600690151c29029e0068ec728f2385202fce8f1c6900fe2548ed8801b0034758800d256e004c2cf85c5014e004473582290c0e00fc02f848d094e12cc7468ea31cf60f5c313405fa56e39ac2e28e7b008210c402f403f814e003495b8e6b0b3e3a4c01f84c11d4500fe009859f014e003495b8e6b007e399427b8e931cf617742198607059e00442e28041015219a227bce930c0e0b3c2e2848d09823a8c2548e8d1cf60f5c483884f119e13da260c7151cf511b62568ed881534a0c33d872b0d8d029e2cf803f001a029c00992b71d5611b47688ebb0866181c16780770b8a0f4402087151dc63ecc765848f120e205c4258855109e0e5443f87dd119e0fbc05486371d5e14cc727446da56e3aac3288eba814f004c2cf800d014e038c95b846d0982192c3288f188c974adc33f80fd0ca23caa260c0e31f0a19fc07e8f9e88db038c2e292b70ae615d42bc84c11e2223847c2822900ee0b3c30384b507ae11b43eb88cd0aba157c6f3872b033e00d4319864b014513062e292b7008210c432884c1096a1bb4986816502f60f946eb8f0b10aa0a643ea8fe91e29194621880410b8a12d402fc3e50c0e0b3c03b84310082017a260c5c5096a130407e8f2a8c134f0c97e44c181c63c641e885730aea1254483885111864b6c35340a78026171495b80a709823c7478883d11f663c64247890710a2213446187bf0ca219fc3044651a56e004c795872f048e09c497e46098e721a9a260c2cf0452004c2e292b71f66182439786511f0a3e2c1eb843308da2334260465180263ecc304872f0b8a1944334867b28e63fcc2478689102e3d2c1ca83368e5f004c2f394731f8519a6218804107a2181c16782290b461ffc94487d9109651c42a289068ca351cc80346098c0e08a42e2860907a21c540b78fe1092a189e33f92f1120d182630382cf045217147c288e10c123e2a053c0130b8a4adc7d99473014e3c447c288e11f163e7c11482cf0c0e18261eb84330e7219fc94440a78b8a4adc1fc804108620f9442a884f0fba233c0538f1d1e561bcc785817b05aa15d42bc91010c06107c03980270152067c6ba40a788620104167872f0ca2181c1678077086201042e285730ad215d42bc92830c120f9439b87310d9a212c42a884f118e1f744678627056651c40538635078214cc29f80bf0cd236049c993a28ca31944803472f859e10c40208fb30e2a3f8433f86088e2b0f4424d8f3f24fa241a328c6070dda171494186090e5619ec97546098c0e08a42e283d107ca212c42787ff119e17cc31a459f801a3a7c01f8edd0aea15e420b85a7274115f62f38fbc8987009c09d446d8c0e231c3ff86270d1219fc1ca8f3107de3e7a01fc00d1d62004c1de88030f7e0a2c2e5800d007e0044a278e9e807f1e3c3be8679002611b42618f1f077a2014467880910a60b4401f85cb0aea15e420b860309ee3ffc7f68f99091e3f6227bce1d086210cc7c544c3877a2014467880105a200fc2e582250aee15d42bc88d30832105c0398603098619bc70e8c7318f2317c4ce84331fc222dc7d844c3891a2024429803f0b963ffc7ec8f9889833e6478886071c3911b63c7877d0cf2004c25a83bd10121f6c168803f0ae615d42bc84190abe01cc0cf80a3081f037422f43bd807e172c168828b247d06262bb8575031108e62e480e5279506a60cf855e80bf15cc2ba8855109e1f740d4400d8472017c7c3800c8473003425a805e8353233c0548637033e1cac2b041a58bd2015c142825483132b8c577846315d505a62e5929281fb073c2b9857509724a6a07dc6d3117903e630a82c081c712bc78f40c58bce3b02052c17b1691017e0068e871d0239ec02080130b9210941f2884f119e21543ee80790ae615d42bc805f0abe157474d819f0e563a7c05286050c9618c202fce7b0082004c2e4842507ca21343df8851118621543ee80790022147c2b985750af2123425984a71d463a3433f805f0bf61a9c333872b08be158c06e819f0149017e73d80410b9210941f288550fba212c3dd807907aa00446d485730ad21bcc3788dcb00b2191c1fb843d0982139c39a88b709fa13ec508894724e64d2202ac66f0c61003600980c5001a3a1c7408ea31d2639ec24d85c700823f644258857085201e404b81ed03ea074c02a84110c1618242cf859d081a00443dd83d5087a038c02f83f700b2372a02fc49b0b8e01047ec884b07da017c3dc40e39d463a4c73d849b085215d423084bb1aad017e0a6849b0b8e01047ec88511152230c6d485770ad215d474683db259a39c407d805f0da21aaa02fc4c5112e224c3fc88bf035215f42a540558022126c2e380411fb22144461884b0f760f546d485770ad215d427984f71d1a0f6c9668e7104561a0473386ef0de21ffc30484031182225402a84c3098a017c1fa40558ae615dc2bc8d7f0a4e2e22008c5e71d0100360c480c500261e143be8fb300220f442e48041085e003402a8fc71fba123c33f83e91096037c3ff82251d8a3b1c3b18fd70e72287206fc5e71f49015621780410026))))) (q (q (q (ReplayFast.packedGroup 6 0x3de23edc5e106523eac6f680390522172ca4987db1e6a517c11d81671002209c43f85e48fb737b414885e129263d5c38483291f560f5c2e580110d223de4482884d0f7e4b84377ce611f790ca6194803f1f850ca62bb857507b64b3479a87db065212847bc43299bda0a44a558807118600e42f0832910061efc40088270d02172c6da80110ad21aac356945f0de21bbca0e8687106222fc33685fc8fb73ecc1f047858c0618142d18ef68c97041c0a145f5801a38ec1f085730aea123478f8fab1ef2123c0288fb08bcb1a24197847528521b5c9a145e181ee03d42f08fab0d363cd22f1c2910b96524c0048df88bc315dc2ba80ef01ee122c7d5459b83960cd22c9c5770aea19fc3408fab259a3cd22becdef08bd0d2e24b92e686834e7411d40118022238206fc291047500462f3857d00221234062c4a1092e3f0c76c8faa802315f402285930022179c2f480df1f861c241f388551016212c413836b0bca166c2f08ef5068237b41a58f350d220cec55a80210bea09b411d829b01890d2e02283e7109621fc41385730aee03d45a0832f02ca059c1a784ef106612a444a8fab098e11d21a0c34106a23cd407a832e81bf15f402280df018a179c2f480110bca178c2c9859b267a1bc42fa8ef5008a0f9c42888c30d5a4cf41b58db50ad20a6c32588bf10621e1479a834b06a22ef23c2c04507ce212c41380f5065e50745a0464b853615d43888bc481bf164c2cd80de8afb179c00885930b3602a41f080c51f6618c40238fab1f86125406fd33d07ce17d49c6405d8ae615d45988b2f0a4e072c57c4051839a157a008c5e71eae164c00890031bda01447d588e101ee125c6d3405180a2179c008800d07c2192c71d40518bce3d5c3be878b1f423f0a008c0510022179c7ab8f3501ea37b402e8593091a369c470405d8bce3d5c02880111bda05b459c877d0f164c343868b2d0bce3b647d5849711c101460fd878b06ca17a42f38f570b26178408b8055018a0a3c02e81651bda00e411d88090fa63bd40378051054e09b202ec5e71eae045c02a80c5051e003471d878500ba15f406f804711c1037e2c9823b1012214c47085930aea15e41f28423258a037a3c2c11700aa03142f38f570b26166c3be85730aee1e2c7e1870d0de613bc24688e1008e4cf20b7c57529160f84024816f0e5e189c3c280131f8602a42e38ec11f4a3cd478a822507aa1a0430687fd101637b43ecc291295505be39783e10152003400985e7018a38ec024801302de1e160448dfe82df179c3c281f5075a3c542b9857503960ee43b0816f058a307460f852716bd1f5e17a94008e5f0f840bd872e8e6f015c037873584aa1cc692a87ca8e5f0f84083872f0092072c09d472f801a017a38ac5b70b521912334c0570bfe203412a465181120afa325c107039612dc91a4637839648d2318c7090c61189e1f0800d00be189c27681cb24d5189e75e83e080bb004c31386370dda172c2ec88e1051617fc465880b046e0b1402e8f108c6f189c37683e1001a004c2ba8e8f29160a2c02385cb0476202440188530f7e0f942ff80df265210840b7463182f618da313c6270b3e18c41f04637896e4c32318cf790026379c01c85cb047620243e984b7261a4a746f346278b3e004c2e583e10c4e00342ba80471d1e08eca4588090fa6214c1f283e7091a4ca4318848f1f624c340b28fe91bf918c67f084211f8d189e2588f1e8b3f0a2c00943e1815200340098e151cca0f8474f859f0b9639ec0238627109a1efc42a880b0bb218c44508e6a8c4f15d4a458e8707ca0f9c210848d1e4e3a4a2cfcea3001a38541f08e9f002602a473285cb1cf6011c2cf85a90c6e189c1f34637891a12549858e8c8b3f39940238ea30b3e15d4a458e870b9618dc1f283e70842123474d8e928c6f15d4a458e8707aa172c1128011109621343ff87bf0c1a39ac318c5cb002218541458def0c81189e42a880b051608ea2d1c5750af2022c20f43e1815239940068e15002639ec2ba857907c24b1474343e18b96011c21183e510aa202c14582d3247d02a6054901500aa02a41f094791d3d0f8602a8e7b00aa15e405485751d464b14743860507aa167c00985c70022108c2d186270cde28541f046278c463dc22d1c05501523a8c311859f0026171c3c7877d0cf215e42ba92c51d0e18141ea80110cde28549e885fa87c3168c3fd88cf10a618c435283e08b3f15dc2ba867f0d023a347618e7089ef07342b98575096a157a02ac055015207342b985750abe12d402a40a980aa00340548e148313041c19540a99c76017c72c80130f1e1df433c866f0bce17140718e4507ae07fc2bb81ed0aea371407680591cc223143dd83f70152029c25a8e23262a062495b83131c7e18144cc87fe8153038c72285750cfe397c23584650972362a053c2290b8a529202ac7850efa029c02a8fe300aa029c00680a928e6167c27b8e5e8b3f167c39c84f71cb1167e72684f783960eea260c33b075902a602a80a70f1e1df433c804d00261e2c12480a90e1a130433790191ede1bcc64383151a95130626085730aea367427b8da089833ffc8038f630cde1bcc6d140a9809a09243c781ff10e24e8412082f50b86169c2d4827110fa02a47ff90071df63e2c6fe8fe10cde015c24a8c8519660bf46ea40a983fe1e3c17a85730aea) (ReplayFast.packedGroup 6 0x3d0c6fb400b818a002c028804501be00fc6fb85c907ce21343df801100b20a5c3b340518b9202a41f086271f6618c47f68ecb1eba011c14794c080170314005805101020f8431386311dba3dbc147805c81030144005840701020a2c76e4081808a03142e480df07ce212c43f885701ee0144208808125323b42040c57529163b146d584f3084202046ab4411801601441458407808a172406f83e7109a1efc00885ff0bfa1bb4333838f0b92011406f83e710aa202c11d8edc871f1764970875d1f4d01762e485730aee0f8431384b71dba011c11d885910121bb43e984ef02ca3fa47044051801603142e4805b0152037c02283e710aa1f5402580510bba02e4a3c82711c123d0c7b740518bba0a6c05c400b801618c41f080450b92037c1f3884d0f7e21543f280f70e12025c311878f0efa19e42b985750256014455a85f919de33c43d1941e80a30044a27400b80160a5414b8de080171724008800b0152037c02e400b818a1724008800b00a20f8402ec04507ce52ec42640518b92138425b80510b9200441f38855109a1f543df85ff0dda4c340b28fe91ba1002e06280df07c2002c028c03b008e3742005c48f091a17241e980110aea017402887bb071e1ffc00583f708c6272a1c7c5770aea11942348cea80a315cc2ba880104760144768405d8b92180c30285a329823b1202dc0c507a600440fd878b00b6003405483e11c3e3a9c7d982250b963be402e84070c623bac1b3828f102a3b9c3448ef1071e189c11d8f0310021e143ff44079e0a1254778405d80b60f840068e1f01523a9c7d98ef90b96089406283d300221044782805d0cfe05942038ef1071e4cf41f386ed10962d2443f87ff1df6180c3c285a31e063bdc39785a11dcd101e2088f0500b602a475385cb080e0312208c05b07c202a475385cb0c623bac1478ef1071e526202ec05b07c2003470f80a91d4e172c0628f0500ba101e775828f0de62164778405d82f62cb40bd84b500ba3bea02dc0df080e3bc42e48b4100b63c1420880df018a3bc41c785c907ce21343df81fb0f16059498686ed0e125164775836706e632da02dc41101be3bc41c785c907ce2144461805b1df2101c33f8b410d5616760b2887c8823037c778838f0b920f9c42888c310aa1f9402d8ef908223bec2598f050cfe15cc930441181be0314778838f0b920f9c42a87dd109621fc42b805b1df2101c6d785750af2020477b92b708323ac49628ee500e63c0c70f82cf086649ea040c5730ad215d42bc84f3084211cc6b284771aa2167434284e709ca10445a18d69010208443d1910c8bc313cc7108e2a80b73bc42bb840701be03141e985730b920e3c02d8ed926163c1433d933d16821bb44d2405b87ce214446188550fca212c41385770aea0f6c9668ee7045611842038daf0ad2129c2548efb1e0a1a0402d44078aee15d407b80f51df23b0c773438f808a011c0548ea681bf12342038ed90bc2010c2e580c50ae615dc1c78f851bce124c14880df1f1620241eb87d30e1226947f4438f891a3b6402185cb0ae615dc24b8df7071e0a4406f8709101213bc3e9929c880f1784021848d018a00442bb85750af217d47cf84991f0a121498580ef004e19ec2db841f1efe101c6f345f58bc2010c2468117018a00442bb85750af212849898485261603bc013867b0b6e107c7ee8e0f080f172c11283d300b2037c40087bb0f721ffc20386468bc317842fa86ef1d76128477146ef891a045c2bb85750dde225c25093130fb63c1244bc48d0aee15d47788f850fb70a6c2428ee926151bbe246811702dd17d62f0848d018a3b647c28ecb1df2172402285e5071f3d7408b8df716720e3a2f2c5dd0536090a2f0c48d018a125c24984991f3e3e2c73483d787ae17147938f988b27177447243d79bce00dc08b8b391ea20e3e986829902da1bb4981432990be20220d3cf631bfa068e01b8f4282df1df42b985770f162ce438684ee818b03142e48f78818b3de41e880c5091a37b4482885111862154425816f1d8202a42f080370652068c7d884a71f56069c79a8b411dea0f44062848d1bda241442687bf02de3b04054801102ca05b47ab829b06a217d41c741a787a22414425887f104e369c5a081670bc9068e7e187e5104e3de41e8848d0bc2045c6da85770ad215d428f84bb07b6118496685931e6a08ac02dc8ab267a2d04356832f0346069c02d853f26690ca677a8f7907a203142468ded120a21343df88550fca212c0b78ec1015200dc00885dd09523eac25983291f620f5c0b68f57053602e400b86ef02ca0e3c1a88f348ddf21fc2ba857904561a242d087ff1f4a180c20f43d78bc204940d592e51c7503160b78ec101520f5c0628f7887af3de41e88ded120a21343df80110ae615dc1eb84ef0beb1bb414b92fc87af0f446f68905109a1efc77a816f1d8202a408b801116720a6c9bb86ee865337b400886ed0e124bf414c8f5682df37b4008877d0f1608d42e5829106523eac3ed8fc307ae205c7de8897001a17d471d816f1eae1c3415386f317e1225e33f80390bc2126411d945b100e059446186ab10fb1bb498643d79bda00e42e580df091a0ca47d583d71bda202442989051ef1205e01c85cb1cc20b4c465880b02d11f6e6f682910fb60f842fa8235096e18c41538bc08fb70ca47d587db092e)) (q (ReplayFast.packedGroup 6 0x19a46dc8c7b1ac131d61d983bb015631d263dc5ab0b4e1e3c46c80cd08d2022405b8c75839607440e293ab02b2057c1c646698cd2318e5fe83091825240e1028902986735341d64b0b96160c2c1848a8496172ffc18f8a7c8cd317746da8387070608fc14d827106d619c42d382db0cc619a458588d9019a11a404483a7252e03742ee85ab0b4e1e0c3c78465077631246318c33163e07140a4820f2756315c67583cd02b6146c4218c7518f61fa441886d707f605cc1a78d4b23dd2c2e3c1877b16161d8c6e3c1d101692c2e624831f152919a62e185dd1b6a09c414d86ed05b619a411f85ab0b52169c3c887830f1e1cac1d983bb039607440c881c51b720334055820119d6056c28d8b0b1b7b502c2454b0b8976305460c8541161645126dccc13063e29fa334d1a120fe17a43344db5a5d236d26dbc29725ed36d61b586711b3a304c184831b17360334076820304420f349b88bac9b67058412c83669b63096450a472f8b4e16943c881e501da1cbc06686649b5f33ac6d0842322f936ae36986fa9b5336a48b7842722d536a6211842d22f5369e07b87b89b1700ec6c54da386260c3c5ef4d9d9b3a2a1418d8a689b4330e418d8ba49b3b0c7418f8ba29b1701b43e6c7cd11dd361e98b85869af312846ea48d9819a0bba459c8b311b219ca6bbc30718112fe65fc831517c135a66b4916b085642626b4c431084642726b3c08901650b860e682e09ac3113c33241e583ca07c40764d51a406488421290fa9a9b042c19d4d4b80761cc602b81a50e6201b2677cbe90c5e2fea675c445257932ce73683e499530b6c17488e722b931362d385a518993216026824098f3086c0764c5f86323112627c0571096215442692550faa1efc70b4c4d85d209ac00f82be8473010411c4bf18b92369a01fc03f1b8d2f162e38f58869701141a54b8d8f323a0a5b1c5c51cc12d4e2929410969b019491e4b43a832505a4d2c20b284d244e4d289128d0b082c34244078a4e101a59cc04304752cbe02092e6807b124c01e4af98b924d2a577c3c71ced2bae0208fd894a3035491c4a31818e4e92510c18b2709287629693588b0715ac2c149cb8bae272a4a3c2cf128d05a601c8168942b0554739490787a2241a482c3d11209239e11488e691b7089446d48498f56212202ac11700a928462589454940715d4927405b80b63bfa4e5c04707c9269618182fd12d1244e48982f9122d26761d98999877606441d649518b9223ba4a7d421050e0a54824494780ee181c15948f38a0e1072470c04d06550d36369834c917f0224042924a916f1e9c31492f32561225e013801901d6071c058488f8326146243ec70d0bba21661499420902f086c06582008fbb126c25091428fb717a412a4785a61209b40a993408ecf1a5419e472f8af2033c100415f83de057a377c20f02e11a1629393568c63253c4a885c08beb0824109820f14a117965b48cc3023e2c9a2d1c4630a5a44fa0afc21b03a6057c055925089ff03043268442897f024c287841c88d3022416044658ef61e0c3b1441184324e2405680ab24a205fa203c18507ed101610581ae87ef082c0d843d784124d921dec7a3281d069e0f681f50ab6074a0b3cfdd256e3caa040c29b26ed01762e386f31dfa51d2028c7a304224ec4a12403d81ee32a2005c00b00ba3e64313800b00ba3e640288ebb0b9600fc7c2803d01be03dc0408e350eba059c02192710475059e2b98575033e06ac7c584b30ac1020600580511d7600fc7c2805d1f32176401e804301ee037c2e58225018a00446f3805901021f2c40088c52985020606280590aea522c7bf805b045e0f4c3dd887f0c8e1ee4041840507fe3c4423b8a0f17ca500430a867b2881017600580511d76004440b8de680a302a406f85dd007a002c01f805b018a3e1407b8de7006e17947a8816d1e861f443f0812525ca38d40d58f8b09660f5a01ec00b052e379a005c0510016059c01e808100a2002c2e480df008a03dc1f388550fca202c11d805c82cf00341f086271cb212dc07e8e4d091e10b4668403d810200f41b58051001603142e480110152037c02280f707ce215442687e50faa1efc7a185ff1b8a1bb496f9461034d020614a803c80bb04ac2b98575033e4a0402e403d807a09c49dd828b052e374202ece1b03563b4201ec00b0b9200f4023805d1c5e003406f83e710aa202c1de405d807a011c2e4863107c2037ca4c403d801603142e4805b007a386c71780a90536037c0228dc507ce212c42a884d0f761f543df805c807b0144062800d01be02046f080110b92003401e83e7109a1efc2ff85fd0f421bb442a87d5109621fc42b87bb01ee045c34f80590c8e2ce41fb8dd50c9a4c34a0780c1096623c40d3887b0bc21102040c0c500221724006803d01be0f9c42687bf0bfe17f43d088550faa212c43f87bb00a203dc34f8569010236ac6e880590c8e3fa41fb8dd50c9a059c0b584bf281e030447488f30ff222f427f868508ed02062f2805a80bb00442ff85fd0f421a7c2b980591fd20fdc0b5940f11e222d42c38bc680a3002c06285c9007e1a7c0088e45001a00f406f83e71096215442687bb0faa1efc028805d0bfe17f43d08df700b23fa41fb9425281e223c474405d807e0a5c6fb4051801a00f406285c901be0f9c42a87d500a20a646fb4051807a) (ReplayFast.packedGroup 6 0x2fdc5fa8eed84222d4a53bca77062e0bfc1888a6a9b47368c8738315062e29ba6d7c53f1c412eee5dd8bb7862a0bfc1888bb68e6b3c0c39a82390b4e1694776844f0cca0a841748259019a09c406e85a70bbe1c2477b8ceb1b5d3bde2ef8e691dee170c77f8da90592455c70a91589dff170c2ef8e691b523bfa785c19d0759328e77c830d19463484626925f1e1618bc6a485df0ebe36a277cc7830ef62f7c5fb8be910921eac10b8845116a4d5c28f85350a762fbc9b58bfa9ddb3bb478187350472169c2d28ef91ac136a66d4917f22e610848c34ef98cc6116477c830d19463134690925f0bbe39a46d48f0b9b6e462a77cc36b17be31d45fb4ca39dee0a5c77c918a9777328c5ef82fb17753c2681c827f20913a8e0328ea29ddb1cd411c83111e0603742e18eed0cde18b482491711c2a45da776d04b0b86177c73492e31dd93c0e39a8f0304713c16882866f220d3c0e77a831705fe0c445368a970542177c38492df062e0c542d4879104b20bb47814eed8622462c8b99179230e441c01d849d1dda2be2781c709071a05f40bd84df09ce00fc87f8ac69dff45cc70a91789dfb457416390a29df30b248ad4e6781a2399a406c5e9034a20342fe4ef7a0960b2481d4ab385aa0b2484a483f8f4a083c41f473595661cd473bc45906d639da773cc751b1939de6658c7519e12ace39a8ab30b1213a427185dd08ca08e455a8ce719ae33dc3178ee695671cd455982390e6a117c3318f08954307c473b82ee94ef3bdc53b82f915413bde17e830f17750e8e1d1833c9deb332c1898ab2995f350417d8cae9de3332c17d8c949dd73c2456682fb1541328e18682f919453ba65fb8e1d17bd368e6d190e714ed3b9e3528541245d3b9601b873098f70c5c18a8aa68e6b08e439a8ed705fe0c5c18a8aa718f6323239aced706d60e0c1c384e909ba139418a831705fe0c44090cb27199232d46628cc30f4e08440a486d7199a161c45887e9112620c40b884c7069e048402c85ed0e6a01b263dc23f05361e2463d4edda2561f748a54ed786220c545df487d8ef61e2443e894e9d831b4c0a492c89d7b0e841b44e878f4608442c3423984723082338d3ab015a39aa11cc2390ce23a341538e871739217e3c887830f1e1dec3c2885f04d92e6e0e580b4863b06f4057430597360c1418e8a7c9d57108c477485f802a3a9a409c81310be4a92751c35704d932a638485de973729a41858b9a986716243b1467184723a8c2d385a50ce20a84654918b2092113c33282e904b2456c61986070e56462c2ef91710ebe00ec8c2842d28dd32a63388ea30542169c2d2866f2096113c3328259195230ca6d7d381071932a612c80cd04e203742d385df22e600ec35b838d02ca4e0403892bd0f9645fc4638ca8986716a41dd8c331b6919c6751836b0b4e19c48c58da122e210c46d790a08ce31e0c3bd866f0ce2412c14b845917462eb46d082171092211445a93570a3e14ec29a8bb326d62ea2753c087037a02da751cb0b1b3a0a8412c866308be3a7e27584e907193a660c183f69d2b0c24600483fa83a20fc1e64e8f86e22c42746d1690cde459a743c293129d3a0e06188de9cef0e9c04893909c9f0e9c1604239847230826bcc20f1c3908e672782391af21774717823f0f121dec3868869182647241848bfd1cee43242188c149cef16a46f782a49ce72c0418d8b129ce30df41bf8ba29cdb309c18d8b9e9cc3073c09f4e4f9c5e0a6c11f8e4f0dda3982735c1f724a2399e04482ee9cc31e246dc8c13061231ec5fe4e4f9c9e38ba6dac21b0e5d31ee63d8db49ca718a46244e4f86d62ad46098387161e083c70e84e9183d3906589831f14a938ee71d830906362e6a71dcba3060a2ffa717cb9d0636304a715c4d318e535e611c866f184131d610b8e1c85c3083c70e84e918f9090610e872e847308e4610824123ba17743c4877b0e1a0b84434cab518260c241be837117fa2c3c6d88c0e8bd7231c47342e1a3ba41f41498b9c848330846dc80dd048217743c1877b05c21cbc10e821b07761d8c83e829b233e015c13885dd246221a42e193370bd50b866dc80dd048241f414d919f00ae08fc13885dd246221a42d585a70b8616943c1878f0ef635e463d8665019e31d43b18dd5091a128417091489af3037413885c3070e375424684a12292072c09f45eb9af24522120c36b04824ba400a90f720fa039453f81e50e5e080c10d8221076217ac8cf827d174638745d645eb8b4a1e0c62685eb07590a5614a829720bd1cbe3978e2383ee03b211cc239184138868cb8e1fa56a212270ec7ab26e22122334d30100d908e633487890bba1dec3868db90b4e169470e8e1f1ac20a940f2877b0bba1e2438685a90b4e1e0c33180cd05d209649c080ed166a086c8e5905f2196468c1d88077075a08e419d9245004e106a70fce170bf22e7270ec5dd1b7216a42d385a500964ba41528d611bdf1e0c3bd825905d230cc3b181d1076237bc05b4e17988e0c6c5d84e1580b2362a708c66308bd380e6238df9863e2a4a6f7c027010e1302619c2e90f061e3c3bd878907660eec0c881c518664a1a6a6c71725a919a63348d4c9b6b2364066938101da0e340f3821b1fea0da26a6c36b0b4e16946dc8d610ce2033407682030442304c1e68845116a161c60f46699b6a08fc14d85a70b4a))) (q (q (ReplayFast.packedGroup 6 0x14f49b04b69999232fc6048b689c77003c43385db1aef0a8471d82a69813082c36987a10a7a4d5c45888af10621fbc1a781dd07ed2a463b0851a85c3219c00785db054e0dac6048d77188a2a441c382e116352a465488c450426176c1508259185e092c153836b19061e9471d83cd108620c4a148ea29c7709641c64d77981236e2637ce6b054d302622c800f1826176c1538e6b183d2fd663a8c7e9777310c58982111626310c6138c470f4e20d2586c8f7272e4faa585ce8d16162a446bb8c4495432fd45dd8e3b188a0c046044867994608e66318c2082bf2c4c58683091635019e5508200801f16b411c8c6f058a0b4c00780dd02be09c411a82a104963cd41748067236e00e4433880923561f4c02c806c9e6b16b400785a70b4a3582793c0591ddb19a476948b38f4e22cc2c34c6f982616b411c8235001e057c153836b08b23baa3a0c5410e81312e637853b18953bae63a8c1e9cd70dac63a4e5b821e08026d3c36f181d262e92290cb2182108c86245eb9b4e20021cbcbff06fa2c32159c42311e90ac601c816900b24a82007c15f047208d400782b10472057c00782b318410d26023823a856708d46dc82b1a1763a3417482a0855f30ec18f8a8880cf415c1749050801f019c0078e8d0cc608e416282d302be09c411a85a70b860a8417491b7257a371c8d782b1109a1efc76991aa80cf003c11c815f062e3a343318315158a0b1416982350b4e1e0c15082e9016a4af45618dc7037a46bc1fd851b1591003e0af8239001e3082029d47d1009003e11a82a104e2169c2e18b0b0cc60ba4157866f001e415401c923f1012214c95e91ad1d564692007c2af0cde09c45858663046a0a8412c824b054e169c303845f257a13ac3988b0b0cc60b6c1b585c30c923904007907111ce231c400923f008e41a2007c14907862c2c16d8225007248fc4008809118e1f4c47382b31f9e003c0338052855f2c2c331823505420ba42d382af236e415c0b4880910a6117c95e91af0b120ac68d991a70842272a157c2711616198c11a82a104b2092c15385a708be4af427587311616198c16d836b0b86192472082b100720abc91f921d0bd62002158c5c320e6239c4638801247e011c83542af82920f0c58582db044a00e40b488011012231c3e988e71faa014c18f898b00cd014e473814907862a14544806d041e001c02982b1055e11041cb834910ed019e473831f041a019c0708c3b055e01fc3e18187056136d62f68e5a989b07442324731984e0c7c54043a3a43a43dc21291fe8483043c1d1415f82be317c11c824105a642ec1688c4d21562eec16d8235168609cc06e823524ca00e4398424182be317c7178c45175e314c6da8241163536d622c8c7d1cd636d45b34e6b8f56085c29e93571172211c9ad4e1f8a7a387c9ab4bf5977638ec5d74a77a86a01b245bc30d0622332a0afcc5f08b2057a131c5890a35057e46e8bbb0472057c13188b7061a332a45bc23911ba2eec0af8bc904c7198c04b82350b4e1e0c18a831117ba2d643d3820b257a2f4c29e9357115e1fbc20381b117b6060428d85df0d3e1d7c45b8be282bf317c46e8bbb019a198c11c82d30b56169c2d287910f061e3c10d80ab015a063495e8263036a06f40e881cb0402146c0af8f1f14ee2fd41438273232529de18a831117ba2c1c5f18eed17b523767178c2083ab19cc67a88dc836b03342d585a50f221e3c10d80ab015a06340de83af04023c7c9c841b3836607540da4263819a16ac2d287910f1e086c05581bd015a29dc100818d1cd60e220c6c7910f1e05649d582012722063413180309d47137c6394d9d83ba06ba53bc7830f1e1dec3c48ea3250d0c1653b8305175e2a441818c0898bf368c6ce8baf18be2a42000c00107c9217e18a8317158d1f6e0e883ba8e6b2f7c1b88bcc852b49543ed42398e6a08e442f8295054a1dec3c482a70bba1c3478a872f043a328c12c82e9166a3baa78acc7b1de93bae77590cb058e468a782c317154d36de86682d523c10a566d1872f044208745dd8295156631344718f14852b368c397821d17760b6c06e877b0f1217743868bf91dae3be414a8c4d1b6e0b5481090a72192430497c8d4a852b368c3978221052a3bae16a82c9215d37be55a8cb906ee2cca42fc7350472217c15285a90b4e169415385dd009637bc332844f1d1b3bac18a831705fe2a62651cef110fb0c5417f8c8c90bf08e45dd8da30e6a16943c1878f0ef61e2497480eb10fa328c42f815502fe4a1c6adc0491d4d328e33185a7257a116406680970b5616a43c887830f1e2a8444282011cd602b402485df09ce00fc28e855f1b5243fc6ac8b7f1aae356c3d3941e90fb368c0758459177603343318e8d19463be45fc887d17913a362d392bd0f221e3c18a83111d1a2c1c5e9862d209605b478281cb24ba01246d485df096604f278aced71776198c65188fb10fa3c52790c311177d3be6584830d06fe2cfa584cb0906fa2f7a14ad1dd052a3be278fc06504d93c6678c905d04fe413278cc29704fa46426dbd1dd20be472c6db8d4b23253c565848bdf06de2f3277ecd5b062a346a5fccbf9061a0c446a34ab395663bf2789c62f16a53c0e03087da863b021c18e4eff811602ca77bcaf70626351a5fdcbfb22e533be8b990a3084a45fa5fdc2d521312fd65848bfb19de) (ReplayFast.packedGroup 6 0x23da0ebc7a30da61bdc47888e9116a21ec417858703b2075c2218db5069d3c8629d857e98af14d429b8c56880f082c2c088af01421fbc2034ef7811a0afa43aca2110ea28c2774c51d03de133a3fbc73d0fee06ba772cca50d4a3272751c6a519213a661be88f69d134efc39f4273851609cc8274e7798260df4587474191aa1d02739c1831d8139c614b827d0512454a735c2c520ad1d063cc86a50e812ace85d8ab29ccf2b2c70fc2fb153d295e52b82fb14b5387618982fd191934fe08f81b29a73155c9ba4d2998720c1c6004d1598860c1c60347eb8fd61bda666c00f0cb62a5a5d0c7a30b0d29ae2ee82a686074d442c043018cb62ff217cc30314d60be4542830114f929ae1818a6914d60bec537430397420c3c1814ba1974251425dac16106d12eae28e84a70acd10169c78404974f2e9c18782f985f22a5a5d3ca6d17430bf45da4b7da77e3a22181c30317f92dc60a784c496cf399c9c84b0996e2047c6734b0796be047c60c417382921fa44768173052e36aa579cee528612a4698e9356911b457c16390a49093235474448139026425c16290ae90270b4416391548e5f204c6da46efa52a05ca170c37d1af1078e1b88daa836b135c61f4121822e12ea007c12118be116417081e30242003c2ec877b0f121bbc1868bf7036a2fe4735870c836b0b84377830d0242078c007886718be03345f4864317ee17642d6888d043a1cbc04b8735036a2d7239ac7ab042e1e443c7853d26ae22bc45c87ef108e06c4424818124b61cd2446c30d17ee085c774877b0f120dac584870d17f11bbe17081e30242003c2ed85d90ef61e245d78c7d042e1eac446870d06d6137427284ed18e631ac58d814b0b0e33344588289052e1fa48c6917109421bba446c1e310ce31f40908baf05c2317c00785ad19060dec3218c53111a087439788b3036a2d9a459c7ab042e387a446cbaf19060dec6bc8b1a85c3048462f845905c112968b8828920d10b860f1812117be003c17085d90f121dec386836b1a82176c26e84e509da34e46998b3f1a42052c29a82110b0222c43f4817302e20a2414b918d094245c2170c1e31a8204846228bf90f46219c62f800f0b4e190c69082e1043a1cbc67580970cc634a42d68783094a06d45be44a58c46082c29e9357115e1fbc4378e99086a34541fd8a911a7d0b860f18121001e176c5ef8c4517f23be41c9942083c7048462f845903c60c54090886706361ea41708c5f001e17643bd8789175a085c6d0888d094a1c341b58e1c911b198c46c925f174e03342d685ab0b4e1e3c10e872f1cce11a433880970c4616a43c8878316ae02dc29e801926ae139c457886f086a0fec4468baa894b078c18a81211c2e0c6c5d682171ce639c470e41e38242317c22c81e30622219c0908c5f05c22364331800f0bb2188c3bd86490f122f743d3864324be2f4c45984a50e1a13745d048b38cc6236492f8bd5019a16b42d585a70f1e08743978e6708d219c404b8bd30c4616a43c8878316b202dc105853d00324d5c27388af10de10d41fd8bdb111b067428e8885260912965f087a70cc62f542d687830c922c1c10888b316f222c445787e9111a1fbc43784a516b2086c0da872e894b0844050853d086a3a641fd8bd117b6067428d851d0aa611845eb811f24d212940ee86f302e1078e0908c5f08b2003c2ec87890ef6078c386836b0242188c32484dd09da2bca170c12118be003c2ec86230ef619243c4845905c21c3426e836b09da2e8418a831b1c7731d45d64ba186d63c84579cba3188630fc73987a702960844666829711650b860908c5f08b2219c331800f0b5a169c3c182e1062a0c6c3d48e17174e2eb43218da115e639cc10e872f012e33ac5d081b516ad2e8610b86230a7a4d5c45787ef10de0f5c21a8ba107f62eac548c19d15212bce7388d7885c3048462f8867001e078c1888bf90cc611645ee87a117a6190c5ea86230b52169c3c182e1160e087426f84e70e5e2f5c04b8ceb0a6a15fc457886f086a0fec5ed8761159b146c28a819726090b863d0866317aa092c06685ad0b561e0c176821117962de445787ef10de0b845ac821b0e5e0fde05680ab03190b8631180a10a7a10d41fc83fb17b62a440c083f683c7048462f845910ce003c3118ba31c2e310c2fc86430b5a1924459820304161cbc0da8b608243003c2ed82a706d60b840908e3b03c613a46658263862631d457941e390ce003c2ed82a104b20b840908e3b1cee092c153836b1dee078c1898263107e13ac530426390ce198c71d845e83c704841708e3b1dee219c00785db0542096473b824b0cc634a4566845f03c613ac59f41e39a4203042b883c30f0619240a4941d041a20cc43d81e3088206041fc83fb04c634fa73bcabf0626340a71dc121001e176c73b82a699eb340c63a8d12906b1e8c176412185c20c5418b8121154d0bb6108883482430b84433800f0bb60a8412c82a704e20bb41c3845909ba13940904b798f4e161a090c2db06d60c5418b812096d31e9c2bf42ed85c20c54433800f0bb60a8412d82ed04b2092c153836b0f061e3c3bd87891c7608749c0809708b2139c26f8177250e060467a8b691a0a350c69187a716f12da618a8b69196933d604385ad0b5602b498c4b69862a2da25bccea316f22ddca14853519ea20ca751c20b1813)) (q (ReplayFast.packedGroup 6 0x34e469e852907f6074490c42af9a62246c4f992fb0f122dec08f80a10a860d341578d00869b0ddc0a48902831b0eec4eb800f03ae0a5418a84590436246c06686630f06350c4f98d271a8a1e8497d862b0e82347c1a68d3d0e2214bc1fd80ed0cc6349c2b889f30436246c0668649012e02b4055818d1a020f0c36988bd10da10d23a0cd4313e6086c48d80cd1a6203b405680ab1a3e063468086d306ee19f43a088ea97970a5432d8cf0960b0b4c1689090923f02cc559460b86ee0df468142958cb6182c5998ab50c16247c14a800f160a15ec32d8bcb1bde0e3449d8cf497971e241574b058c16196c0eb800f1df20e4c12188591af22f7a305c60b156927d616982c52225182e0eb83150c162c9a4cbc833105e22d4474857f0dee147c4cb460b923e0b6c06e81d706220c544fa8b050c150d362aa834c960b0e3449d8cb48c1708445d088b111da1e9c5e58b050c1527d648f8295001e1e241578ed703ad275e63d81d6923f075c63d865b05db3bd40eb42958cb6075c0078e03123e246c97d8e2f05da0a544a2831506e227924a2c94506ee275a14ace03123e0a54176c00f123e246c97d865b13fa075a14ace2f001e246c97d80dd04e2196c16d81d7052a31d44fa42958f460c544a289d704222e843698149280a0a541764e2f801e247c48d8e2f25f50a76929829c9c5f096400e800f24a60a824fec9fd062a293a4e8cba10da24e6a48fc65b03ae003c48f92fb03ae196c4e983171241247e4e88317123d380e0078de9123638bc97d497f9c0627d4186897e9c5f196c4e981d71c070c444b6417386ee05ca6f4c65b18bd245e118822f04664fd20ebc91708b6075c5414db382aa0e046d5c17f27420a9a694cd29150d369e10483cc9b431d6c3224d9d842a161a48cc36b12320a9a631c5b10b6e19923bac57114421c5c3ba4821840a20841e64c03987a300c1838a8a9863047c107854511ee208642188450fd21fd44104bbb82921b4c3f54b078aa64ae2579c333076505761b2836302ba09aa4cbc69f08c9245e48b8c20931b399c62349859b5e2a5249ec4d3187d24ee3d1893c8fef15143fb4919a5ca4e849c4491783ae318a35ac7830ef6156c35a876291c7012409d488f8c1e18fa434c22f04660d8a37cd3170df120ae1029357116222bc3f487ef104336740b8481191f21cf23bac89b0ee91ef630786408e63494c15346fd842e1eac1b88587064222c237dc2e1188919f63cc86a50ded075e0eb8b0689ff007401580b6869b11f444741d783ae11646dc432191da1bf434f940e83af075c60f42af819a096415092e524a603b400b81e727220ccc1b441d7869a075c2768b0e83af0d3427f81d71b421e244348c7483af1e2400786630cc2197c32d8da1055e19f406e87a704e20b6c5898c3b188e0c8461f8db11042309c92a8641187221a432481d70d3e1bf47a088b10afd19f648d8997127617046d8898d130a14061b88c74855f368432f86610cc6003c3c48e03055e390433e8db10e621b4c3d38501063e085c1b88a8d16f222c447686fd0d3e1bda280c3c30f4e15ac3c18649150a30fc10a80c127d2053c5bc83f9116222b444988bd0f8e13140c0850108c2147462044ff869a36843c484df16262c7463a836b06e236cc588434d869a13fc4d08da7182519f648b831f131226342e044ff9b4210fe12c838305490d36471872f0df619f41088b79116223b44718c2b0e5e3684138866305b6192427f821116f222c44768831112622b43d3872f286215ac398843f07860bb43698dab069a0144a078f21098e22f42fb8f0301ea19fc40888c310561a1c356467d91c619f4397cde9186119f633e86fb98ea311a33ec21116f222c4476864905b6198c6d0827111c612f427f843f9c061cc41bb843e852b50c402b88b1006e23b403686fb052a1f2a27fc0dd1af213fa305c149280a0bb45798daa89ff05943d38321184e2eec41094051b5649543de443f84221e9c2b58e03055e1cc43699405078605245bc82ed286222c445682270e5e015c01b88ed10e622f427f843f00da36ac37b867d0c1624643e585f70be61ffa471cda104b2003c71793cd11c60bac6dc829d25ca03b2717c36b134331d4609499f84660f6c34d85c0927b4f04176493b927624f42e04997933e26842e04995932a265c2e04da19c5e13ac32d8e2f1b422ebc63e8c451e8613b46414f4386f631d26d0ce2f09ce36827a0c51f0a76119462446fd8dae053c3c18789112620c437e4da1801e196c62f80cd043a03b49638da1173a0c6c6218c3d0f4e14d426f8c3f16d222c447684ed1c2e21642fc86d106d61bea717c65b18be1164717417384222e840b988b09c5f196c5ce8e2f16363d0463e4b378422047c9a88b369e8331141bc8d789e43052c028940f093250c2583c65b1841246e118822f11b11d965838b0e8dfb13149ec8461064e1a7237cc6fd0eca1be248bc91b122e1702772c65b0cbe253e007864090b321644a743019dca329a007c00f08b60c02733ca93060e302a68acd15151d328673382fd194130ce3bd8783186533363ce8f2086033d0418082fb062633327a0c00f08b60c04007865b1e7f323479cc2fd154d3cd60c981d28603003c22d800f18260c041838a7e9b6b1c4c352873c91e3055436a817f020e12d4470487b81b60802221c53b26ce) (q (ReplayFast.packedGroup 6 0x448c24a911a850303dc24b8b4084f33aa49c589ca84eb0a0413a904920720a0c81f427584f20a3c13a904e84f309e482e428196b20a64140828d22a52d665ac914f050a459a5acc29104ee46425a9c5cf0b92462a59fc5cb0ba2175c8ff427984f24132591c279273d2bf601d92c095e70a146a54abf957e128424b91d6957f473424c91c4954b2a948189033092a40da552caa50942125c83b4aa5a0da126483242578032095a551c67f0d59021e04380b6953f407c166901c953b0b2c8db4a97a056389482542e585d20b9253bc03914ed140611985008d37011425092c082271a6c08949fd9566075a193c9fd064d29ce1be8b4494cb1cbc5894a61a7ce50fa52cc72f1d1e2c721f6c37717750c9e1f6832694af502c2424945a27e125489446718ce20df44a241ad840a06b250ac51b091527f61f6820f04122bf24fdc873287d27e63f6855c877b1e8c6c383bc93ef185c222841693a3154c3b14997842a265a4d6c6a50a6e4f8a4d2c4d71a39242665d940d121210cc21791ee932f026c604497fa54e0b8a39fc6290e7d0e7e4d2839e92e715449ba497199920c1c64949438a521dd2492c2a706ae0a8248cc20f040a2992481c2151741140628080308887085c3d5844287fb1e443c783fd268209ba43bd3e726ad21be3d189d0908720dc47141138226122241ccab5154e0df452c481f954e2ad41b88aa483671fd40d94735a93e01ba37ec68f25d51af63c187891dd119c64a28371128517de210842f21c917ce29f8e888a67176431e45018f221e3c0858e5a898f4774864843123911316212912c88cf18a45a944378bce2d8a21ac03925450ff603282ec87db085c1f643f79a8220fc68943ed8416084457d43eb804e0cf21efc1e71c450e6e4de8ab506fa2502193cb3d040a2dea190c5470a663592176c7910f061e3c3bd832084c7185c20d4085810e0214100407184c601c46f482ec80cf1e443c782e905d6019a176c07104c60bb2188c6bd05fa29ca0eac7910f1e0abc77b9284831b005400b80da80e3075c0388315061a063410e8263001e075432d80cd12362fe44bf80ed25f6025c27584df17ee2fcc5f486fd0e6a2f341fb8b5c83ab098c22d8aa080e30634275818d04c6075c193866706220e6c5ee8bf9043a033407680970cbe33ac00786670c82246c26f8243089e075c18880dd0f1e19244bf8bd517b22f4c97d86d10c5a19ec03882e908d207543388b5883ab1e443c1878f041614f45bc88b1115e224c437843507f62f6c0ce82010a3a051c23084c480e318b4188897312e21e840b284e717ae14d40ea8b690bee17cc457886f086e10d41ef83fd0ffe1f2c0388e6b20950e6e1318bb703ad0c9e22d8cca85cb186415f42ab81da03345504263831a13ac13141d58c5a14d40ea426383ae0aac0c682e51d1a1e246d8832706260c5457b8abf06e20c54131432783ae0b9478281d705563bd4172c18d09d60b92190d30904dd0b960c682ab03ae003c3c482e5062a0c9c3318db1019a246c1cd8a491b3e360c68992fb09be364c1b887a51ada4e041908a49043a1e443c78649108621dc6d383cd172e076405680ab088249441fd82010326365a1cdc2e5031a0c9c066800f27024b94637432783ae0b9418a818d043a0aac0078caf1b66075c18a82fb055632c42808c9885cb063410e800f1b662ad4664832705ca32d43d1818d001e246c66789bd197e4bec66684df1162331448c832085cb0b940c682ab03ae0e6c6a389fd1a86341465280cd2702025c26f8d3b0dae053c69181d70c5a198c695800f13f24bec33d89fb13ee06342738d350a6a2da445888af112621bc26284c7086a10dc23383ed07d60ff41ff83df07ba4b2a1cdccc9031a0c9c26f8cb5031a03349c0800f0556197c32092e512321b4c1cd8cc5184650a21cdc7a3132d0c9e64682e58556075c17f82db1de10aae0c684eb0cb606340eb800f0f221e0c3c787891206116c52b8a1507021b5415589ad25220ccc6d9821907610aae32a86570f121b544cf8327049619643c887830f1e192417e82fb158a2494063929106662b0415582e5103e20e4959839b1592060c5018a649207195432b865b031a075c007878908b6240c14f8a570daa2a5c4d68a60952f195432b81d7001e0bf417d892514c32bcc2e04a579206195c32d800f054a1a8415349038cb6075c475c36b11d6240c63a8c8c935b26b4189891c92072a7c1898ca0852b053c3a0418d9206075c14a818d1de127ce084813a9057047c2a2879d1055240e22d890293af295c17e831316452696926873e920706340eb8903134a0c4c64649a59206063454b490383ae23ae17d8f3890fb21f45518313194921f617e82fb159d0c0e29c830290db15ac6a686848fe714ec2928cd28e83149c0c292728d7b2a741878bb88d6b43f41649106869b14fc95f89a485db2e9c0eb42af8c320af214ac18d10fa075a0c6c1d70cb60a540c682af167e2d54189845914c10abe0c6829503ae0c5418b8b3d08b2296a0c6c2af08b2196c0c682ec855f2f2c0c6c9d708b2275c48d818d03ae0c5414a8663001e27cc69392fb1dca0abc35e86b508ca2dec28f8553040a34f468f818507f618b405081b10fe610d2157cee5001e275c0eb8315052a350c3318d2706222f74066818d0cbe1e0c6988d1f0c5a0abc10d80ed257a) (ReplayFast.packedGroup 6 0x2d623ebccd11ada3362378c11305c51aae1c983668d4f252c4a480308d0f2ad41be8b288bf7118ca12456989ea0cfa27eca5914c913ee2e785c90ba648c227ac5b90b5618f221ec2311a090fd698d8678868f2fe48d391730596436219fc589121109561a3825485930dbc58d425185920fd418483c70796094415e85b707920aec013833f1e5a10f47ca94651c620b5497f8f7b08560f543018267044e1e443bf8f8f0cf217a475285c5185e30dca3188cc87eb10f47ca83f50cde3e3a1fac43d1f2a0944a328e3105aa1e443bf867918890b2621e8f9504a2519471882d5078e4bfc7bd842b07963002128c43d1f2a3c3412882c907e910f67808f0d09ea0b1421e8eb689eb3c0412883f4887b0f1c0f581f31d8e0ecc1d894791a4d0fd61e58bfc873b083c1098a5e824b2dfc6af853f1ab102f61fa8f8b017a3b440548045002600442e483d107ce0494425885111860e7477d812d200e3d5c5e28f63053610f47e592b71d623c740538ffe887b02f47688425084639349a98ffe873b3e2c3c781ff0aea15e4125839d00e610647e584250846020c7268fff0fae3c721fac0bd1da202a47c5848d09ea125c76c9006824b04946fe439d9f1602f476880a9008a2df41e882270f7201847d841259f16004c2e480bd1da202a402283e510962df41e8839d024a3f2c95b807b1e3a3934197c22900ee1ee2092c39d1f16004c2e480bd1da202a402283e5109a1efc425925500220494096828504aa362c18585fc824b0e7442687bf10a2230c42a87e5109621fc3dd8f8b017a3b44054804516fa004c00885c900aa36ec2b98577200e3d5c19788ab024a3cf40b2816b20063f8425d847708ea13ec27e84ef0dda3ec42fd86a707ea1e6c604432f873a401c7ab88511186212c41387bb017a3b440548b7d002600447c585c900aa36ec2b985770ad22d0435586ad02ca081437686f109de12ec8018fb11e7a0fd421d843d0d0e0cbc73983309db33b647f04e9381ca32ba05ecf8b1d26199c6fe85d7017a004c2cf8011294e05a2749cdfd073a175c02380bd0ae615e422f80dd05124a8a27ac4a1092a13d47494dffa79223ba1cec0591f6102f67ac8dff017a0e746ffc2c51e390e761ce82d11c990e760448f8b073a3cf41d080f91eb10e766ff900716fa3d5c7ac84a10086175407c8395073a0cc26ffce9305a237fa7afc495165e4ce45514dff9c9a02240248dfe9eb30b4c7ff4b7d81ee03d45be4f578d0219fc5becf3d20063f823cec79d16f93d4e07b84990cfe11da44dc5cb052205a49ce8398912314ac48546bb91362242359c6bb0d6617027a5c3cb0cc21e520cdc20b26c1065e0cd81969e871ecc3d786be9e831d4496e4f2186e223fc476867c9e133fac24b8f969e0b4f4ca214f0389ba1b0a747c3d90bb23a3a0cbc19700613be60fb84ce9deb07c428e4ef18e3a1472776c19d27051c8639087250b813ba601d8e678ba6399a772c01b005a04f276bc5710ad6134c6bd40038ae215b40014e8f8c2617022cac0410b2a3892306c5710ada020c30684129d1b16bc3204e89820e0502738c80b0fb110360cf80b48007216c3dd88651096103400183e49c4b15c42b68e249cd7126c2a4c56d0ad61522733c49507ce4c8472dc56d0ade19fc23848f58ada15bc24a867f1cb623d22a4c7390a91396e99084709c8315c42b68605081538ee2b8856f291138be1478b389c4b01e42064e23a642380e2b6856f01ee11ca6f7c7bb28b90ad602c83f2830f202c0b4407f918e01fc15a81870f7137a601a806c99f7176467d4dbf87921b7c3ca49ab812a26aa6dcc6dd0e19223644682d1058a42f26d9d23704dd369e2dc85ab0c89367604d809d16bd361e1d493ee9a8335041784d838d2a0ce26bcc9d5138e35b63528ab49a9b497c6a1841a8d271a5c34987949a9712448b64d49892a46026a3d2591da535165e1925f1a8703449254d4181a20b02346c6110c891a2e346868b0f2934f62ee86c699bf1c7c1d64cdd826204e499646db8aee15d42bc8cdd19be118c66d46d98db61b642e04d3b8f664ccc36c86b10e1934e63d38d9c9a571eb43b14d278ec2074a45dca030e3a22ec3b14d13891e126c913418f826604bc1e5932d0402063c9ca4bbb97764c8c76e4d05845e0bda681c15502fd31ae021823b24de048a571cdb91841217e571885f063e0c4c6354ae395c62b1a57bcaf70626320a571cae3062a2a2a42fcc3d10be34ca5ddcbbb24013406623937d1a8d33d62d2944a99d714ac352919c999b186c20b4cc58c2218fa65dc7830eee19e2658c51f0b0504b60058012824f04b40028126995f016433785c5052e3bb2652c0f701ea46ea64cc7a70f3a35225a6c10b1699324e290927496a7175c5a94919841a2462637c71d1a71308e30b8cea89f315b427c4c098ae244325edc66307b22f6c1314bf997f20b5c167915697f342c4166909897d328fc5228463146d2f7e30b8416953b462c54e90f697b700a497d4bd987d22f562a4884f914e213a5e6c5d7008e36fa5e5c49921a52eee913849722951abe2e9804509424cec3574bb98bb602e2410c0cd01d91ea63d48820976f172c02c8a7697432e8c580837d17610c0e105811f06052a7e54f82cf05ae40ea5cbce3b17452dee9988bc296d3126c247907696bb0b7457942739ce209cc7844b59a22a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x112c22b84d708b2140c2318be9063e24ba281c3d907b6140c907889d07f6224c5129425129918c64e680bf00a213ac017801d027a16241ca83fb089625821cac3d907b647ac9078497226d078e3d083db135e230436886d31eea282a0ecc64d0ee902fe05f81d91326078c498830b862626f20f1c395005616e41609369137a0bec4da41d9817e07644de80510b66465c456889903c62884226830a83c701442d98ab507b6281c6498a0b05c6078c4ed45b38a422122185cab500a2288c64989dd03c70dc471041d9817e26f422d89330b7a16ac2dc85b30626265207dc46316e102fe52583c1156a01441ed81d9017e281c5098a19135e283c4948c930ad6148438b935501f6282a05fcab500a20f6c2c181e31eb20c2c51b8a49148a26e449a8c930ad6062c05f8215147e240c17188b913ca296426f89528617160c0f18f590c62193c4db830b1265193e0c587170ada3d6452583c1156a01441ec85230afe22e445a866d1182192432784491362247405d8c93042a26a44d98a5909be24fa336c6d10da626a418589228c6326d418589308b0710e422f455387b61b443698fac83b3113c0f1857114960f0455a805107b626f40ec8a07142628644d78a0f1926085c29087171416160c07dc2e3115a03ec4ed41d9937a113c0f18a4b0aa6076452289bd062a264a0ecc1d907822ad40288f7b128628d22a9c76d0c9a2924522821703161e6a0f1ca4b07822ad40288a23145628b4513856b1926148438b89dd0afe1b4c45888b5118223b44de866d03c5110686a90eb092a43d21ccc3d907b614744128514818349641cc4051956a139c2698051018228fc4de8315132104762e48af90bce4bc2060c4e30aa616e42d980510b5616f43188211108a047451d87a30d0a147c2ad935712ca282c456818510e6116c226892f144a03041fd879b0eda1102342c11d147612341ec844d144a282c29183fb240a47ac8378daf242d154e0288fb2877f0f644848a1280a3139c028439b80e219e20b8c55b097504ee1ec8fa680a301444a041218f461a12028c14b1962211408e83bf12b201444e6892109c6273c3d18f950e8104762a98f6e80a332c400e802f02762564368814b040a138c4e780510f46243c1df88450e5612341e7844f13860e6c0b88121077a21bc08e81190aa619fc2e389cd0d5a3a0c3a04cb192820e6c422855b1f6e04860a583db0f4608441de94310d3e04820b8c3db0f4608443f581710d3e1fa425d88b11961211642289d493cf0f6c36889e69b5f37bc482484589ce26f41cd8ab51282083c74c8845116a36bc7dbc4e3139d36be8cb85251b5e27347db89589f7b03345e24fb78aaa2d5a7d9c4d314793dee1ed86d10da63dea2b4c3d90ad127761ed89dd05c62892491c3db1245279e36989e693530f6c4d482e313653ec6388873c9f5b28ec17189e09f4f033c2244b2f8bae2cba1dfc3bf1379093e02385d70842093c2d043498bae0d227d0c6df06c53e6e07b8c6a88f315bc2b684789f2b03047ca89c31eb2269a7cac0bf018e248422789c2865700bc00e832a9f27179c3044def9bde212a755c5cf1d5526be327864d135e3d6450047cd8f9a01ba4f3c9e705c629027c7c52310e93bc61ec83db1de1153e2a78f6e9f170d641364f87833e158a7bdc9e305c628f27bac2e313b53dc61fd8a229247248c171892e949f1e8c2bf4a4b9ee2292c3d38a4e9ee31e843d18a489edf0f641ed8dc09ed70fec4e64f69a1ea039483d41d98a4607627b1c55116ad3d6633183d901b211225abc19327b929a62a08529148d28761ec8909140d21262918a0687eb16942d883f490231c4450e87990d4a226440846978d2e120a109ca6917462eb45ab8bb3042621225adcb5b17cd2f765ee8a749eaf08649d54d69861e0c345614cef9ad233ba79ac2191e693cf63ca85111e391d263aa87490f293cb63d189969e3b1a4c2444b5b96b636bc5f54a918416149c54848f78e96190a161c61d07520b0a424c53f11ee21244204f0d8c1e18443ca4bdd86262f72531cdaf14c521ee042887a9bb3175c6ec4efb982629fc18c8b9c9db32e941898bd29da34bec2e08615249529e65678a79061a2a4a584cb0916653ade3bb869c9bf3183c30a936c99734f6c1318cb89913169c6444cb9a4be0bc25a9ccb916660dbc6654b3f967e2d4c8b985c522e1340635886b70b812bde6808af726fa37e2739d3db24bd023630a808c9c9b07dc17a4e31819e032420d42bd917e02da046c0f9057a023417a44e18bae13826fec75b0a651bbe0a586ef2875374e06682f49b771854234437586ea32d25fcc7af267d2ed69a381269047075c33c48198dd22ed2304c60912a112b62568bf8864b206441183249abf00d47494d058c36143420e4c3793564c9c20c4c01811e111c20c450f8a1a33320ddc50f0376157a12ac2dd04a92fe6347850709112f1612c82f496fb169c2db86c685630a441584aeb89362baa44fc3c71ba5069616e81a490f3141c50846e18aee1b82282c5d90c8107661fd871703162884282889f03b221e42204b598bb60a9a594c1610dd249fc1b48abf84b20e4a532d25d0282050c0ba934c94b30f0c0a487f88f37148c1fd8505a6ae4edc28242958f460a5239fc79b0e7d252e2e48dd48cc3033446c924b0402198478f49498b4a16c436348ab957e) (ReplayFast.packedGroup 6 0x16491988ed0ba6172437a432b89ae0cac0d8c14300a206c4503432b83c6050c05f89eb06560ebc4af432b8b1201440a18a0707ae14b40cf802f004a00ac00e83db09d61a9c09e811f227d078e0a18a1f03c618c429583d683c70e642de85ab00a21afc3188ab50d4a0cac1f8839503c60f7421d87990ae2050c1ed873d11f222f436886d31eea050c50543f18b1240021eec58924150cae19589ce879f050c509432b93aa0cac1ccc71107ad0cae55a89d50c6214dc52787a327c22ad4195863083c718c455a832b0732050c50981e3079e0f5e0a180bf07b20f6c4f58eed141d0f3e55a86310a6e293c45788d50f463ec21ccc1430a0506c60d8923a86571a940f1c143143d076624a92088363050c05f83d907b63bb44f54143828601441a681d9069a06c40a180bf156a01442de85ab07b20f6c19586bf079e15742b38eed13e21a940f1921523e243a424b81cd22790cae0d8814300a216f42d583d907b61b141e7839923d247c424c832b22490e660a181b10b5616f402886c5079e0f641ed83d7242a128489a839921c210c43b0921287af0f6424a8497227a0e643b0813a879f0f641ed91eb241e125490d4399839a13fa1cac3d90b12486a0d8c1b1069b115c1ca41b1828601440d881d98a3e0d347b781d8836302fc1ec83db079e3bb44f7839907b60f6477680bf1406256c1058ef103022ad43d1857f115e1fbc1ed83d91dda256c4c380a103610e6655a80bf07b60f641e78eed13de1e8c2bf88af11aa0e540a18051073227c438787770f061a9439d86230cf10f3e1ca844d1ed6270a1cac39513a507662a2854103b2259a1dfd249218d0e564c1831513790d3629a85291485066e8fc90d7085247b20a1c051028628dc4de8315131d050e55a89bd0f4a01441ed83d9017e27b47768a33131e050c4b181850a620284189819b125a117451a414380a2050c51c80bf075e27b20a1c9bd00a20f3c1a68143072a11744968313131d0e564b1872b08c50d361e78051017e27b42de85ab0e561afc1ca83db07b23bb4519852f005600740cf8565069a0efc058845d09ea35e491743cf80a202fc4f6872b07b60f64776855d028716f42d580510e561afc1ed83d9017e27b47768a330a5e35e40a143958c5e263a05fc0bf0c61078e1ec8da72441050e2d585b907b2153a05fc9bf0bf62ad42a08143017e26f40f18f7b0f32078c6da8f2113c504ee6a890e923e210ac86d40bf956a02fc09d85fb137e050c4ac8f630b7a16ac02886bf079e0e544de43cf8a821a9436886cd0d9e1b4c2a989110b120f3a1cac5410d4a1e646da88ff11da19f41b8867113c2136c1ca89de828726fc2fd8541156a1a942de85ab00a202fc35f802f003a0f6c1eb83dd16ae050c8ce43dd8b120f5c1ed82e3137e17ec2a08ab50d4a1e6402880bf005e0e642778155137a078c6da8a3d11fe23b4a07836b24f10f3e1e783d9243647f490583fb08020f7430083f087af26fc2fd8541156a1a942de85ab00a202fc35f85b907b20f5c2a7d21b23fa108c322922e87af0f6c17185fb156a26fc2de85ab00a202fc35f85650aba0f5c231c1d10ad10f5e22889cd0a821a943cc8395144a288444c88f91b690e562a0871307b20f6c231889123ee485444c842311f21cea0f1c713042e26b20ecc51f16ae29a20d9c3c10f42076209dc19f0b7a16ac02880bf0d7e2ad4017801d07b615142a7856502761c4c0d98a0f140e0e546758811027a136c50541b382761c4c05f819f00a2153c2b285450b7a16ac35f8ab5005600740d98a3303c60d341df80b107ae11743fa8a3712021cfa1dfc3d90ad2438c2288f70869b025c04d856908ba24b20f1c13b156a1e64389818300a228d410585f3069a188c04b81e283671e641ec83db0d4a486c91291fd0e7a109424b81b3120104ee05f819f00a2153c2b2854507822ad44f38a1f148e1c5c3268a4d0f46048443688ad0c9222645108a2f02760efa326c0511472291c0cf802f003a0f6c275813d12aa047c2d184d7148115162a285470a8628e22a2ca1f0a8a281a1ebc3d7137917ee05f89d48a9f153c0cf85bd0b56014405f86bf156a00ac00e85fb016219343278a1f140e24a42a286a51ed1193e015801d033e02c422b85688c9b16242a745fb88b2153e0cf80bf00a200ac00e83d90ace0e6438783bf072a153c05b89088a9f16ac2dc845b0c790efe015801d033e02c40f18623030602fc55a8051072a0efc51a8a4d1266150c3cc86a51e090efe0c187a30416265c2f98936872b2ad40288a13143e281c10589ac83c7014405f819f0ace2ad41ec83bf143a242410589ad143d02fe05f83db140613fc0f180bf03ca3bc20f1c0bf07b6280c4ac89bf017e153c55a81e30f46273a0f1c0bf1de206042a789cf132e248205fc395139a1c5c05f83c1156a014450384570ada00bc012802b003a28640f184eb09ae225435385fb1415140e2258a00872b273405f80510a060e5422c844b005600740cf80b10a620f6c511892b01361624326846321d50e564e685030a6202fc02883fb08b2067c017802b003a0f64058858909d6438c09e809b072a24b2281c9cd017e01442818529131e26f4327845d062624b2327c98f062a28da281c6310a0626f2318c051138d140e4e6818b0e2e02fc28186308c9b112c26b8a248a07156455a805109d6)) (q (ReplayFast.packedGroup 6 0x16a4320405f8eba190a01ec341007a15cc2bc801300be10842f7845f01ba379c7bc8059034a3c4430a86410bb606cc75d41a580260a5c1ea85770aea08a404181a51d7602a42ed80370c8201b42db87cb0f7203bc07b848b1f090d0675885be80bf004c01e85730af217047bf8fd7085e172471f845f01ba37c414b805f1e2e1854a0082db0c822bcc2ec80c51fba016424d8dd480bf004c14b85c916ba0694062800b1d8a01647ee80a9093e375201ec78f0efa19e402f85790aea00f420b8f7f00be15e42ba803d082e10bc1a08e3e8bd7015c02c80c48683004c2e485790aea105c008866728f23b1414580470bfa2324465885310160f9c450849d0936189c0b341a580720b1445082b110020694062405f80be10842138f9883eb39c4465405f8852017ca3c8013002210843338de71d760a2401c85cb068217f201ec5ef0c2a184c2d785b70b7610ec01e8f1703ea17ac7d281cb0bf5180600a8cf88bf717bc1f085af0b7616dc21d8613007a185478b81f50026180c2bb857508b63ee42458fc709263dfc1e98229008a2be408e88550cfe202c7ee88a1202a3b122f5c5af0b7616dc2f7843b0c2600f430a8f1703ea116c05a41f58a3e15cc0f681f50aea38fc00682c7022e06ac0e98b9516c900f62f78429007a017a0d2d255034900f621083d50bde004c30a85b70aee15d478882290106116c01e8fb900660124025848b07c2379c75d8f851ef201642f588a08be719fc3408f8520063cc201ec4210bde1854788822903fe4cbc2d785b70b7610ec33385730aee15d422d8fb90166122c00f8f8509e600f47cf812d05ba32ac29d8cac807b0f5400980110b5e180c2e3867f0ffe1fec46288870bfa00f4138828b04fe02a413591508bdf16fc2e08fd708423e622e0c42d084e3dfa2dfc5750af24b142df8f99086638d22dfc42d085e39622dec6d716e116e662a8d23062a35ca060d45d0532030223ac0f7092e11d22d9c5d7008e12546f945ad8fe633542978cec8b5720641c6432b80460caa03ac5d900e9168e28081d2812b025430f82be81af035c0184595842a26b22c3c0ab015a0fc22b4c79f0c5e2c32192c2c7064a251a2b2c0f708ed060e3c4877b0e1900be0c1802e803b00747684553803a34021fac01d07e9153e00e93de8a8b0074359452d803a1c820cbc01d032d14ae00e8cdc8a0700749614501803a4eba27fc01d1a7513d600e86d8831f00740c74463803a1402208c01d0821117600e942c88ab00749ca443d803a4bea21dc01d2665101e00e931a8803007494843fd803a4b4a1fbc01d2555091600e824482b300740ac43f1803a49420adc01d02b500c600e803087bb00742e043cf879e463a1edd25f186e2f7c6a143d985d227f21ebc2d105a643621e7c2d105a643ea0b9c7a302e5093e247824e878310942ca41d58e3a2742033c06703a90e7632d8bc48733174c57543958b9638ba1b3c21707390d363d58c988657244c00d430b8112361a183c01d05b6006c996429d8c160fda107c523080d078e023928a83ab18640ea403f8d1e00fa0d9c291176d06c62f783fc83170dbc41f414fa92a1f6200dc9a3045e08c446c801a804708b411782a08037268c011801b08be08bc11892a8805b337c1d8402381b2198c21e401b934608cc0168023005208bc118801b1236511c9ed92a905de1e243248783017607c448b83ad0362053c0d9897309d613a44ff89e9124e285c4ec8a0d0d4e286c2b883c10e2e062c10687a11d8106ce11780291971053e4d1822f005232e44d19447045e08c417781f10f06053c0d941838d76242a0a7c9a31236511c11793db04620bbc05d8789122e06c427181f10f06147c1198231075a27fc4ae89e9124e27642b88183040e053c26b8a08829f08cc11883ad13d20f0450285bf005a12f40a793050ff21474451890b141906c62d689a3045e4f6c11892a9288e1e0c17781f10b7e2f6c11983ad036216240d9c5bf005a08b4117851b09c613ac26b84891dca09cc150897b12ee25e449c8957023e168a0d8c783045a08bc4b984e309ae13a413982a112f625dc4bc898112ea25bc4be85290da206ca090ce7311b103ee37f87050f29014633a86770d1500962e983e6803b009427489cf137a007463a402f8dae03ea00ec01d128213b4012401d937a0dac2de8051005e0cf401281211f4200741bc896d04b2269c184845b13a5050e3d9870c824326f41b789ba803b0dac2d5801d0e62048448a830b12d504861bc89bc817f2a7c54b4051937a0dbc4dd89bd06f20dac05f892112da01447ac8455134e0c244e940518b56007402889c307b60f6477689cd041e269c1a689cf0f56161c4df88ad10e628c205fc9bd06f202fc4b6843f004902fe4de8307134d014612c829c80571b7c1b34025804a050c0f1895e804b050c05f89eb005e01440128165003a067c09e802b04222ad43d1832b02860f641ed8eed140e157c08f8539227e44a4277849505c60fb44ed402b86560f3a012c32b028602fc028802f004a00ac00e83d907b627ac50983d70d4e3bb42d984df0362048449481e312be157c05890eb0132260a090c12103c7050c05f89eb075e078a090c025003a050c017802b0d4e037455a84df14161b440d880510656284c1eb85b30f460f6c1ec80bf13d63bb44af855f024248248f990751162) (ReplayFast.packedGroup 6 0x1546f0800b1d6a3d4408b801305220184270848d02dd01560058eb51bc200f405e85730aee39d425a805509de05947a8805b1ee6029e009812d04ee1f6202dc03d017a038c7ae849509c20a4400940558dda00e4009801105224e7a005c00b00aa00f425380bc8017016c0538f5d007a02f42ba85730016016c0538f7300aa123433f8f510ba612d427c802510a2230c356872b017239d2053c05509ca00f405e8055094e12340058ab5002602a43798e0f1f3e3fcc07b8bf080ab0154005805b02dd01be7078df7092a379a005c013007a02f4259805b015201540308f5100b601540548061014e00f405e846d1f0a02a407b816d00160a142f58037007a02f42b9857500de1f443f08123033e4a6a053c05b015201546f3806183da07ec0bf800b002200f405e846d0ae615dc02285c90c4e01846f08df70506125c31884ee80c301140f681fb02fe00442b985770bd60a1427786ed25fa23243e9885300de24140b684971eb9016e01e80bd00c212cc01e80bd00c211b4053827101520a6c02d80c50026172402283d1044e00440ff878f05ea15dc2ba80df1bee125c36d8ce319c2324423582dd1bae4adc6f883fb08064bc41f440df807a02f423685c9008a00442ba857904fe313c24b87090b2651ac2db8fed082e3aac7e34061814e09c4054829b00b6031400985c9008a00440ff878f05ea015408e80610bd609fc25080ef2626059c9858f0711a616dc3288fdd01be3caa030c27106d6383c25080611c1e17242b286812222167434d411d814e02a414d805b018a004c2e480450022123413f8e0f018a029c00985c90536016c13880a9008a0044246827f06d600f405e84a71bee018633f80f70b920114008827f07ce01845a0869b1096215443f87e508ea49dc10286ee81bf0f54113808304a9031605381ff0f1e0a6c17a805b00261df406294790cf213cc64a82dd1e2219442d392e4818b379c0ff81ed0aea15e40768e35018a03947568aaf15563dfc1fd8aa8814f4ba40539377018b379c71a80130f1e07fc3be81ed01da19e42798268814f4ba405340b981ee21543f28f870255029e1e893770152004c05380b91c12371421880df1be24adc0948dd71c1e08a41678607018a19fc2fd40df8b92011401e80bd0ae615d430280c501ee125c1a588550fca04ac0cf85610e561d7c7af8e0e818b0f4401e80bd1bee159423690030456383c0d98ded0942047205cc0a7015201141e89377002617ac05c8e5901be03147eb83c5084a01e411580f526ba254206fd3770172396405380a903fe07b40949019094203b40728aac817315d42bc80df0296105c2d380b8829715d42bc8017083104a62ba85792892164c00b85b7083d037e01e80bd1cd2004c2f580a7015201141e8812901be3c1c250822708623f74077895100f24d72094c67b00250316022803d017a15cc2ba80f7092e241442a87e5035204aa053c0130152011401e80bd091a12cc25380a71b8a38a472f8e45120a21543f2812b033e19b2053c03d017a129c259848d015201141e89377002604a442588550fca031495b80a70bd6052c7928fed01ee0cba0a5c01326ee0f4401e80bd0966129c2468129109619c4053c0111c1e37dc7048dd70cfe029a094c905120e3822062c0a900264ddc246803d017a12cc33180f70b9201141e880110aee15e40958129040a06840a58e0f1b4a38246f8867f120e18147af884b0ffe1ccc3968227139203144e0414b891a011407b812b033e00f405e84b30b920f442f5890510962144413832f118619f480c8f250cfe2a8c34d872b0f320e7c1dc8331029519f6246867b920a19c642687bf00222d8a336c90510a2230c2e4803d017a15cc2ba92571545198e01e80bd094e12349bb8013002237dc7f68905109a1efc5b140c598120312327c03d1d3602f2326c5d3222119262d886c48bf7171400887ff119a3a9213fc27f0bf515962bb85751bb63b0c6fb406180c2089c07b801107a615d42bc8af9023a212c627860310fe1ee42b280730812107c6f84277a53e09da1edc5d907b518c637693c507cd189e01e84b3017909de01c805704ee01ba2fdcc4f12090d2e2e4834a82cf039402b85c916ba362c21281668bdf0a246ec45e1839e23422dfc85710fe178227cc4f9008a00ec6e544f99cf600dc6f344f38cde3e621edc6150eba18fa1a0c67f0d020d0476543c58aee15d47a38ec31fd90d068018eae8087010c59140ef8aee15d407780f7090a3fca0d9c67b0cfe1a049858f3682970e847a340c795be14dc578403d807a15cc66a8341018e17ec01e814b034f1a1c65f414b89ca189a063c0c7007a15d42f784e51569031e2fd86ed261a18c401e85fb0366052c06385be829730e41708b14818f00f42ba8cd30dda1e3c0ff877d0aea15e4063932f073a0f6c1c68f5b09e63d742558679075e36ec0d340c7807a323c06382fb1675031e10883c5007a1e8c2bc845b0c921b440a582fb1a322b0c063865309f24fa2324c57718ea3472318c631007a31d45e94631807a06cc318830d0632116c5434631807a32fa313c03d0aea17ba30fd3ad04d9182e5f5852517c917ee01e857509ce17be669852119a117062938b870a4a2e02293c5270a7e35aa2dfc03d0ae615d42d68cd8868300f42b98575275106ce01e8cd7182a0c5465f41a58b6e))) (q (q (ReplayFast.packedGroup 6 0xa8412c82a707961904321800f0e961a4a2b9c3151dcd1336150825904ba0a9c1e584cd0ae61a6c99386410c8616dc3ab845f03f6135c34246a78e961d5c02a469b85d21a6a266c2a104b6096415383cb0b52003c266869b264e190c3a5875708be0154275870307191a6e45f825907960c2c07c82e70d2b0e9c349c1850d170e34343c7030e160152266c8bf079603349b6830b01f20e9c32180eb075e1d5c0218257099a0152342c7030dd51a0614b85008cfb1dfc3c886788cf700ec2e48f268ce3191438c83dc8cdb13d4386466982ea05e402141a183f60684322459f8096498a27cd02b21ee42ac86c82ff8b3e0bfc27c45a18b420c4c18b8d208cc7024c5e14087810e0792330c1832889193632694451669194e2f88f8a8c9f1ebc33c800f00e2101c35881828c9b31ec5a9463185fa325a313c24b04ce03141af81fb07b90bee17d831305fa326a2fed1a9236210848da45fb801e4b922f9c5db0ae517ae59d8315168d17063c087770e190fee24490ff1a62346c69283fb1a5d133626685f106c2058c2d9c4ed0dd5037e06f92af0ab90fee1fd852322f5168656b83151585167e27c831715e516762ec8da08b27176427986448afb3b6453844f38c761ebc005874309e515e65df8315179115de27a807a8aeb0fc40d445739bf219020fac5cb03ea3b4a2b2c12307b91586137811d0322500a280c5c9196513e602b85e9052e00ec2e484f885f72b0c17d8a9a89f320342fe82fd0cd113de03e826e89e701f41ee44778bb2191223ac107006111b6122876288d7303c60983711569105632993e888132a1454083711525100e43f85a087c3175459c42cb87c2100c86f82cb2355100e16682d72165100630d841e87fb14b428d43e1a13645e41679158878b0dbc1be8d0a87732984958403d8436033401e80ec873f07a49c3434b8792055402143498f664cfa1a0c21b01790cc610e80cd00850cbe20a87251dea112217bc30705ed0a1e032806300850a0e14c81a28503174c9a5427f804e050213bc1b7008509a613482772282126c8934277891e12448974269928a451a12ac74b0c8908de20d84190c361462115c99f1dd9089e2e8823680a32ef455a8371177d002e005805081f7002c07d42018016360a0ffc00b10f507ee0058f0c83db002c79e41b380163c720d4c00b1ead06860058748831f002c5324185801620b20b7c00b0cc1059e0058f4a829f002c52b414b80161d9a096c00b031d021600580848253002c349412380161a2a08ec00b1b6503f60058dbe81df002c3c240e38016205a06fc00b15dd03160058694817b002c9d540b98016502a054c00b250d029e00588fc814b002c200407d80164c2203dc00b07f901e6005872680df002c92e405580161e52021c00b040100f600580ad01560fc410c83cb019a08047ab850104b62d9a009d06f20c610bc812401180161a4c6de400d972a1702005c00d0016379c0088dc50026138424680de8027167c005401180160154143800d1bce00440058bcd09c2109403788d31be1004601e80bd096603f4008400d80f2003402a800b051a00e41b58013069220243e9804300f605947f48fc280f71df43c5807c80870154005828d09c215d42b9803d017a01e42ae872b001a0dac3be878b0086128403d816500fb1c34986407b869220243e98039007a02f47f48fab01c63a02009c5750ae600f405e80790aba1cac006805500160a3401c8f9f0be6175411d880711861aa4379801280f3003402a800b051a00f405e848d096a138473d8f9f02da015400594390bd6004a021c67f0b65003601e80bd01fa0032008c1ed03f601541b5817f00164c34009812d07c21bb40088042801b00f405e805500160a342b98575001a1384246807c801b002c02a8e7b02da029a005c0130016374402a800d1cca05b4062400d8016045c00680ef1c35015600580791d7601ec00580791c36374402a80a50dda1c240068ee30682128457e40a580f6002c03c8e1b1ba2015400980a51cca00d40628165023901e605480b9015200e402a803d017a01e400983e100220a440bd8129169101e60548039044a01ec01e80bd0aea15e40918ead1c6a3dfc1ea80790296129c7c280f7002617ac0a7414b80f6193c091c1231c6a0b5c7cc4123807a15cc6098e21183d02a66f3814b00f63714054812310aa202c1688ea8829701ec0068dc482472cbc4838df11d62382203dc07b007a02f406f84a71bee12cc707867f1bce002c6e885b3007a02f42b985750e5607442b140df807a4ed405e40a9807a02f425084971c1e11b46fb407b8016015403d80130bd600442b9857701be03bc27c83e1023a08942e582910fb202a44008809101621fc09184ef02531bb49cf412387aa00f405e848d0966129c7cf8f850be603dc23b87fd08121f0a08ec03d017a15cc2ba8ebb0b92047424684b3094e24147718ecb10aa21441a080f70fca230c356883b0255047601e80bd0ae615dc2ba84ef0aba1bb4384872b0d5e3b8a077c03d09ee02f206fc0130bd60154005816502f613e41f080c5052252843ec40c5807a02f475d85c905023b2c23690031dc6193475740a5807a029405e407b80f6002c6f88f7f1d8a02e600980a98bae17ac1488a7701ba175c2b9857900220a443ec88030f7e15f2030c7bf1da5016e0c28a9080ab) (ReplayFast.packedGroup 6 0x3641dd82db003600f499f87b506d60a6c27386c305fe1f5c2d08313013a13e43178cce8b431b0c55685a11ada31d457a45fb842a50222bbc577158d16865618ad1159e1a9409d42d98e420b546db84a105b1167e5528737221515de572837115790c5632d82db00360f2ca2287b30bb6185427a805507520eca0b3c52101b2196c0b383152889059e1d982b90742148406c845702ce0a941258259166a118c22d844d24be0a744c58573062633f459d8d23106a347a2b9cad914ba2b0c0c58aba88c7148418ac5db1979059e14d838d24ce059c0fb85db06d21de499f42d58e420c546db82d905aa174c2314525998633a4672844319a1148615082e7054e096406c8521071a196c29287af0d364cfa292c2a105ce0a9c12c80d90a420e341e583b3074e0612290c25d0cb60f2ca22861509f60ecc1d4868689f7196c16d801b079618ec2bb447f95962ae4567883514b5031e06385210a4a2b9a154c2a908cf084452d43778a6e4c42154cacb15864de45684183a1fe09a416887310d5e436a08ac1290975036606c811503063c54066936d0bf631e2110c37705aa0aa20c1c11507760884152825d03064db478a42efa5ea4dfc124418385b6006c038865f0aa6060a110c0d9022a1b9c14d88d905de167c0688220887f1bcc0604195832a0eb4394848285ff1c5c17f82d5087e48c217fd0db21f20bfc8164463a39e472c82f806123b90af686c902b21ee018486f42a9857a0aa481a82ff225910fe8d0920305fe41fa1f8c5af0d150dde15e908f20360bfc84343158e4236dc86084a109f50b6682c91c12396472486080371d250aa684782d522910a760258d6684434f6c2d08cb9067e117a0b3c2db003610fc37180711c9a0da208acf1501b203341548167076204549c0821d00960fc20b3c3af18f2118c97241158552036406686e705b6006c1e583b107420ae41d48115009a012c11f80ed0442059c152824b04ba096417483dd0aee2cd43908b3507620e9c14e85e5160e26ac4c5837682cf036406680dd0dce09c416d801b05360bd43c48071087a1bb40b3869d08ca129c09082d9062a1c9c16a84c4862b1c1c77e42d98bca0c5458442bda1060b54887411587620adc15480d9019a1b9c16d801b24a617740078dd304960a6c12c825b00620af4076822107620e9c1ef83a105b204541d4846708fe129c4d5876312121eb41bb446787620e8416c80dd04e2113c92f84670dda1cb477e898b16a60c5431685e5098a0172233cb350e4a15ca16cc10907620ea41d393370ec605143d683771356242215ec00f05790aa616d801b077600f406683bb04360ecc05e83a9056e064406c82a905b6006c1e58c79009617ec0e881591ba6096c01880b90a3203641dd80cd18f240540e881cb097617ec6e9829b012e08d422c846705b21a52233c8ab08ce2d4a39ed2030de647fa399c5b90e62436c37990d68e63125c25090ee8bd702e498245b9a10e424c24a908c878b1d6402a405da1f6437c85f9091205643dc01b805c86ef17ac2dc8377053a33f449d8d1e86ef0f141bb44fba182432481090c309f60182396c7250e0e04ec396873101422bfc18a8afa8e631c9c250902321b2433c86b80370b9a4c0a396c72d05aa13140b684a120d51316262913a8e5b1c9c0b684a120451c9e84390910846422a383c7070bd6047c39382d5206a45248988f9322591c9e843901b211213ec70a472593161c1c2f5811f0e43421416a912086ef0ddc67e4717a3420b54856458b8392162c1114713874e06f41db470796ea0c545c2462b82521baa16cc707062a34dc6988b2d0f4e18ac10882d926de2072383cd33169e0dbc68747018e02127424f91cc8e03471c25091da8deb126c88e46ef91562eec379919c8dcf03642f98f148dc71b9c37183dc87e30b6c00d83cb056e0e9c1f880428db3411c162905280c301644828dd5109a0c5c03046b593ea1ad20b3c7ad05b6006c38081670aa5186e30d805481b3036478a43d787ae2fea14ec31518ea0a72345c5b70dd5118e2d3846887b30b6c00d83cb05720e9c1ee80430dc2058a06cc2a101b21a2c1ec82a700e20b6c00d800f087a197c174878304b6097406680eb0db21b6c1d983bb133202b405584628db7154c61946d981d60e1c3c1878904b6033416d801b07961b640de80ad0156010c2318031021a1c2434e46d98cbe096c12c825d05b6006c1e583bb0762095c2a984e508ca13742af8163033a010a36bcb0521020b54883468b819a1a2c9c08c7926da0a8412c825d054e036416d801b07960eec1d8838d0e3e0ae436885df0aed1b46380870700a91a562338ccb19ee33c42218cd688cf0c5465f8cc719922c9c667821108cd1a2e9b6830b0542096415380cd05b6006c1e5868b007a1a541d8468ba6da0c2c1e5868a853b2d5414e8d9e849f1b4412745738ae633fc69a8b2d106a34c2368c6cf04d1093e9149203244246fc127922e8d9f128424f91fa8aeb0b6c00d82e7056e15d2366c3cb0d0d1afe3758054811b023417846bb8c2a0f72270c2c505a2138485846b3a2b60b1c85046af893e4352266c055075a031437540d9899a0a8412c82a701b20f2c381870b03f623dc4a7805481b301c41c684eb01b11aa61d383b081b31a6c06c845e8d370f2c92581850d0b0e9c04880f8899b133406681e51bf2)) (q (ReplayFast.packedGroup 6 0x1d2c05240bd81b223ec1c8805d00ca368c954932f00c609b42d280bd0486204a05ec0d900ca368c02e92a9265e018c13683910b4a4b1c42c818a80cb017406c82db00360f2c066936d11b20bcc3c4877b001e01c400a8065087a02f41d880e3037a31e205ec0bd0322021a05ed2f507121c3204fd3db08bd017629080ef267e1ebc3bc80d500ba05541dd83b3074213840d4405d81aa1484077933f0f661de432d80d900ba0bd40fb86aa80bb0364173852101de4cfc3d78201056e093c31780d5029e1ed43d983cb089a497c484858b030a067c05e81cf06ba05841ab84ef131612342aa84b30276017404e809f098a29e4154873d06fa1a8c5da4185876e159c2b184a71dd90356100814f0a4203bc99f87af0f66196c06c82db00360bbc0c280d4856f0adc186830f15a1061606c82e70a4203bc99f87af0f66053c10082ef05fe1ed43bb83cb089a137c92f84e703090bfe1d383b2830b19a40c283bb0432074c983855d02a23c7c3f685b12609035617a81e903ee03541dd838b025a4c1a177c39111f6113492f898b049f35a42be420188b614820a7c52101de4cfc3d7877907961c4c177814f02aa0cc405a821906960ecc1738ebc829f0bbc29080ef267e1ebc04487b50f66196c06c845b25d2166c0a782f504e60e7c15b8bdd06d631d42738200829f02240778521267e1ebc38982ef08b6166c06c92e90f6a1ddc1e582e7016a359c6e3844d09be086400a925f030a139c136937510b2053c2d285af0b620adc5ee857d1e8611a4317853b1b520e849159145049e41e42f191d885df1484077933f0f5e1c4c3da87b30ef2196c06c853f08b64ba405a81c505fe0bd413982ef03ee3af217fc0d907960b9c021835705fd14fe06c852101de4cfc3d9839108b64ba417fc85905fd02f605e804325fe06fc48444fba80e262a077c0d909f61d5c3a586850a7e15a431d824305b6006c30a83cb0cb6015437184030716216417f83cb2656087407745698796322c62f85a5001e033410e833105ea0d2c78f453f81b213ec3ab874b0a4218ec121861508060e4c42c840305b6006c1e5865b00aa1b8c06c818b85fe2efc5818bbd156a4cac125818a8a430364290452b84ae238a290c8b70af113ee34280d907660eec1d48643275a13ec290830d061e2a9a290c0d90d0a0eec1d983a90c864eb427d85208a4731d45df452181b20bfa27dc65b0796033410d932b00860a1c13683610cee0152270c2e706d10806537820117c1100e32d82db00360f2c3d984f500a90bfe5df831314d90bbe15b8bdd05de0c4c52982e114f10bbe5e98a6f0bf62f4216ac68707210b1e03e826c856f2f8c1898a7a84030adc5eb406189c21acc10085c71da60184462916d22de4584201916a82cf0b1416890b5216e1084858406184021acc0b382c700c203fc82242c78d6608040308ed30db2410c80e90450b7e2312100d09b058e45620b3d03d22c601848b240d981b20b540b3933f0f5e0eca0b3c2d501b2059c954825904ba4cbc03180d103e24da4993865b04e20b6c00d83cb07660ec43d786390e961d843ae843b033e08046a684fb0a3604a417782a706d60e340b2845508ae12ec17f83130a42148c87f8269177614942e58ca518d5148e6978d1b0a4634c2292c49d04d1148625d852123e647f489484991985148625d8cc3090b09a4250919c85ff2ac463a8aa685df07a40f890d085ab03640b392a904ba4cbc0f8865b05b6006c1e582d50f5e337c99f80c508750b5606c8167265e07c417f933f0eee0eb43da865b288a4aa412c806301a20b6c00d83bb255a0b5422a839f06d60a6c55981d109ce1b0c29286b521fe0b1416986cf23710b5606c81672552096499781f1267e1ddc1d692ad0cb651149b4864d071a0a9c17780d9267e1ed43bc865b288a059c99781f704e20b6c00d84cf09de123429584bb03a20b5217fc2ff01b2059c99792a900c6034416d801b077611541cf838705360dac12c825d03e24da4993865b0796115c27384df062a0e9433b84cc862b1b0c4cc87290e461004241855d0a4a43fc1628ab5062a121435285fc85ff0bfc06c81672552096412e932f03e20b6c00d85db09f20eb492980191e9a0cea27cc61106ef1c8c1ee42ff854e0dac06c865b08ae188c0b392a904b24da41e5838d0f661394381868701be4abc3878525090a16b436c82ff01ce0c4c1bb8cc8890b333c1898ab688c71b8437283dc87b314fc5b543b5958e2b842bb8c74862b32fc1898aa885ff0aa41b38e2115ea2bb42b48ad485532b445648acb0e220aa216ccd371a5e34b468d8d31165a148c1da422385b22eea0b3c0d90a42059c11187af267e176c30a82db0036196c1e5874b00aa13d4371875d0ec21a14763845708b6113414e8d450a36494c00b8019006603e41d7820f82ca09c426f84e7041e12145528bbb05b20a6c455881f01ca1ccc55a42d98b3e17a4885420f85b20c4c5bb8d1b1a5e083c69842d994ce2b7c570820f15a5088e3d7933f0bb6185416d801b0cb60f2c3a5805509ea1b8c929838d002a005c00c82a501f2097417383af07b2164422d8222856f08542ca876b1719059e1dd80d90a420c540b382db00360ecc15b8463267e0e9c10c8a5108aa00f43bc8db104e2113414e925f03a60bfc96f84e705b2207c1898cc3199e35b409d8cbe85ff) (q (ReplayFast.packedGroup 6 0x59e2ec81fb0c7d03f60558502818f188437140b38e523c2a043c7af0cf101862ec800b0d8d017604280b6801f02cc03080870f5e19e4038800f056e0cac32b86550aa6119436d86590c9e0dac33e805d09ca13742768dc71cc2031c121925307060a6c00a8019031a0af42c58163044231d402181bf0bc9031e03080b3010e1ebc33c865700e20adc19586550aa6119427684e51cc2371c3c1805d079e060c1eb926516861b5c07e84a1052e0c42059c08700c20adc02e816701661ecc33c86550cb2003c3c187b306560fd422b84e525ca494c00b82fb07660afc20d8909133208ac2ae40b380ba0adc043806100e219e43da82bd10fa0be43bb877902ce0cac17d81f50166031c152820104be0eec1d98999169a083c4eb8219260e06a44788455011e2422107c2e11e7d080602e82b7010e018403882f9018e0a9412581f50cf21ed43bb81670cfa083c1dd8219076608dc4cc8b4d260d031e030805d056e021c03886790f6a23aa059c1f500ba021c0308071056e0bec33c87b5057a21f43bb81670cfa012c05a8fb91b8e02cc0e281cb011602149ba8201042e031c68189d705c20aa2063c05d010e018403882b70cf21ed415e82fb016a1ddc6e38167009602cc0459375042e0be40fa8fb90cfa07140428201054a092c0e5831d202a21f408e820f0b62137c273848b018d085e18982fd042a329c7898c9e818f0ed406386ee841f0af443e89d705c220d4318847e84030ecc97289990b520d4c19d41f580ba021c0308071056e0bec33c877902ce025414e81f504020ecc1d0898b0daa387441c420180ba0adc030807103ea059c14e809505f6262c484864d103e4b7c273831305fa0c0409d41f5810e01840b382b7053a017404a807105f619e43da82bd06d6242428f8e211e7d059e0b3805d056e021c3d9806106560fd433c87830caa060c5d380fd85420a9c07e826e8307005400f82bf123d059e0388167010e01842268ab300ba0adc17c82a10cfa02d40e28201037a07fc49281f7054e19e43bb869282cf017415b808700c20be413882fb089a19f4333809502ce49945a18cef05a60b440fa90de82cf0a8432880b50e2616bc0e28287058a0472030c06100ba0adc5d340c5837a02140ff80150165018604380c50c721d2c3d780610bb63b1c70582b70656017433a80550dc6085c15b832b010e031431c80610bb61ebc7638e0b0e96494c33a80550dc613d402e8457057a005c2268bc30eba1d840198019049e0dac14d838d01b2137c63a816702df04a4982416782ca017415b82bd010e113417d82710a2a059c1d7816f05fa088c64e416f95822b145648f8f1531059e15b8f39041d03161d9805d00c2176c929801727fe005415b832b010e031415293ad0c8a13e4137860f133219dc31340c58766017403085db24a6005c9ff80191d8e382c15b832b010e4eb432284f90b6e266419d83550cee07ea030c2a10496099c153824f04e20adc195808700ba059c3d787610eba1d2c31d863902de113403e83dd04de007c9ff8bc3111a021c33386750d0e0314094838d00c205ec0c1416780ba0adc17d82a706d60a8412780870cee19d42268457057a31d40b380fd07021c3c55389d705fa08349bc8ca682cf0ecc1dd8191275a092c133826f023a036400f802100c6070c0e493ff17861a4c9b981670e460fea0bec17d02f6074a127c08700ba51e415082a70496099c17787af0e9605bc127807d038a06f408e42efa8f20a84125826700ba0adc04383bb076607140de820128f20a841258267089a4eb42b082c5924a07fa15ecca10626387a15bc45b010d09560f581fd01d9093ea01808700ba51e415082a70496099c1dd87af0e9605bc27b4237a74206e42d2811c842f0a9403e82a7054a176c3504201802a0c7414341e982461b142d286ea8317086c0e941858496099c3a587571d4e05820b7c74b0eae03f20b0c07d023904b611b890881fb092c1338359070601c402a40d989ca139c1c640bd8e9a0f12032d46903d20192052c0eb01d2010a043c05d19450206566848280cb3bdc2d7811c80bb019402e80d905b6006c1e585210cb6115c9549369014a020436f87b301fa4cfc0fd870f0e96164c15b824f07661c349bc92af070a085c10a82a881030174290932f03ee07a4032865b27f24aa416d801b01024cfc3bb87af010e0ecc1dd8999025a0d44983408781b2148432d845700ba4da40528081267e1ebc15b824f0a7618bc3bb8065264e0e4c1dd8087017a2acc12192eb0b86169c6a6898b027620e46b6830f013a0af205ed2e903a246cc162918681030174290932f01a207dc0f480652552196c9fc936908ae4c9c16d801b029e02f41d983bb025a4c1c26f84e706d602041a88314829f196c16d801b079603be31c87af0c761d2c06ac6e300a902f606c852100ba4cbc0fb81e903e201949548393076602f44cc835f0cee02a205ec781074a0d92052cbdd061a0c3c565408787660ccc4cc406580ca13b406c806500ba021c6d1932f2552018c13685a5048617c42d883cb017a2acc05280d900ba01940438da325524cbc031861e817b019402e80d9010e368c99780d103ee07a42cd838b02fd021e1e580cd11b208749c082f302de00540de808680cb017406c80651b464aa4997806304da16942d780bd0f66100c12a933e814b) (ReplayFast.packedGroup 6 0x1a4e96c86350522186a248cd13092119366a59174892347d424892008c6b46246a4916e8c3748b48fc84952445182e5b49065092241b228bd1f921e2109490b45158326145a1ebc49b091e460a19dc7810f121e34188410b82160cea13cc27920d10d06212843124390b861708b9c854749fc2698514850b11549834151956a2cac1be8cc080af186c31a4051a5ae41ac2199022805700ac276802b0d3a086422d832b00ae1a6431d86390d26054402882a328f23b1c5e78d2682a31a6434e802b0432116c0a8812f026604d476382a303d6063c18382f883d70f2c17c41518d32015c015869d04322f3c693802b09d61a64305947905460d7a02bc02b02a2015c34e8ec7054604cc097845b07ae0be20a8c05700561a74983821906822f3c0e987150c1605440f5839f110a139c98292e128f209a41518bc080af015c01586a1287a4dea02bc69d0056193409a81330682059422d80570b423bfc1bb40578d861f5c14291e1239a477c8ca90610b8a00ec02b87cc8c9b00ac1cf864c86830a941a045b98b721cc45e590da868300ac34e81cf073e116c1a0469d8d3a0eec015845b06561a6431d86390d261a8615280508d330a9434e869900551a761528f190a4d1a6e547809b16c9026656a809917051a66a1e937b00a10dc655a8cc306e232da34ac62f0d591a4e371937a8d1b30a4636837118791a2e083814a8057115c0154685801e34a20f6c4c903d918c6072906680570a94007863108b60d040fb802b059e3c645cb464da4ce1932336c4470085197e3a380fa8cbb295471b8a848c9f10c48334631854a0984318464d854a116c17c4631854a3c641154187830e3b4a310ca6f14ea298c53d461f8e02445437a9122864b0394192461ba4fa0f9230bca8515260df452a460b84e24d4c13a45a18b42182c217843123b1182e865842d218d0a168ef9195050a41822fecc3b17fe28c462045fb96c2026c54245f39a3e29cc6b745e989a613244fc45bf956a33241be8b3086ef17a42df842d06ed17a68e591d9084247522f2c20714bd061e0c388ca8b7f471c21391c28b5b021405845a1a396471c21990c08b3f0394860437b8b9e0dec1f343d78cb60f5a1b6c36d1e65014e029923e881f1a945d942e185c2304a1bcc439081d01ae01d806a86e700ec022902e86db0dcc593836d16490dce1bc83731969166e259856685df010c05c82ee890b16dc2424197832e14722cac45b1542075c6e9452d8a5a14622c9c1c5037a010a063c789018d162e2d293448a2b1bc4277437f88b6190a1a0cc5f24ce0be2037c06f028109a61a08269093e0dfa1dfd249077e145421090c4898b1c9c262842b0862449219cc00f05163762127c561082d043e6098b0f06f22e72085c10f0216093c19c457d8ac210722bcc3a11565142e3d6870c88c73b7428584628aef075c353456998c6048a2b0c6170c35153e0eb936d154114fe3538cf48a6f1c2496e4527801e2e72292cb7d0a6509861308b03177e0df455a45238d6e01ea290c61d0c321b4228dc3c90dbe07ea28ad2492181142e76e87dd093a48b2281c7ad0cd903561e480d489c3075c9b644c184c6341402a42ef8a161222167c2cf05de309c1b98b12858701546e982c282cf1bfc3828166890b16a431f447f887a0bd2231d201093e47e221dc07d07b910662d28e8c88071e241b443fb87f6100c8b784292131100e2108425213d0fee84e916b085e45ea1fac45b0be500761e2801c80cb0b9c03243eb8a7a149a1ebd4470a9d0dd6007882284f709ec1ba430d8d320c32197c65d065d0cc61e58330879f011ca1143c592360caa1e1c3a10b52169c1f582c0876b18ec31c845b06560f7203ec24b00f90e9e01d8dfe80ff08a403f43918aae22ea0ebc00f03ad0c6618c8a8a870b036c02142d185a22e8214ac3c31ab235545bf8d57052a35721bfc4930a4a47da1bdd27d0c650dde21191d084f709ec133437584ce09f46ee436f84a20dbc216842f1ca90dbe7fd84311c910666013819909810d7e2918bc6864b0b74192435d8852004a1a5c34b204a108c815434b886210948394341a33a12149928268824b15ec5c7812486672eac2b14125824a14dc29c8b86863b0a248c243159cee2ad2122c63b0f5e10ec12286e0814f0a7c05383150549029e14f87af0cfa50f41fa8661014e154a18ac24b04ce1ebc31d863909e619b2189cb1918fe0df462142238f5e092c133822f04450c462318054861f1ecc1fa42d796260b5c58c430d874a0ce2180c09308310bfe05580ad00610bf61628c6885f70eec1a083b285e714242ae42ef86f20db458842d785ae3882170c37b15690b5e58f853b16290b4e3d2879f190d00b601683ba85a30b44623837916390b461bd837f16250b3e5d18b0106de2e7a166d42f090e02ca03ec26700f90b1662b8c4a857b182c5f3429d8e520a7215bc02717850aa619d899c84c3098455a429d8a361474253930484c30dfc1bd8b2684bf2d6c5e9424f878e010a121c2cd05ae42e2120c24106d108de85082cf22b508ae55a8bbf178e0b84581405180a22ad41bd83748447098431c863b048a0352110c74b0d1902460488e4e842f4fcc933420f85720e843718368822b048c08a41eb83d607e40bf4201839614aa0fac17500b906366ad80a48307119403d407980f20dda063c781018d))))) (q (q (q (ReplayFast.packedGroup 6 0x12c05b8089043a4b942d483fa8177013c0bb83810176012c97285a9043a03a4085805d03e6519401640bb89d605dc05d83310d52138205dc4df054208740bb804f0496099c1c0817b06d6139c074940304de0bb42d885f1081e17ac00782fb002602f4134404f89da013c032c21d0485013e10e80ed019a09540278ef705d616bc2d385b70c3a02ec1c0806509b6163c35f40bb843a0f7c6d54065843a03b402780cd1dee169c2db80c927fe025415d80cf01760794273817b0702019436282a124a6006426f8195260a157c088404f89d6013a065cd6d1849013e26f821d01da032c06483df03ca013c0bf82a7009a11d4016404f89ce087407681e504aa05ec1c0804f019e033406480bb08b60eec1d8802d0786121c118835f025908c606780c90abe1d647768e3107e21302096c2cd022309a409682951a0d013e1c0836b043a03b406680cb03ca0954273845b009e0a84118826f036217c4207841915660eec1d88013017a044413441e983d201521e1c5dd0785024e049841a824b0bf4092819118a1103e2d2864887f7340c5e7810b00590f6638e8acc87871d4c2b443b7a77a107a1b3c1d10b260bec3bf87870ec50af61db82bd06cd0ede66c83d919a90d7e2ed835e829f11ac0a7406b80d600ec6f141d58b1a1eda008c1d500210e76116845c86830d0421591ec8463079422e8231046600b21c5c2a1045e11721c4c38921ae43dc21690f087130e248ff842f24550e26219843123f10d9e5b9853d19e50aae63b853118a1090e22d82aa846f2a7411b824315390d7e162888f19ea1a4a10ac36704290c9e1b38327041a2b2a1abc2050bc9085e3d78cbb0ec5036600680d9041f1ebc1ba40d9801a50f427284e7072603640be865b0d660e7410b82f103ee0ecc1e1820e864f0d9c10a8b3c863316e425242d9a0d6418c215902284bf003c4c641ff83ae2f14585409f83ae2c2c1e58054801b00343ae825e801b097c00681ff09d22c2c04f871f27d9027e0eb86cd1615003612f81ff0ec2027c006838105b2137c0bd81d710be2c2c13483cb06320a8412e87570c561a9a18cc3cb0bb6494c00c875702dd027e00681ff05b2097c3b0809f0896135c2c883191d8e09fc09f82a10372092c1c682670d420d5a18cc1a50e960adc17cc26910bd0b6627181ff05b1027e0ff8b0b001a0e3412c809e85b32c2c27386b3013d0b1620c81a50f7a1bac35342739eca517212fc1ff0c85080e10181d3064d085610a846684273ee418e41ff88ae0dac007814e83b3305c60a8bfd183a21d46084191858a1504640417d801e2a0a06fcd450c26523420d40d5801e300a006c00d0e120034276800d01aa1c0c1c4857681ab190c006832b0cea0e240be838908ae003426e84e50e061c549bb86750f661bb41b580550766037c394848301aa045c0078b9d03b20c6416c417d8c7218ec27a86a6829f3bac609400d98be00343008fb9016a4d4c04b8457089a19dc33a8dc7037a072c0e2824d0726139c26f817702de07fc1c5814f0e2a4b8406ac36b0709004e61e8c7518d1003662f800d06561ebc33a86390c761d2c06a838a801b190c9bb836b0c46115c22686770cea09cc17c8d45001a0ecc0c8817d072500361db93730026003412f862107f6145c00782f70672084c2078bb08027003c009427386d60ecc1c9838b09ce037c1ac827306bd0f4e1e883d323c513ce2fa8afa81af07ec06b44918ad615bc2b88d7e87af09fc20d431d80920502151c4e709da1b0a13cc2a309dd003618e800d17062e642978b928027158c13c831d001a004c5c1427984f20fec1458516857b14ec2a38b6e83b3076424884f30579059e0b38fd283b307641eb44f38a6a14a42a08d9a83b3182c30d889b23ca076490543eb8c7213ca18ec3eb063911fe1e2847e8223121c088406583e20192187c5b5061d0bae30c82ea88eb08cc23a462784621aea266c32b08b6266a1e3c3c7099907a63bc81e8841f08c410744f3845e13ca14ec2330c4d06560ce829c822304440ca468180761a02349c485198a1edc35f4631801e3062261c6a50b52440a17bc63121a904e612c82f68263005c2614031827204c401845318a622d92248c3d70d261a6424846db951e0c7c63e46c9801e2b8a175c2eb1ded00be007802e8d570e0468141a9866e1b240aa81a8805f304460d8c15183230740178c0e86430c8455a433b8ef20cea305c60b25b10c86646837d16410c76190831c8d4b3b340c986aa874b0e34352897f09dd0d561aa83a500a90d761848c9080d300e4034431d9ae214c46cd4013863a004c1ae842120450c7614483fa84f309e414b828b208d09e618e82788db3079408e46d7a0a6039485b46d58b1209a22dcc297051641021e4caa501ca16e21c4c3c907111b3e274839288834b6407284408d6b04240f646b381b2139455f46af91c6210c0818105014915a62b486c4870b09a41c246ad86b20e32355d1031d9a16c41fe4385998631d46724357850e0d5c1c246a587020e0c2d5c5ab09dd1a8e1c986a184b20a8234ec44908bd1a5e1508383023919b6183924a88bb11749c0464d811e2f0a06bc64d00a9034e06980d68ccb2dec75642b789064c1415b8acc897f12fc336427f802e09fa326c07d0cc909e613c90488c6b1c7434b402f8a5200ba1ebc63507ae193234cc2910c15) (ReplayFast.packedGroup 6 0xe4426481ed0cfa027a063c84f07d1002e22c800a817f0954018400b89d2040c0bd838d0726002c0a089248017138c2ac81030402031c384840f017e50dc00583b4817f040c0bd827f075e031c38493bd0582072c0a0833f03962cfc34f836b022e4b8c60a8271046e0d1c05f82cb12a200ec02c85e7109614043e68d8b0c121eec3d0820d04e5031e081817b0d0609fc1d785590282080419585910f6207f43c1871b0d160b0400681b90086112c3678e9f01b6177c12c80c683fb15643d881fc84031ec43c38ef303fb00343b1410389d613a42ac845909c6084c0078315077e3052052c1030149069e2e0876282831564116804d09c6069c261810909b605020d3c1cb1d8e0cfc0dc87b10ab23fbc3c38591009a063c0fb83af28e63b1c232868b274216948cd8c850396069c14d83691d3d069e0fb8559233608b42c887b10e1a0d940fb82a50496047414380cd01a20a142b981a719a2182c82d92430b3d07e6962830103a507d67dc81d283df1bb418a89a083d3150c29e8c6883ab151c29e8c80833b361c69540d988b603620ccc1d7288a2c2a0c2c24b04ce08bc29141838d861d1c0f441638c2614120b0c4ab28ad054e43483630d220f72098cc450046116c1648c2e81c731cc1848c04819f00e439a403188b6004401880cf0706008c763813101c6106410d81628263072c35740cf81c600440e7821b019e2084018845b0e161c0c07681530305038e01880110046139409f40c98ef23ada018c023071a00440188ec708b6190c3a587570d420614150409588b6019a018c011004600c409f821b019e0582018c0cf002207941ef8095045a00c40088095009a494c2d3829b019e0f7c01181311e36032415f8dd308060e32064c0230022025478d80cf03ca00b204ac0cf07be079400882a1045e0254018c0e3006231e204ac2a1019e0044011845b02620eec06482e503321a841ac8095017a060e48480668193033c15081e503320d440164031819200c20b1c82102c5031e0638368819f00440118200809f262418484cc8023013c22d80110542033c32187570e96060c0c2c359089e035a0c1c04f08b60694946818503ca062c00882a1019e060c00f802127fe0d0c0164185819e013c22d801101d6190c150818506b215da0c2c183002a0612067c011009e116c35080230c861d2c067838c8333008c1c6418385da09bc2f8853e82c71b641504121980e317463b82ab10ea30d2086c6d509760442027c459009d042e3c1830b26d9013e02780eb01d20044150822f06d6177c08583830e061c2c26e84e5021a096c12e812103a20bfc05c83848243008c1d883bb04ae060c0b1855f033a0292086c023024206f40e88593050e058c086838482430ec4a0183bb0e3e13da027c04f00220a84011924106a20c34067404f83ca0044150810b009e033463c83b1005a0ea4174868682170044011838d0d42013a008c06528f20042059c53d055500460cc801100ca4b942d4804b053608b407480eb03aa12ec05c83bb05f60ecc055815b02b2122c08593730166048404a41d580ca066497285a9009603ac0748ea7014a066c0fa419980221f6c032401180ca4b942d485a700960a6c1168199233611946e9865103aa12ec07480eb03de1354385801083df008c1c681f903de09020fcc0a506a60564055802c83ab01940cc92e50b52012c22c836b03a907d6134863083ab03ac0748ea7014a0e140cdc4cb0bd5066603281d10e9a019402580b701123a9c97285a9014a0ec401683530331057e007802308b6057a033c00f18723a54629406580ca079422d80670bb64a34929818d897600643de8643034a190411086a70c26132450a406780ce05fe10d81619042013a033c3bb00ca0a6c033846502c1019e272875900460e341d883df00ce0e841b4878902c3374c027406780460e341d881e502fe00b2032c1e500ca062c63c821b07be0a6c2c48161076606341c187030e1615740a98eed0a124abc9568067075906361d985890046116c1c681d50b5605fe0eb835482c307940c5829b00460ebc3a680cf0b120e920a9c5611c61019603283b107761c7c067c1d70d0d019622c80230536116c2d583a507422364433404f88b6219a01ec02308b62c6c63e86fb1905008e027803d0046072c12a403d8046013c01e8097015a033c01181f903fa013c0328366819f09241264065812e51e4126403d84aa008e276804f0046072c01e4023843a0194011804f02fe4e242c3800f019d019601e80e9009e05dc2c9403d80ca008e011804f053e0a9c208804d025e058401e815305fd0586027812f0266063401ec39d0715008e22c844f09be05dc0bd8023009e00f41c08161015a3a9c0524161809e139c10e845b18f207940c5819b03ea0ecc2ae87290486058411842438e52032402784e70166121c3f68e3104c616bc1e3423181920afc17585af0b6e1bac16141f5875e155c017419183220bf20f9c34b05b1066e3ac87b6832b419c8f290d523f2357c8fd412d8a2e17dc0cd411199860d7467340cf845e08b413a896880bb116c2a7404f89da017402792e9019e017442c8526819f017402792e908b6017402780e902ee05ec04b824d014a075c55086a9249502ee02481f480bb013c05d82a700960874152824b04ce01740ba80e9019d004e3468012819f)) (q (ReplayFast.packedGroup 6 0x1ee41ff83f2814b067c095812701ee03d40b691f5237a472405285368243035c0e8806b0846004434f8251046a02d411d83190a4d0466008806b0846035c2e88589094e47d41398aa309e2495a089c6050ace157c39584f10c66104c33385828113022494b41058c5e2a8a06bc06b0846109c8fc401180d6108c21391f900d6108c8b8806b084610ac00890d6814b156c2ab81128023012c12881d1202a371c05b8257004603a4044906903ae492c6ba912b02be05b48e4801125d101ae03590e50c460d02035c06b014a02d2061c75f0b3502968f6842d03a2485a035d1ed085a485c052913901d603a406181d100d5030e7e6848d0942125c90f92110d1e0484177406ba3da10b490b80a5001e41c403585ef22f901ae89c85cf008a0f9c425921720e216241e88fcd00d605ac0b691d3018612cc01892e88187116c6728ce716da271422785810cd6046466d88ad01864e9a035d07101ba01ac02c9206814b3f3402481cd043a035c08280a5106d08760e680491f9a0872139c5cd0cfe12647a9888910fe202c46f869511b502ee44f80ba84db17247694215864e15ec10a426584160d5a131c3d507a503e622d80f8815f012405781c1113e09da124c697054d090e3c085e883db07b40b740fd843603f2101c00d0cf107e60e7856683d70814103820914b5061e351838c81f311640f5800f03ae190c1e5802307ea080c0c3801f27f203e438f82d5059e21645cb41878c8607ac1fa8203083203340eb82f5001e061c5af83db004609b4121885903f22e8c5d68ba505a222ca121c1eb03ae0f2c32986a6840707ac1e583db047507ae1ed8615057e2a8400b93b91e0208ea0c3c643030e0ebc9cc41878c86061c1d78dba830f086c4104057a90e141c2db8c010912225c05c4007a25e001c8a68057085a451c2c490372266452c003914d225e061c032c03b0cde32bc1bc81b280af40dc8978007229a015c8a5400780ca001c884800f030e40dc153820301ba317a032c065000e44248a5828b0a4d019675081ea800f51e40038ea126ee01940064007a29640dc89182930bb6003c897818728f2424c07282430b92001a121c4250c82184c89e4203a2960ac48994187a06e061c8a682032126452c6af9132848310c402b40079b16001c1d34203840644f40c3914d206e452c897842300ad080e10191090096116c77f4187830e40dc14b914a830f452c00790370cce09040c3910884830904a3c9092848340dc333914b01ca44bc33d9132840740dc8a58667001e061a0d9c5c9052e351c3234187830e44ca0c6c6130a0e23cc4fb8027091206cc2d487550cee51fa0a5c0592936517209ec6bd0fda11243c08ef882631ed41cd41158f5e18e422d832b0c76003409893a1005619d412582670ec21d2c08a843a8263116c00682a682431a3c0cd40578076015a071c7790f021e240a040d7896a04f205fc45b026102ce678845b1561025605f818d053e13943ab84e30e9608dc3b0802308b6113c20c81a504aa08ec15285db1d8e0fd406b87bd0c82062c10186cb0c264d7c26982c50976052c230800f08b600f404a8b5f016604842c2815f116222b444988730bfa4c7c071418d817e1394271876108b60904121827b0bb63b1c0c68bb884872164120c023045502fe2728023046e02fc1c9423b80620a9a11bc237012e51e411d8031113e093211dc4e5046e008c1c94237a8f22164a3c82a70a4d07be55a81ef183d08c63ad84b30b3a1c549d6860f1b5a08862ec80fb0c2219c210ec02302f205d42d6421389420a02106c5d500720a3411d42018bb2331444786d119f507f602c8de8817705e405d41878b960a440c340cf8b960a4402c80ce83f31b7c28541f59b8e1d841bf41eb8062003202bc66f0b8a003c340859900ad06a63d78c5e829713e4313829d0759050602a80fb277a0fda09cc69103523a22081c6f91d0d002e22b800a80a717440294067865600640108fb90b4500fe20785dd0ac9002e225855900ce1ec4005859108b2138c26b8103079600fc50181f9021a242419584e909d60ebc7dc814103d607f40fa84650ec6052c38c826507ba177c025813925d107d63d8845909c6135c27481030ab2019c0058591079600fc50181f9021a242480a81f483fb13a474f8b3506ed07d61e581d718be1a840c1403f80ce002c2c887b10ab218d43b1803f1cfa07c40fa41eb801616442ac8042828316bc2d393bd08d9010e2348042821b003c60a410388b22c2a033c4570e96112c2ac84e309ae069415b81d708ae1d741d7800b0b2215640b88269021a217c6fc936d1b76010e04881d28017002c27180670c26010c011845307ad010e00580670c26138c2c885590086193420d80171d8e063c10082a703d5010e0338451034a002c223845100860f2c58540438016019c309924709c6164433480430336280c13f841c81b7066c02140678016036c0a0810308b6138403340db8016050408180da82830ebc97f41038ab2072c0eb836f09c6002c3d8810314061ad41c8410389c6002c3d885590206466c32f93bd0896105a081c055199a1644223857d002e063a06dc0db1406138c00587b10ab2075c34283cb264e492c0818055011e1d8c37f83b682074c9c925808f0801036e27187b10ab2036c508930f0e321d8a06dc1d70212138c00587b10e3a) (q (ReplayFast.packedGroup 6 0x2c47c1844f093235ea023c039008e029602481cd096a0ab2023c03904a2089c733804704a2089c733858904fa078c0528e8a83c71284109820d03c6212a13ec251044e399c2c485d3014209fc250821304fa212c25381e38f76078a13fcdc91d3a3a1413b8423000509f605082510ad60a646ac80092015011e2c480a104a239fc7d48fbb094208340238fa2844f00ec0228dc8807309d471980391c2609d40228251094238e414c8e50841b15b42b584a70a0e3622023c26710c60aca01cc2750142395c1138e190072390c2c480471c7a099c435880b0419011e25785071f0100e602382750142395c12884950071089e13a8251044e12bc13e420d84ea09442f08e2d041a370a01cce5b007223d213ec10911c109ee2b7856b1ac509d605082751f2e3ddc7c88d5f1bc909d613e827504a2174c02080a10ade09ec7dd8e07053210fc250849b1eda3a742f08ffc84f7174c1e08041086209ec42588510f7622a471d8fa304fe39ac7d7427f8ada15ac28385891ac909f602080a11f6a402c700827b251e09da13ac2510082399c0508feb04f6212c3dd8fa903c738ec7f240a184a209fc14f85d30142089c02083c1013a399c7e286130c823f942ed8ec91f5237d471d82910f76078a113ce431cce00ec6e140a184a209fc14f80a10ba615bc149800d1c5a394471c843f1b85070e1ec84828143094414f85d30ae215b42b582870c2602740d286430e560a741138459089e38c46c084911aa6198c23d8c5d0a0e02846bd80db1716070c1454227834a15bc0068227089609d42838ff71f5e37ec21f8f60844f117c32684e309ae1644113409d8ae215ac22d827d089a115c6a9809d15b90a1e1438251053e174c1e086430e560a743b08fc8853f09442b8856f0ad63e447bb8de50b8e10fc7a7800d00621164227937717da0a4475c429d8ada15ac1cc842f09362f52100c1d7001e15c42b7856b0c8219143338677099a0a7438e820118b21144638429d8ae215b42b58c5b08a231da14cc025052b4a3c71d428f851e373c14c8ed4851f0a3c1468e0084ff09fc149c5710ad61164227800f18b90a2e24d84a11d210a1e007827c850303e413fc00d28f2003c13e82a718bd09467068fc1202209447708e3b1ce22182128c00f04a209f62b8856b08ae113462e4251801e15c42b58251089e116462e425184a2405c2ed8c8b1e5219043098fdb001e1834435881b11ce0b6c58542758ada15ac63b8aed062e365a128cfc11c1a09d477085710ade01641f9885b0f762194425827d1cba012c7ce85cf0076099c1f28fdb085a4014128936284fb15c42b7805907e61eec42580351f3a09ee2e7832284ef15c42b782b484eb3e7470685d104aa3f02133c4231c81095e2b8856d0c0a108c20588571096272a12ac00f008e15c42b7828900b248fc19483f284a300ec0e68007014a3fc424b8e030f821e4a127c56b1a3e15bc4d2401180220e8a110c00f11b9019e10c8023025e019a067d07b2312033c90540fd81fa31e2104c909021903b602a871d044101be011806f009203b20a5c25d0295025e5af8209040e2a1202bc09700ad03c604b80f0814b025c05240e3812e038a0c6c097031901be04b806e8477025c11d40c5812e031201fc097007d060e04b81828283025c0a04231812e08c2018c0970061066e04b819a81df025c07741ed812e07b2126c097097d092604b824882df025c0b74245812e15f207ec09701f908f604b8520844f025c2f54225812e164a110c097049d087604b82448407025c3534061812e0182100c097062102f604b80bc83f7025c33441f3812e0b1a0f5c0970da106b604b83ea8343025c143418f812e068207dc09701f505ae04b81fa82cf025c0c74085812e0212094c0970251048e04b8122823b025c08e40b9812e02e20afc097121901ee04b807a80ab025c02a40db812e036a0a5cd4108fd04ae21e936c816725c405940798f0201e2093c0970442050a090c0970d0d046e03e82a48233025c100411382f60582082c6910d82101ca2241038cb6384207bc0970eb6059a07ac0770295027e0f5891909e5025e3c8877f013e025c44f824d28f219e41e58866813f03d43c3877f0f1a03dc12a809e81ef1e443bf845b040503d6133824b07960a940158255060903ce59a8023103d03c62ec840701f5039e025941481af01642f6827d1e910296253805680e7077445787ef035901b64c581f302da1312035c58903a2030a034c6910ebe1b1a01cc5d1111221fc40588df020a08f2019c06b084610ac86b80098022174411a806b084609440048033009244ac01c9201001e08f440388c300d2008c056823b06322d7c580811f02322ea201cc06b0846004406b8009006601248959069046a089403480230632003c1138b0f100212cc01c40699b8e035a01cc69f02da47242c4870901ea2ad40818ce48013003c00480110ba201ac2119069007208f440288cf10121f4c40088570242480406b8589096601a48348039046a037418c806d00b2479a034c0b100e6044a004c0110ba201ac2119069007208f409080d7084e0734895920120d200e440487e3014a067c14488090fa6200401c92011f223e34112858901ea31ac7cd800901e203cc25180691116039c07087c681eb12343dd83d502ca05b408d91c90e1213bc25e91e700b2) (ReplayFast.packedGroup 6 0x184012818b02bd02762b6856b0ae236040508025003e354c212843101fe3f542aa809d01ed01860508025003e018407a819702ae109421880ff1faa1d6c0fc4161889a190a0abc01f02c2065c0ab8061037631bc347910309be04fa0ddc01f02c21a3c0cb8f03220505860cb815701ea018408b801f0ae215ac13d8d531ab205840dd87450a3a07c435e84488377045c03080f502ae15ac0cb8d5902c215c46a9827b027a159a0b0c56b003e1a7c3b781df03b61da46e085151ae21fdc5c141578ada15ac07a85711b02018422680691ac903fe0508025084a10bc7e440f580c215c42b7844b08ae01a426b8d4e80d30284012801f084a10c42178fd502c23f22030c0690896018205bcd17083501860348197016e01840d585710ade03d409f84db1a9d03d600f819700d2002c2758b7d07ad01a605b8061035615c42b580691aa501d600f869f0ae2076c3b4856b09be13745a583ed1b0901a605b8061035609ec034801f0ada15ac222844700ea03d450882e31a2103d613d8117003e1a7c3b881db03c21da42b58d0905c649fc288851301f607ec1b58d6f0fd62d1203ac447088a02dc03081ab003e01d450885110a26045c00f869f03b61da42b580fb03f635bc1f68b4480eb02dc03081ab04f6045c00f869f03b61da42b58075099e1b746b783ed09be2d1203ac0b700c206ac2b5811704f6007c34f81db0ed2055c5a283ed09ba35ba030c01f096e007c03a801f016e01842268162818f17643a786770c79018630985d90cca018431e40b78b12007c25c81bb01ea111c22280c7022e00940fd81cd016e03fa0e6c01f0d3e15b40ed87690ad635945a28d090a1a0fb407d8d6e81ff007c43c80690142073401240f5803e21e40348025014201041e885710ade15ac92f85891452354c21880b71f763fac7a28f232016381c07f80f483c7184c04e8532818f007c43c81e305c600942b8856d0ade35f42488551018d078e00f887905c601a405080250ade15ac226844b1ac605840e6c4311f763fac7a281b7818206264408829006d01a6012801f0ada15bc2b58815032e06dc43c8189002e341403484450896113c1718d631b222ba404d8b910aae03ec36140698836169c03441b7804a02dc08681ab81420094218842f1ff9065e25b801e827304e4325407589621a3c03a416d8356152c454885107c505863ad864282bf027422f40c78ae215bc22c844b1712353c04d8ada814300947bb8f911c76216c43280a11efa1eec46285e71bca02dc5b18f96816f007c2ec8613013a1902050c01f0ae23894306834508523c3c7cb8f890bb21d6c65e40379c7609dc70040259c660094709801f1c72370c01d827710c21f5401b816502f63fa47168271051a091c70c40379ca2007c08680371cae10b47258e391b8609dc42e87c10b12173c0128e13096e028472180b709de0b8c40a8e2701831a2407f8478816f007c2b786ed0e1203047164037803e009470984b7006e018429240378eba007a012c037091a007c012884b10fe380c2548e42804b00dc24680251c6500de01b8e50808b15b42b5849d008a173c2168bd8806f00dc7258e391c66127401c40379c6600dc24b8e431ca202862c4801f0d1e38e471d885b10ca011c72b82671c7a12b42838625004e157426487510489011e2c4868f0eb614946d682f30cea03ea01bc0371b8500e614a8af8806f38e471982770f76212c012caf91ca1007e13a8251003e009401b80391c663e2424f8b9b1cf100e601b8025003e09d4128849b05162e6c7254037818e009400f80370076011c5cd801f006e031c01d825102be02841288e9100723a7201bc025003e09d405082510ada15ac7198f971f121ce401b88a5081a153201bc7bb018e09dc7bb4025803e02dc01b8023003e09d405080251c663e5c7c48e79009205b40cb81611f05065e12887390ada15ac72d8883114e15340cf852a82c3008c0b0416d803e00dc01282751c6639e407480eb091a01ba012c02304ea09440b68025093612541458e4b1fbe01240e589f2804b00ec12880391f5e09dc94780248073174c01c416d81423a7405082751cae003c1288ffd0936012407480eb004615b42b7816d1fd627cc25581b701b6319c2408c6482db3ba41284037803e094408b80c7006e05b4145815f839a078c106815e82db031c0cb816d0046116c0508f971f2219bc5994197818e116c00f80a104a2065c7cb8f891e9e127c0188f910ade15ac337829717ee2fbc2688bf2832f09440cb81cd03c608362168fae83c702847dd41cd84ee4a3c1094197806e094408b828b0ba602841f4884b0f7609dc7dd815f84a2174c1f48851115215247d740c7803e02de0508de500520432023c2510ba609d40508e571c9600e621680c70a9100a66fd842d1c0d007e01c81d1008e00e40528e790b1209440508f970b9a15b400f804b1bca3ae401485670e5602dc400880510fe233c7a98f8300ae3df4302800f0c6619bc7c840b784a20a241f04029808e00e40528e7904a2012c75c80a11f2e15b42538f8304e6043200fc0470072029473c82510ada007c2538f831ea6220c43280891e1e18349b18f7c803f16242af85670e3a00e40e680b7003e00a40cb80b50ade15ac075815f0996003c63840b7816e00e20e6c0470072029473c858904a215c42b5808b00ae)))) (q (q (ReplayFast.packedGroup 6 0x1041958075195206640eb812100f61c6438d814a80eb013c020829b00ea066423282f105ea03440ce40758e06075c05e40698082018403481cf08ca5114585806b875e010400593ec80d301840e7846523360ebc0278041010e01a49d088710b520cdc0bd838d06d207dc0ff406980c2073c2328087009e01040bd8d7716150186020800c809f003c0208efa808b043c27682e0808305fc0748225008a010435c8023009e0e340bf80ab015a116c0ac835b0ea61d1c2da85bb078a358402a404f82fe011402086b9202a008c00588590456011e80a82a680830104022817f0eba08da022c17f008a51e43ae80f904760172022c045008305fc05580ad01d20104112801b02b2002c007845b0472053c0858d2a808b006c0bf80e9015602b40228159044901160bf8041008a1adc3d6874703ae0502022c023277a0e3459a810d28da0dda020c1d102fd006e00d800f009d00e626e8c3e806f003c5d68c7d0636310a014c45b03ae08847de8866804b008c587400986d60024102811f004a0c0c29c81dd080900960078c1e8013003c004802314fd00260078b0e800b116c195800500121ac400fc74301e1002600285d90f661bfc0b58644800b116c30087b3001a1c342e086df28f20a9c0f9802a800300047bb803900023afc7da80250052001473f8049014a3ebc0898036800b00a40008fb50012007c0028fa9095201047d7883d0e561d740228fba8083000400f84a90d1e00a438480391d7e00946d680571f76095c7d140298072000475f8fb50012009400f8f5500823ebc25980a51cfe00141ca8fa91002011c02b8857005101060008f551f6a002401c8ebf008239fc24e85e28083007c02084a9021218dc012404180023ed401c8ebf006f3ea4247833880533e8c1338fba801300046f54005892e388c482400388420432000c00500123e0c0008ec90bae09546fa4001800a00240008fc500063fac6fa82770f76231421b8fe48007007c2ee861304010006116800500123e0c00f80011fd6043411884211fbd00062b8856f0b9e108c133800310ae0fcc4258000801300246f2827710c21f2442d886500523e5c3dd88c5086e3e42014c01f0d1e00941408f0f01ae18347778f7d045e522c3098e8f0a22031c03e40098052002400f84a90d1e009436287091ece00dc700886100761f540208fe90346059474b804928ad01060128271258e0a3a014c009003e12a434785c90bce38ec3dd88c50d8a00a437687090bfe0a3c75987c51bbd00e600f9015004900a6012801f0d8a4b1c37682710bfd002600f85c30bba002401b87bb1096272c4778dce8013007c2548029003e1764012900b001210b402b8ff68053007c2ee85d90b4e12a434780251c761eec42580391db60f3c0208fd501164aec95e80290a26111c24e80db1d3a03ac0e083348083009400f842100d63ff201cc01f004a108c216802900d63f22014ce3b10c2202c00f85dd0bb212a401280571d9e1f640144005800a007c0208e79096e00e2020c0611c0622044148005008101860028025003e123401c8e79092601ac7c44039800a118401280a5007203044408829008309dc6f24039822e007c2b6856f0ad63cbc40a810707de0b8c01c942f09d6364201cc025063a39e2002c005091e125c2468461036e009401c803b04ee016443087bb0faa202c462804100c239bc748823300d2012c731829102d23b7c13640698b1209dc3dd884b12a2172401285710ad601a417180a10162026403a8d0c8163007c34f856d03b61da42b58d1109be13745a883ed1b3102862c482770f76179c462801f0b361d6c5b18e9c81330cbc0e3813d049a022c0ad40698b12009400f856d0ade15ac2488d91089a113c07b8d931d3a09fc314808b1b2a280c0584061804a007c2b8856d0ade01240528f3b0466205408383ef02720b8ca1780d31af901060128e97014a3fda01cc0251b9202946fd4005800a212c3dd8036800b15b42b7818908e611c4002859707cd009603485890186009405080410ada15ac01c842f013205b40308e7e81330094050842f00c2026474b8025014210bc020856d0ad605b201cc0611d22030c0508ff700723eba061c0a1003e1234061849d092e3f7c3478faf1fee02640d58e3b0bb221843ea8dfb050623947b040c380c202840128e91085e39fc74b8099814217240128041052a0f92034c09900d2030c00f409980d2009404c845b089a15c42b58b8b1aa6026c56e40998ae215ac07f8d530ad603d407f802500d2113c04c40ff803e03fc0b181aa81eb03d4011844f00d2018405080250ae215ac2488b8b1aa62d2c76b842f023e3a4207ac069004a15ac04ec69b18a101a6030801f0d3e1dc42b681db0ade15ac034809d035635946b18f35049e13746b785f304a5027600f875d02c20272034c09d003e01a43ad816080d3027403080a1004a007c2b6856f0ad6113407a8d911aca10c40348e9d088a055c2ad87450ea2362402a84c91e11055e2b5856d0ade3644269855c81eb027422680f500d2043207ac5570aaa0274226851f0ad6141c96780610142007c34f87730ede1da42b58e9d1f763c2401c8d8d1b1e19cc46b873a813b018405080250ae215b42b58d81013a354c21880f50a0e15542ab8d7b02ae3c2474e4157804a078c00f40f58ae215ac2b68d810326) (ReplayFast.packedGroup 6 0xc409f821b0016252412486c280bb01840044055985a31d4613404f801e07ba017c0250012075c1c681ff04b22ca437480d105e2015430e802e804b00240eb80231f7a00941c681d700123ef40128023001e013c27e800b26da018c153810d01ce13ea012c1d726da00246e9825d078a013c031805d09ca0194005806900120a9c00780231cc2009408680e7089e497c03640658d6e038c0c2405d806208f42a9404f809e00240eb8fbd00460e340eb80091f7a013c007805d0e5e4db4031844f021a497c03280eb131501960eb936d00123ef4027844f24be0434007805d0e5e018c4108065015a02241bb40658012039c153404f809e01760078024809f1394066804f0c6201740a4800903ae3ef4031806508b2003c0928b5f023e116c2b39145259e0d348a18b370cde02fa032c00903ae086c0668dd304b60f1463c82ff017202b4318936d011209a408580fa80bb003c0eb80091f7a303a02bc0cb1831011e0bd84b7027e002c41e4003827e1d9418a8002808b0e5c60540398016190a01bc9851509001e6098c1f08863092001d115223e00e40039121205e00dc8428003021a039414b84252232184c6fe80451296016488b40458006001c890848d031a22aa01ec00916b2190201cc037210a40bc33380e5052e19ec88b40378006001c0fa9120800f0dcc817911f000e21343df8437222d00be1d582c08007000c842911d021a10bc88a4003a23a44540179115223a00dc2268dcd0006446201bd115223a190c005810d016a10842278dcd223100be890842d021900a626f85b2800f173c1f283e70052123400391150862108c2169085223244740458d05184603ec2c49117205e447c311866f00ca06cc0438439016d00a634f848d222a22ac30f84310846421402b9118801300bc01b80090636149a004c009001e00a42748c428053003c037821116f222c4418803d007200a46134039801e00240178595049650a401c4029805200ba01ec00f008900de22d800f184100260178047001e00f40178047001e008c1688b97001e075c017845b154201bc03393f90b2a0174173802300360c6c1688047006e01ac10885f910de30fc07e8b5f01ba01e4004811f10b249fc78d911e80f3134c318406f805e008c22d800f16262c0418d8b1a80cf00bc22d8047006e1654125800f00ce01ac41a8e6c80d7003c70b4067801e2ebc61781731905011e22c802f801e3bea00bcc61162e0df461d4015802a003c18a40158016005438a8017002a002c9d64017802a116c195836b0cea00bc00581270f021b7c15385db2772189c00c82a8802b1ecc33c933f06d619840178017054e177492980150549005e187836b0cc2116c19587b30cf21954a1e802f0016019c0a98105054e494c00b82e5008d019e1b5802f14d61982017c36b08b60cac00582610f66019ca1e8cbb061e198499f8679000a0db432a815d0a8a1a4469e802b005e008419e85790089019e1b582610f66002c1b686df0a3611dc0a1401f89fe18e431d85b1003e140a031c0f926d9013e011813f043601ba00ac01505d9001600287b306e9011e22d832b076601e44ce4043801e035412c868c808305d40bc8085065602ec057806308a900be03e826a801700bc005804118be06a41ba402f8eba00ba005c02f0eba002a000c0010fbd002e10780470086019c0058041009e00bc35c8af7001e0c5410a869f077a01ac18f8e2a80d701042698a8c80cf00bc02386b90086003c18a820f00822bdc00582150d3e310c1de893c809f003c36d404783ae00bc020832b008e17743a987470281011e0eb8043005e1d4c3a38055054e0a840f586ac8087013c3c4802f008e010c0de87470ea6405410c8067054205dc0544067870206c4150404f808600bc80a804709be00bc3a981230e8e01541c083870dd617c415040478086011c0174043808600bc020804f28e602843a9838709ce0cac9de81d7007d013e273804f008600bc05083870ea60e040eb84df0305013e0bd82a680871d7c017c067039e01040218b0b005e013c05387af00ce156c2ab8043001601ac33c81bf0392195c03d811d005501ee355827880d71d84033c02f009e0a9c021804100ce010c035802f009e1d5c3a593b9002a046c13782a480d7010c020832b00d62c2c0eb80ee80d7010c020806788ca021c5854061809a0a9a021c02f00c201ac021808d0141010e021804f005e0264a3c82a680870ebc0358061005e013c020832b00f61194021809105e1010e03083af00d6086497f8c6f011a010c2db80a509ce019c24440a5808201ac030808d02e20be2046c1b9025e04cc18381fa80f701ec0eb808c814308645e781d2811b01ac017804f00820cac0468091a496096c0fb80d1050901ee035821900c200bc02786151b7602440e980759d8e0a9a035c06b0082002c081406b80c201ac10b802f00d60ebc02780a700820cac0058115011a097410e84ee80d31eb40d340618ec22fe4035402f80c200bc035406180822c2c017c3af00c201d4034804f008201ec08a87610c7618e40178675040500be19586e306760e3479a802e80f70ebc030807b010e119432c865b0a3e155c1578ab303b1018603080410d91018603080998f5e313433c407b80f61ebc030837480f7013c00580410536117c9ed8b0a80eb018438183af009e)) (q (ReplayFast.packedGroup 6 0x43400180010079000e00180290775000e226925f001e2d7c1fc8457000e000433380150006005c87b90292172435c303803b06f61cac1dd401796be007404d802300e601bc3d5853d10ee50fa00ac44d24be003c5af83f908ae005404d802300e601bc03283b918490056007844d217200843cb807917fe30ec62182df27d1004e1b883c901e5001e0098007002e04340008015098d005e003804b089a0434000803d001e0fe41c4851f08ae131c015802d16be007400b831309fa160412c88ad13f60112009c06b054d000e0038013033e000c03d401383ae0c7c610845700d20032001c003184201945af811f0a8602441b580130112312469f882b0fe2310c3f492ed0369004e0018c2116be150c048836b002634fc3f78841079a00b4169401396be0dac6ce8c310101000e5af811f0a8612341b580130f52000a009c66716be047c2a1809106d600c404480131a7e310c3f887b10fd24bb461f84d9005e219a018cb5f023e150c1b587a88007012c0018089007e424473090f2805b075c034402980022fe2010c00106e9007e0008678803300041a4401384160132006c04f000f0434004800d000600e40eb8087070e04c41b5800f000d003627680130012003c01c80010262007c235800d17ea311a006c039001e00040048013003e11ac99f879702622fe40eb80190082003415382a5073e051c035824b04ba492c018900f00923d0402a857505721b4ca0d823f105e01d447480c90dee129c02b4019807200040098bf90775004e00981d70012003c4338001288a04c404580610042010402e9307179e0a9c152814700d6092c0e9851f149e22c4418801928360152010c8670002075c010401383ae087c10c801310ce008604383ba803b082c103807c80330c54355846a8027004c0048003054d004e00e8001071e008400087610bb6002400980030eae1d2c76384bb09a6046c92980190052069424540298042004c000847d00ea183c309935f03e2023a00ec4e500270004007800903ae30843188013005200840058b5f011a307c69c8539005a22bc3f78765003900b60078c1d0002002c0078c210f4e2d7c3b2805a8053003c03f401d8e3a000c5ac87570ec206bc08d8181010a1464309812900e9004e00480010006219c009801d04ba0a9200ec00b0002069400088670012000c5ac8627003a07c41cf80470c9600b2009c00316b213b40008cf5090a18fc3f387b702d64f340144005800600e400980050261004e02580090072010c002810d001e002c0e881cb00be05941c084e70546004c0c88057019e118a02fc043001200e4226800500960e346bb892500cd006e00d805e8047008c04e40918046027a033c02300cd023e011869c80c3008c030408d80460992045c02304bd022601185fa810b006c1fe4083804620e2040c023152901fe0118a7e80fb008c547407b8046295203cc023150901d600d83dc80e7008c53e406f80462a22034c00128890196000820e80bb0554006404b804602d2021c023009500fe3168e52806f0004043402789663d049de803e80430004321401fa79e4cfa000c44d08b6199c00186230cea19dc0048271054e2d64035800f021a115c010802500de01b40968b5f003e32f432281d50c06025c0008a8f152a009c3ce84ed09ce015a013c6170a361972000c263001e0bdc6ce86d70b92391c86e902721c608a404180590bce09b4070803b118a232446387bb0ffe1ee403f87d325de5174196846f029a00040d18100803f003c00182a700d600940368b5f08ae19dc33a802b08b60cac00f8115044606b40f4800f008613f420484df088204a40e140218ec2000c0158b59031e17c43c086cb08b6147c007824b0e2a19143098021004e019401b84e509da146c407821508c20b5c6158055069e20cc45a88950b0216f4638403780062d6438a818f0be2147c086800f0dd609641b0806104be00343d1857f09de085445688b90aaa21cc42383cd0bf9009e32286130e2a0434007845b0ace0ccc5af84e5030207c400e806104be3cb401b402180421394273831480431e0422d832b101e159c034805d004e0084142801480df184c3318ead178619140a28027022a07b2036c031002901a63bc84c902dd018e0078c1280bf32242c58417012614b201ec033074500e601186c88063010405040258b420efc309800903ae0a945ac86410c8a19dc226822301da17c406f402388b60094433400d80824c1a001c00d08b6017c22d864300c600c422d80030b82069432187610f5a36e401186130102169c07c806900723b1c134811080730a9c004402388b600c401e40038062008c01c800f0005018e11b81e500c500c60368031001101b63ae845b0231004609d898b1c0a0042028c051204e193c83c4041801205ec03a82a5008204d4099821900460cac0e781b902ce068422a808f041101ae22d804b8096075c6b38fb90cda05f2020c023008101a61e2812a80bb07dc02e4067838a0312032c4d70485018e3ae8094807f08b401f4061801e345202ec1e70335013629c830300e61602024c3b300160ec201cc45b0071011e004804d054e012402380308093012409b804d00120a9c02e818701b22c2a02ec4e50093013402e804902f601840eb86c9001a5112030c18702f9012602e8009009a012401181e5004a) (q (ReplayFast.packedGroup 3 0x94028806d1c0a0af40ca90f5048248ba007c0270dfa1774226801a80170a9c11a807100020824013800100220432003c66700c638840594003800e0014086800f000611340038001002a43dc1c480330a1e435c92f8457217240a401d80d9002e428414d800b255242a441e81d705ba43e40908c0d1d46302a00bc00701b2000487b844d24be42e430382710cce3764029872b0aba141c87684951cd243e200ac44d0002005492f803c802b005421891e7000e09c43339069234a016400b829b064a466200bc27100022cfc8b880e50869005600091b7000601dc0cf8271000241f490680e5006a028c3e781fc8007) (ReplayFast.packedGroup 2 0xe40048003054e01ac0004003800a0006000801908ae0032000c02d00c600041b5845718ea199c059400188ae000c000851f000d000e22b8071006e007c3cb82a70016003c000844d07f2000c27385670aba010402e85070025000e19080830b7e10540a8400180e200dc15384570016003c08680030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33867 : (runProg 6 (evenMask 217) (s33867,get4 s33867 0) p33867).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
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
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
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
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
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
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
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
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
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
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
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
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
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
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h86 h88 h90 h94 h96 h100 h102 h104 h108
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u116 := (R u108 (R u104 (R u100 Z1861 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33867 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3488,Z6697,(R u1 Z3 1)⟩,⟨(R u79 Z757 79),(R Z4592 u102 102),(R (R Z7767 u98 98) u116 116),(R u79 Z757 79)⟩,⟨Z1879,(R (R Z5318 u86 86) u102 102),Z1879,Z1879⟩,⟨(R Z2673 u36 36),(R (R Z6019 u68 68) u116 116),(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u1 Z212 1),Z3699,Z6884,(R u1 Z212 1)⟩,⟨Z978,(R Z4786 u86 86),Z978,Z978⟩,⟨Z2121,(R Z5414 u86 86),Z2121,Z2121⟩,⟨(R u49 Z2921 49),(R Z6136 u99 99),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z429,Z3878,Z7047,Z429⟩,⟨(R u24 Z1187 24),(R Z4921 u86 86),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2315,(R Z5604 u96 96),Z2315,Z2315⟩,⟨Z3101,Z6286,Z3101,Z3101⟩⟩,⟨⟨Z618,Z4246,Z7279,Z618⟩,⟨Z1428,(R Z5160 u102 102),Z1428,Z1428⟩,⟨(R (R Z2476 u40 40) u44 44),Z5828,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3253 127),(R Z6546 u98 98),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3545,(R Z6719 u68 68),(R u65 Z25 65)⟩,⟨(R u79 Z793 79),Z4621,Z7817,(R u79 Z793 79)⟩,⟨Z1929,(R (R (R Z5337 u26 26) u86 86) u90 90),Z1929,Z1929⟩,⟨Z2750,Z6042,Z2750,Z2750⟩⟩,⟨⟨Z267,Z3739,(R Z6914 u116 116),Z267⟩,⟨(R (R (R Z1019 u68 68) u88 88) u116 116),Z4810,(R (R (R Z1019 u68 68) u88 88) u116 116),(R (R (R Z1019 u68 68) u88 88) u116 116)⟩,⟨Z2156,(R Z5460 u96 96),Z2156,Z2156⟩,⟨Z2968,Z6166,Z2968,Z2968⟩⟩,⟨⟨Z474,(R (R Z3996 u26 26) u90 90),Z7116,Z474⟩,⟨(R u24 Z1203 24),(R (R Z4952 u26 26) u90 90),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2349,(R (R Z5722 u96 96) u102 102),Z2349,Z2349⟩,⟨(R u127 Z3162 127),(R Z6340 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z676,(R Z4308 u86 86),Z7397,Z676⟩,⟨(R u94 Z1478 94),(R Z5196 u86 86),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2522 49),Z5870,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3269 63),(R Z6570 u99 99),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3615,(R (R Z6754 u68 68) u98 98),(R u1 Z42 1)⟩,⟨(R (R Z911 u86 86) u90 90),Z4692,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R Z2001 u40 40),(R (R Z5368 u86 86) u96 96),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6078,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z309 15),Z3773,(R Z6972 u98 98),(R u15 Z309 15)⟩,⟨(R Z1074 u86 86),(R Z4838 u96 96),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2204,(R (R (R Z5534 u26 26) u90 90) u96 96),Z2204,Z2204⟩,⟨(R Z3013 u90 90),(R Z6200 u99 99),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R Z509 u90 90),(R (R Z4068 u26 26) u90 90),Z7162,(R Z509 u90 90)⟩,⟨Z1341,(R Z5010 u96 96),Z1341,Z1341⟩,⟨Z2365,(R Z5747 u96 96),Z2365,Z2365⟩,⟨(R Z3203 u30 30),(R Z6440 u116 116),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z708,(R (R Z4389 u26 26) u90 90),(R (R Z7643 u98 98) u99 99),Z708⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5228 u26 26) u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2540 113),(R Z5954 u68 68),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3324,(R Z6599 u99 99),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3651,(R Z6828 u68 68),(R u1 Z104 1)⟩,⟨Z952,Z4748,Z952,Z952⟩,⟨Z2083,(R Z5395 u86 86),Z2083,Z2083⟩,⟨(R u127 Z2850 127),Z6102,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u24 Z359 24),Z3843,Z7010,(R u24 Z359 24)⟩,⟨(R u24 Z1135 24),Z4885,(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨(R u108 Z2278 108),(R (R Z5566 u26 26) u90 90),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3056 127),Z6231,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4160,(R Z7217 u98 98),(R u79 Z557 79)⟩,⟨Z1387,(R (R Z5077 u86 86) u96 96),Z1387,Z1387⟩,⟨Z2397,(R Z5802 u102 102),Z2397,Z2397⟩,⟨(R u94 Z3223 94),Z6479,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u15 Z737 15),Z4452,Z7687,(R u15 Z737 15)⟩,⟨(R Z1733 u36 36),(R Z5266 u96 96),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2594,(R Z5984 u68 68),Z2594,Z2594⟩,⟨Z3417,Z6660,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3495,(R Z6702 u116 116),(R u1 Z9 1)⟩,⟨(R u15 Z761 15),(R Z4598 u102 102),(R Z7783 u99 99),(R u15 Z761 15)⟩,⟨Z1891,(R Z5324 u86 86),Z1891,Z1891⟩,⟨(R u49 Z2712 49),(R Z6024 u68 68),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3706,(R Z6892 u99 99),(R u65 Z226 65)⟩,⟨(R u24 Z982 24),(R Z4791 u86 86),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2134,(R (R Z5418 u26 26) u90 90),Z2134,Z2134⟩,⟨(R u49 Z2932 49),Z6146,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3882,Z7052,(R u65 Z441 65)⟩,⟨(R u24 Z1191 24),Z4934,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2327,(R Z5621 u102 102),Z2327,Z2327⟩,⟨(R u108 Z3113 108),Z6302,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4270 u86 86) u96 96),Z7289,(R u15 Z633 15)⟩,⟨(R (R Z1441 u90 90) u96 96),Z5166,(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,⟨(R u108 (R u104 Z2491 104) 108),Z5843,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨(R u127 Z3257 127),(R Z6555 u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3555,(R (R Z6728 u68 68) u116 116),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4633,Z7842,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1933,(R Z5345 u86 86),Z1933,Z1933⟩,⟨Z2767,Z6052,Z2767,Z2767⟩⟩,⟨⟨Z272,Z3746,(R Z6929 u116 116),Z272⟩,⟨Z1023,(R (R (R Z4817 u26 26) u90 90) u102 102),Z1023,Z1023⟩,⟨(R u108 Z2165 108),Z5489,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z2987 u26 26),Z6174,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4016 u102 102),(R Z7133 u98 98),(R Z483 u26 26)⟩,⟨Z1248,(R (R (R Z4970 u26 26) u90 90) u102 102),Z1248,Z1248⟩,⟨Z2353,(R Z5729 u96 96),Z2353,Z2353⟩,⟨(R u127 Z3166 127),Z6347,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z686,Z4320,(R Z7452 u98 98),Z686⟩,⟨(R u94 Z1482 94),(R Z5201 u86 86),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2527 113),Z5882,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3273 63),(R Z6579 u99 99),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3620,(R (R Z6761 u68 68) u116 116),(R u65 Z66 65)⟩,⟨(R (R Z915 u86 86) u90 90),Z4712,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R Z2029 u99 99),(R (R Z5372 u86 86) u96 96),(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨Z2806,Z6086,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z328 79),Z3799,(R Z6979 u116 116),(R u79 Z328 79)⟩,⟨(R u24 Z1080 24),(R Z4854 u96 96),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u108 Z2218 108),(R (R (R Z5538 u26 26) u90 90) u96 96),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z3017 u90 90),Z6211,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4086 u102 102),(R Z7170 u116 116),(R u15 Z518 15)⟩,⟨Z1362,(R Z5028 u102 102),Z1362,Z1362⟩,⟨Z2369,(R Z5751 u96 96),Z2369,Z2369⟩,⟨Z3211,Z6446,Z3211,Z3211⟩⟩,⟨⟨(R u94 Z713 94),(R (R Z4397 u26 26) u90 90),(R (R Z7649 u98 98) u116 116),(R u94 Z713 94)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5232 u26 26) u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2544 49),(R Z5959 u68 68),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3328,Z6615,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z162,Z3668,(R (R (R Z6845 u68 68) u98 98) u116 116),Z162⟩,⟨Z965,(R Z4768 u86 86),Z965,Z965⟩,⟨Z2089,(R Z5399 u86 86),Z2089,Z2089⟩,⟨Z2860,Z6110,Z2860,Z2860⟩⟩,⟨⟨(R u104 Z383 104),Z3858,Z7015,(R u104 Z383 104)⟩,⟨Z1168,Z4890,Z1168,Z1168⟩,⟨(R u108 (R u100 Z2285 100) 108),(R (R Z5571 u26 26) u90 90),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u127 Z3063 127),Z6246,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z573,(R Z4190 u86 86),Z7236,Z573⟩,⟨Z1393,(R (R (R Z5104 u26 26) u90 90) u96 96),Z1393,Z1393⟩,⟨Z2401,(R Z5809 u102 102),Z2401,Z2401⟩,⟨(R u63 Z3235 63),(R Z6484 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4478 u102 102),(R Z7742 u98 98),(R u79 Z744 79)⟩,⟨Z1737,(R Z5282 u102 102),Z1737,Z1737⟩,⟨(R u49 Z2598 49),(R (R Z5994 u68 68) u99 99),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3434,Z6666,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3503,(R Z6707 u116 116),(R u1 Z15 1)⟩,⟨(R u15 Z765 15),(R Z4605 u102 102),(R Z7805 u116 116),(R u15 Z765 15)⟩,⟨Z1896,(R (R (R Z5328 u26 26) u86 86) u90 90),Z1896,Z1896⟩,⟨(R u113 Z2731 113),Z6030,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3718,Z6899,(R u65 Z237 65)⟩,⟨Z986,(R Z4796 u86 86),Z986,Z986⟩,⟨Z2142,(R (R Z5424 u26 26) u90 90),Z2142,Z2142⟩,⟨(R u113 Z2947 113),Z6155,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3922,Z7067,(R u65 Z450 65)⟩,⟨(R u24 Z1195 24),(R Z4939 u86 86),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2338,Z5643,Z2338,Z2338⟩,⟨(R u63 Z3127 63),(R Z6312 u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4292 u86 86),(R Z7340 u116 116),(R u79 Z647 79)⟩,⟨(R Z1445 u96 96),Z5179,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u108 (R u104 Z2498 104) 108),Z5853,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨(R u127 Z3261 127),(R (R Z6559 u98 98) u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3575,(R (R Z6738 u68 68) u98 98),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4653,(R Z7852 u116 116),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1943,(R Z5350 u86 86),Z1943,Z1943⟩,⟨Z2774,(R Z6062 u98 98),Z2774,Z2774⟩⟩,⟨⟨(R Z295 u102 102),Z3760,(R Z6936 u98 98),(R Z295 u102 102)⟩,⟨Z1044,(R (R Z4822 u26 26) u90 90),Z1044,Z1044⟩,⟨Z2172,Z5506,Z2172,Z2172⟩,⟨Z2992,Z6186,Z2992,Z2992⟩⟩,⟨⟨Z492,Z4032,(R Z7143 u99 99),Z492⟩,⟨(R Z1260 u26 26),(R (R Z4975 u26 26) u90 90),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2357,(R Z5734 u96 96),Z2357,Z2357⟩,⟨Z3185,(R Z6412 u98 98),Z3185,Z3185⟩⟩,⟨⟨(R Z695 u30 30),Z4344,Z7467,(R Z695 u30 30)⟩,⟨(R (R u94 (R (R Z1547 u86 86) u90 90) 94) u96 96),(R Z5206 u86 86),(R (R u94 (R (R Z1547 u86 86) u90 90) 94) u96 96),(R (R u94 (R (R Z1547 u86 86) u90 90) 94) u96 96)⟩,⟨(R u113 Z2531 113),(R Z5914 u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3293 127),(R Z6588 u99 99),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨Z88,Z3637,(R Z6777 u68 68),Z88⟩,⟨Z935,Z4733,Z935,Z935⟩,⟨(R u104 Z2064 104),(R (R Z5386 u86 86) u102 102),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u63 Z2820 63),(R Z6091 u116 116),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3816,(R Z6993 u98 98),(R u79 Z340 79)⟩,⟨(R u24 Z1088 24),(R Z4858 u96 96),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u108 Z2269 108),(R (R (R Z5552 u26 26) u90 90) u102 102),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u63 Z3024 63),Z6220,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4100,(R Z7178 u98 98),(R u79 Z539 79)⟩,⟨Z1369,Z5047,Z1369,Z1369⟩,⟨Z2378,(R Z5791 u102 102),Z2378,Z2378⟩,⟨Z3215,(R Z6456 u98 98),Z3215,Z3215⟩⟩,⟨⟨(R u94 Z717 94),(R (R Z4410 u26 26) u90 90),Z7663,(R u94 Z717 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5247 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2548 49),(R Z5964 u68 68),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3355,(R Z6620 u116 116),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3675,(R (R Z6860 u68 68) u116 116),(R Z167 u36 36)⟩,⟨Z970,(R Z4775 u102 102),Z970,Z970⟩,⟨Z2104,(R Z5404 u86 86),Z2104,Z2104⟩,⟨(R u24 Z2877 24),Z6120,(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u1 Z408 1),Z3863,(R Z7031 u116 116),(R u1 Z408 1)⟩,⟨(R Z1177 u88 88),Z4897,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2295,(R (R Z5581 u26 26) u90 90),Z2295,Z2295⟩,⟨Z3082,(R Z6256 u98 98),Z3082,Z3082⟩⟩,⟨⟨(R Z588 u44 44),(R Z4209 u96 96),(R (R Z7254 u98 98) u116 116),(R Z588 u44 44)⟩,⟨Z1401,(R (R Z5112 u26 26) u90 90),Z1401,Z1401⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5813 u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3242 63),Z6490,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4512,(R Z7747 u98 98),(R u79 Z748 79)⟩,⟨(R Z1786 u36 36),Z5296,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2635 113),(R Z6000 u68 68),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3454,Z6671,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3519,Z6712,(R u65 Z21 65)⟩,⟨(R u79 Z785 79),(R Z4612 u102 102),Z7813,(R u79 Z785 79)⟩,⟨(R Z1919 u102 102),(R (R (R Z5333 u26 26) u86 86) u90 90),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2739 113),Z6035,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z261,Z3733,(R Z6907 u98 98),Z261⟩,⟨Z990,(R Z4802 u96 96),Z990,Z990⟩,⟨Z2146,Z5440,Z2146,Z2146⟩,⟨(R u113 Z2956 113),(R Z6160 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z460,(R Z3987 u86 86),Z7110,Z460⟩,⟨(R u24 Z1199 24),(R Z4948 u86 86),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2344,(R (R Z5717 u96 96) u102 102),Z2344,Z2344⟩,⟨(R u127 Z3151 127),Z6328,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4301 u86 86),(R (R Z7359 u98 98) u116 116),(R u79 Z658 79)⟩,⟨Z1465,Z5189,Z1465,Z1465⟩,⟨(R u49 Z2514 49),Z5864,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3265 63),(R Z6564 u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3591,(R Z6748 u68 68),(R u1 Z38 1)⟩,⟨Z887,Z4672,Z887,Z887⟩,⟨Z1977,(R (R (R Z5364 u86 86) u96 96) u102 102),Z1977,Z1977⟩,⟨Z2781,(R Z6067 u99 99),Z2781,Z2781⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3764,(R Z6943 u116 116),(R (R Z299 u86 86) u102 102)⟩,⟨Z1064,(R Z4827 u96 96),Z1064,Z1064⟩,⟨Z2181,(R (R Z5518 u26 26) u90 90),Z2181,Z2181⟩,⟨Z3003,(R Z6195 u98 98),Z3003,Z3003⟩⟩,⟨⟨Z503,Z4054,(R Z7149 u116 116),Z503⟩,⟨(R Z1283 u90 90),Z4989,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2361,(R Z5740 u96 96),Z2361,Z2361⟩,⟨Z3194,Z6434,Z3194,Z3194⟩⟩,⟨⟨(R u94 Z703 94),Z4360,Z7488,(R u94 Z703 94)⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),Z5215,(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨(R u113 Z2535 113),Z5930,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3317,(R Z6594 u99 99),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3644,(R (R Z6819 u68 68) u98 98),(R u1 Z92 1)⟩,⟨Z948,(R (R Z4737 u26 26) u90 90),Z948,Z948⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z5391 u86 86),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u127 Z2840 127),Z6096,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3829,(R Z6999 u98 98),(R u79 Z346 79)⟩,⟨(R Z1101 u30 30),(R Z4874 u102 102),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u108 Z2274 108),(R (R (R Z5558 u26 26) u90 90) u102 102),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3045 127),Z6226,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4136 u26 26) u90 90),(R Z7193 u99 99),(R u79 Z550 79)⟩,⟨Z1376,(R Z5062 u96 96),Z1376,Z1376⟩,⟨Z2390,(R Z5798 u102 102),Z2390,Z2390⟩,⟨(R u94 Z3219 94),Z6462,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4434 u102 102),Z7683,(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5262 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2572 113),(R Z5978 u68 68),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3375,Z6626,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3684,(R Z6879 u68 68),(R u1 Z201 1)⟩,⟨Z974,Z4782,Z974,Z974⟩,⟨Z2109,(R Z5409 u86 86),Z2109,Z2109⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6131 u98 98),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u1 Z421 1),Z3873,(R Z7035 u116 116),(R u1 Z421 1)⟩,⟨(R u24 Z1183 24),(R (R Z4907 u26 26) u90 90),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2304,(R Z5587 u96 96),Z2304,Z2304⟩,⟨(R Z3095 u44 44),Z6272,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u108 Z604 108),Z4230,(R Z7263 u99 99),(R u108 Z604 108)⟩,⟨Z1411,(R Z5142 u96 96),Z1411,Z1411⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5818,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3249 127),(R (R Z6536 u98 98) u99 99),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4546 u96 96),(R (R Z7763 u98 98) u116 116),(R u79 Z752 79)⟩,⟨Z1871,Z5310,Z1871,Z1871⟩,⟨Z2665,(R Z6014 u68 68),Z2665,Z2665⟩,⟨Z3460,(R Z6692 u116 116),Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3489,Z6698,(R u1 Z4 1)⟩,⟨Z758,(R Z4593 u102 102),(R Z7768 u98 98),Z758⟩,⟨Z1885,(R Z5320 u86 86),Z1885,Z1885⟩,⟨Z2700,(R (R Z6020 u68 68) u116 116),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z213 1),Z3701,Z6885,(R u1 Z213 1)⟩,⟨Z979,(R Z4787 u86 86),Z979,Z979⟩,⟨Z2130,(R Z5415 u86 86),Z2130,Z2130⟩,⟨(R u49 Z2927 49),Z6138,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3879,Z7049,(R u65 Z434 65)⟩,⟨(R u24 Z1188 24),(R (R Z4923 u26 26) u90 90),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2318,(R Z5605 u96 96),Z2318,Z2318⟩,⟨(R u108 Z3107 108),Z6288,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4260 u26 26) u86 86) u90 90),Z7282,(R u15 Z621 15)⟩,⟨Z1429,(R Z5161 u102 102),Z1429,Z1429⟩,⟨(R Z2477 u44 44),Z5832,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3254 127),(R Z6547 u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3546,(R (R Z6721 u68 68) u98 98),(R u65 Z26 65)⟩,⟨(R Z810 u96 96),Z4624,(R Z7837 u116 116),(R Z810 u96 96)⟩,⟨Z1930,(R (R (R Z5338 u26 26) u86 86) u90 90),Z1930,Z1930⟩,⟨Z2753,Z6044,Z2753,Z2753⟩⟩,⟨⟨Z268,Z3741,Z6915,Z268⟩,⟨(R (R Z1020 u68 68) u116 116),Z4811,(R (R Z1020 u68 68) u116 116),(R (R Z1020 u68 68) u116 116)⟩,⟨(R Z2157 u44 44),(R Z5461 u96 96),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2976,Z6168,Z2976,Z2976⟩⟩,⟨⟨(R Z480 u26 26),Z4000,Z7117,(R Z480 u26 26)⟩,⟨(R u24 Z1204 24),(R Z4955 u96 96),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2350,(R (R Z5723 u96 96) u102 102),Z2350,Z2350⟩,⟨(R u127 Z3163 127),Z6343,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z678,(R (R Z4314 u26 26) u90 90),Z7432,Z678⟩,⟨(R u94 Z1479 94),(R (R Z5197 u86 86) u96 96),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2524 49),Z5872,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3270 63),(R Z6571 u99 99),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3616,(R Z6756 u68 68),(R u1 Z43 1)⟩,⟨(R (R Z912 u86 86) u90 90),Z4696,(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨(R Z2002 u40 40),(R (R Z5369 u86 86) u96 96),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6079,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z315 15),Z3774,(R Z6973 u99 99),(R u15 Z315 15)⟩,⟨Z1075,(R (R Z4850 u96 96) u102 102),Z1075,Z1075⟩,⟨(R Z2210 u44 44),(R (R (R Z5535 u26 26) u90 90) u96 96),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3014 u90 90),Z6202,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R Z510 u90 90),Z4072,(R Z7167 u116 116),(R Z510 u90 90)⟩,⟨Z1343,(R Z5024 u102 102),Z1343,Z1343⟩,⟨Z2366,(R Z5748 u96 96),Z2366,Z2366⟩,⟨Z3208,Z6442,Z3208,Z3208⟩⟩,⟨⟨(R u94 Z709 94),(R (R Z4392 u26 26) u90 90),(R Z7644 u98 98),(R u94 Z709 94)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5229 u26 26) u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2541,(R Z5955 u68 68),Z2541,Z2541⟩,⟨Z3325,(R Z6600 u99 99),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3661,(R (R Z6840 u68 68) u98 98),(R u65 Z126 65)⟩,⟨Z960,Z4751,Z960,Z960⟩,⟨Z2084,(R Z5396 u86 86),Z2084,Z2084⟩,⟨(R u127 Z2852 127),Z6103,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z364,Z3847,Z7012,Z364⟩,⟨(R u24 Z1136 24),Z4886,(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨(R u108 (R u100 Z2279 100) 108),(R (R Z5567 u26 26) u90 90),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨(R u127 Z3057 127),Z6232,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z562,Z4164,(R Z7218 u99 99),Z562⟩,⟨Z1389,(R Z5083 u86 86),Z1389,Z1389⟩,⟨(R Z2398 u102 102),(R Z5803 u102 102),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3224,Z6480,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z741 15),Z4456,(R (R Z7733 u98 98) u99 99),(R u15 Z741 15)⟩,⟨(R Z1734 u36 36),(R Z5267 u96 96),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2595 49),(R (R Z5990 u68 68) u98 98),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3418,(R Z6662 u116 116),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3496,(R Z6703 u116 116),(R u1 Z10 1)⟩,⟨(R u15 Z762 15),(R Z4600 u102 102),(R Z7793 u99 99),(R u15 Z762 15)⟩,⟨Z1892,(R Z5325 u86 86),Z1892,Z1892⟩,⟨(R u49 Z2717 49),(R Z6026 u68 68),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3707,Z6893,(R u65 Z227 65)⟩,⟨(R u24 Z983 24),(R Z4792 u86 86),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2135,(R (R Z5419 u26 26) u90 90),Z2135,Z2135⟩,⟨(R u113 Z2940 113),Z6147,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3883,(R Z7058 u98 98),(R u65 Z446 65)⟩,⟨(R u24 Z1192 24),Z4935,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2328,(R Z5623 u102 102),Z2328,Z2328⟩,⟨(R u108 Z3116 108),Z6304,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4271 u86 86) u96 96),(R Z7290 u116 116),(R u15 Z634 15)⟩,⟨(R (R Z1442 u90 90) u96 96),Z5168,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u108 Z2493 108),Z5844,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 Z3258 127),(R Z6556 u98 98),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3559,(R Z6729 u68 68),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4636,(R Z7849 u116 116),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1934,(R Z5346 u86 86),Z1934,Z1934⟩,⟨Z2768,Z6054,Z2768,Z2768⟩⟩,⟨⟨Z275,Z3756,Z6930,Z275⟩,⟨Z1025,(R (R Z4818 u26 26) u90 90),Z1025,Z1025⟩,⟨(R u108 Z2166 108),Z5499,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z2989 u26 26),Z6176,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R Z484 u26 26),Z4020,(R (R Z7134 u98 98) u116 116),(R Z484 u26 26)⟩,⟨Z1251,(R (R Z4971 u26 26) u90 90),Z1251,Z1251⟩,⟨Z2354,(R Z5730 u96 96),Z2354,Z2354⟩,⟨Z3177,Z6348,Z3177,Z3177⟩⟩,⟨⟨Z689,(R Z4327 u96 96),(R Z7459 u99 99),Z689⟩,⟨Z1491,(R Z5203 u86 86),Z1491,Z1491⟩,⟨(R u113 Z2528 113),Z5886,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3274 63),(R Z6580 u99 99),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3632,(R Z6762 u68 68),(R u65 Z67 65)⟩,⟨Z917,Z4716,Z917,Z917⟩,⟨(R u104 (R u100 Z2061 100) 104),(R (R Z5383 u86 86) u102 102),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u63 Z2811 63),Z6087,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z331 79),Z3800,Z6980,(R u79 Z331 79)⟩,⟨Z1082,(R Z4855 u96 96),Z1082,Z1082⟩,⟨(R u108 Z2219 108),(R (R (R Z5539 u26 26) u90 90) u96 96),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3018,Z6212,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z519 15),(R Z4088 u102 102),(R Z7171 u116 116),(R u15 Z519 15)⟩,⟨Z1363,Z5032,Z1363,Z1363⟩,⟨Z2370,(R Z5752 u96 96),Z2370,Z2370⟩,⟨(R u94 Z3212 94),Z6448,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u94 Z714 94),(R (R Z4401 u26 26) u90 90),(R Z7650 u98 98),(R u94 Z714 94)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5236 u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2545 49),(R Z5960 u68 68),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3351,Z6616,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3670,(R (R Z6846 u68 68) u98 98),(R Z163 u36 36)⟩,⟨Z966,Z4769,Z966,Z966⟩,⟨Z2095,(R Z5400 u86 86),Z2095,Z2095⟩,⟨(R u24 Z2863 24),Z6112,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u104 Z394 104),Z3859,Z7023,(R u104 Z394 104)⟩,⟨Z1171,Z4891,Z1171,Z1171⟩,⟨(R u108 (R u100 Z2286 100) 108),(R (R Z5572 u26 26) u90 90),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨Z3068,Z6248,Z3068,Z3068⟩⟩,⟨⟨Z576,(R Z4192 u86 86),(R Z7249 u98 98),Z576⟩,⟨Z1394,(R (R (R Z5106 u26 26) u90 90) u102 102),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5810 u102 102),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3237 63),Z6486,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4480 u102 102),(R Z7744 u98 98),(R u79 Z745 79)⟩,⟨Z1782,(R Z5284 u102 102),Z1782,Z1782⟩,⟨(R u49 Z2607 49),(R (R Z5995 u68 68) u99 99),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3437,Z6667,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3505,(R Z6708 u116 116),(R u1 Z18 1)⟩,⟨(R u15 Z766 15),(R Z4608 u102 102),Z7806,(R u15 Z766 15)⟩,⟨Z1897,(R (R (R (R Z5329 u26 26) u86 86) u90 90) u96 96),Z1897,Z1897⟩,⟨(R u113 Z2732 113),Z6031,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3719,Z6900,(R u65 Z238 65)⟩,⟨(R u24 Z987 24),(R Z4797 u86 86),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2143,(R (R Z5427 u26 26) u90 90),Z2143,Z2143⟩,⟨(R u113 Z2952 113),Z6156,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3982,Z7080,(R u65 Z452 65)⟩,⟨(R u24 Z1196 24),(R (R Z4941 u86 86) u96 96),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2339,Z5647,Z2339,Z2339⟩,⟨(R u63 Z3128 63),(R Z6314 u99 99),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4296 u86 86),Z7341,(R u79 Z648 79)⟩,⟨(R (R Z1446 u90 90) u96 96),Z5183,(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨(R u49 Z2509 49),Z5857,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3262 127),(R (R Z6560 u98 98) u116 116),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨Z35,Z3578,(R Z6742 u68 68),Z35⟩,⟨(R u113 (R u65 Z857 65) 113),Z4656,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1944,(R Z5351 u86 86),Z1944,Z1944⟩,⟨Z2775,(R Z6063 u98 98),Z2775,Z2775⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3761,(R Z6937 u99 99),(R (R Z296 u86 86) u102 102)⟩,⟨Z1046,(R (R Z4823 u26 26) u90 90),Z1046,Z1046⟩,⟨(R u108 Z2174 108),Z5507,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2994,Z6187,Z2994,Z2994⟩⟩,⟨⟨Z496,Z4036,(R Z7144 u99 99),Z496⟩,⟨Z1274,(R (R Z4976 u26 26) u90 90),Z1274,Z1274⟩,⟨Z2358,(R Z5735 u96 96),Z2358,Z2358⟩,⟨Z3188,(R Z6414 u99 99),Z3188,Z3188⟩⟩,⟨⟨(R Z696 u30 30),Z4348,Z7484,(R Z696 u30 30)⟩,⟨(R (R u94 (R (R Z1548 u86 86) u90 90) 94) u96 96),(R Z5207 u86 86),(R (R u94 (R (R Z1548 u86 86) u90 90) 94) u96 96),(R (R u94 (R (R Z1548 u86 86) u90 90) 94) u96 96)⟩,⟨(R u113 Z2532 113),(R Z5915 u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3295 127),(R (R Z6590 u99 99) u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3639,(R Z6789 u68 68),(R u1 Z89 1)⟩,⟨Z939,Z4734,Z939,Z939⟩,⟨(R u104 Z2065 104),(R (R Z5387 u86 86) u102 102),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u63 Z2826 63),(R Z6092 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3817,(R Z6995 u98 98),(R u79 Z341 79)⟩,⟨(R u24 Z1089 24),(R Z4869 u102 102),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R u108 (R u100 Z2270 100) 108),(R (R (R Z5554 u26 26) u90 90) u102 102),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u63 Z3025 63),(R Z6222 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4112,(R Z7185 u116 116),(R u79 Z543 79)⟩,⟨Z1370,Z5050,Z1370,Z1370⟩,⟨Z2380,(R Z5792 u102 102),Z2380,Z2380⟩,⟨(R u94 Z3216 94),(R Z6458 u99 99),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨Z719,(R (R Z4412 u26 26) u90 90),(R Z7664 u116 116),Z719⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5259 u96 96) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2549 49),(R Z5966 u68 68),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3357,Z6622,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z194,Z3680,(R Z6861 u68 68),Z194⟩,⟨(R u24 Z971 24),Z4777,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2105,(R Z5405 u86 86),Z2105,Z2105⟩,⟨(R Z2880 u40 40),Z6122,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u1 Z411 1),Z3864,Z7032,(R u1 Z411 1)⟩,⟨(R Z1179 u88 88),Z4898,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2300,(R (R Z5583 u26 26) u90 90),Z2300,Z2300⟩,⟨Z3086,(R Z6258 u99 99),Z3086,Z3086⟩⟩,⟨⟨(R Z590 u44 44),(R Z4211 u96 96),(R Z7255 u98 98),(R Z590 u44 44)⟩,⟨Z1402,(R (R Z5114 u26 26) u90 90),Z1402,Z1402⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5814 u102 102),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3244 63),Z6492,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4540 u96 96),(R Z7755 u98 98),(R u79 Z749 79)⟩,⟨(R Z1787 u36 36),Z5300,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2652,(R Z6006 u68 68),Z2652,Z2652⟩,⟨Z3455,Z6672,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3525,(R Z6713 u68 68),(R u65 Z22 65)⟩,⟨(R u79 Z786 79),(R Z4614 u102 102),Z7814,(R u79 Z786 79)⟩,⟨(R Z1920 u102 102),(R (R (R Z5334 u26 26) u86 86) u90 90),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2743 113),Z6036,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z262,Z3735,(R Z6908 u99 99),Z262⟩,⟨Z998,(R Z4804 u102 102),Z998,Z998⟩,⟨Z2153,(R (R Z5455 u96 96) u102 102),Z2153,Z2153⟩,⟨(R u113 Z2958 113),Z6162,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z463,(R Z3988 u86 86),Z7112,Z463⟩,⟨(R u24 Z1200 24),(R Z4949 u86 86),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2345,(R (R Z5718 u96 96) u102 102),Z2345,Z2345⟩,⟨(R u127 Z3152 127),Z6334,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4302 u86 86),(R Z7361 u98 98),(R u79 Z659 79)⟩,⟨(R Z1468 u30 30),(R Z5193 u86 86),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2515 49),Z5865,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3266 63),(R Z6566 u98 98),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3596,(R Z6749 u68 68),(R u1 Z39 1)⟩,⟨(R Z888 u26 26),Z4676,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1989,(R (R Z5365 u86 86) u96 96),Z1989,Z1989⟩,⟨Z2790,(R Z6068 u99 99),Z2790,Z2790⟩⟩,⟨⟨Z300,Z3765,Z6944,Z300⟩,⟨(R Z1070 u86 86),(R Z4829 u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2187 u98 98),(R (R Z5519 u26 26) u90 90),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3005,(R Z6196 u98 98),Z3005,Z3005⟩⟩,⟨⟨(R Z506 u90 90),(R Z4058 u86 86),Z7150,(R Z506 u90 90)⟩,⟨(R Z1285 u90 90),(R (R Z5003 u96 96) u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2362,(R Z5741 u96 96),Z2362,Z2362⟩,⟨Z3198,Z6435,Z3198,Z3198⟩⟩,⟨⟨Z704,(R (R Z4372 u26 26) u90 90),(R Z7591 u98 98),Z704⟩,⟨(R (R u94 (R (R Z1552 u86 86) u90 90) 94) u96 96),Z5219,(R (R u94 (R (R Z1552 u86 86) u90 90) 94) u96 96),(R (R u94 (R (R Z1552 u86 86) u90 90) 94) u96 96)⟩,⟨(R u113 Z2536 113),Z5938,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3318,(R Z6595 u99 99),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3645,(R Z6825 u68 68),(R u1 Z100 1)⟩,⟨Z949,(R Z4740 u96 96),Z949,Z949⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z5392 u86 86),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u127 Z2841 127),Z6098,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z349,Z3830,(R Z7000 u98 98),Z349⟩,⟨Z1129,Z4877,Z1129,Z1129⟩,⟨(R u108 Z2275 108),(R (R Z5559 u26 26) u90 90),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3049 127),Z6227,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4144,(R Z7199 u116 116),(R u79 Z551 79)⟩,⟨Z1377,(R Z5064 u102 102),Z1377,Z1377⟩,⟨Z2393,(R Z5799 u102 102),Z2393,Z2393⟩,⟨Z3220,Z6464,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z730 15),(R Z4436 u102 102),Z7684,(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5263 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2574 113),(R Z5980 u68 68),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3378,Z6627,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3686,(R Z6880 u68 68),(R u1 Z206 1)⟩,⟨(R u24 Z975 24),Z4783,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2110,(R Z5411 u86 86),Z2110,Z2110⟩,⟨Z2912,(R Z6132 u98 98),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z423 1),Z3874,Z7036,(R u1 Z423 1)⟩,⟨(R u24 Z1184 24),(R Z4910 u96 96),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2312,(R Z5589 u102 102),Z2312,Z2312⟩,⟨(R Z3096 u44 44),Z6280,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u108 Z607 108),Z4234,Z7268,(R u108 Z607 108)⟩,⟨Z1412,(R Z5144 u96 96),Z1412,Z1412⟩,⟨Z2454,Z5819,Z2454,Z2454⟩,⟨(R u127 Z3250 127),(R Z6538 u98 98),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4547 u96 96),(R Z7764 u98 98),(R u79 Z753 79)⟩,⟨Z1873,Z5311,Z1873,Z1873⟩,⟨(R Z2668 u36 36),(R Z6015 u68 68),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3463,Z6694,Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3491,Z6699,(R u1 Z5 1)⟩,⟨(R u15 Z759 15),(R Z4594 u102 102),(R Z7772 u99 99),(R u15 Z759 15)⟩,⟨Z1886,(R Z5321 u86 86),Z1886,Z1886⟩,⟨(R u49 Z2706 49),(R Z6022 u68 68),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3703,Z6889,(R u65 Z221 65)⟩,⟨Z980,(R (R Z4788 u86 86) u96 96),Z980,Z980⟩,⟨Z2131,(R Z5416 u86 86),Z2131,Z2131⟩,⟨(R u49 Z2929 49),Z6139,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3880,(R Z7050 u116 116),(R u65 Z437 65)⟩,⟨(R u24 Z1189 24),Z4924,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2319,(R Z5606 u96 96),Z2319,Z2319⟩,⟨(R u108 Z3109 108),Z6292,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4264 u86 86),(R Z7287 u116 116),(R u15 Z622 15)⟩,⟨Z1430,(R Z5162 u102 102),Z1430,Z1430⟩,⟨(R Z2478 u40 40),Z5833,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3255 127),(R Z6548 u98 98),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3547,(R Z6723 u68 68),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4628,Z7839,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1931,(R (R (R Z5339 u26 26) u86 86) u90 90),Z1931,Z1931⟩,⟨Z2756,Z6050,Z2756,Z2756⟩⟩,⟨⟨Z269,Z3742,Z6916,Z269⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R Z4813 u26 26) u90 90),(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨(R Z2159 u44 44),(R Z5462 u96 96),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2977,Z6170,Z2977,Z2977⟩⟩,⟨⟨Z481,(R Z4008 u96 96),(R Z7129 u98 98),Z481⟩,⟨(R u24 Z1205 24),(R (R Z4966 u26 26) u90 90),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2351,(R Z5725 u96 96),Z2351,Z2351⟩,⟨(R u127 Z3164 127),Z6344,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z680,(R (R Z4315 u26 26) u90 90),(R (R Z7450 u98 98) u116 116),Z680⟩,⟨(R u94 Z1480 94),(R (R Z5199 u86 86) u102 102),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2525 113),(R Z5874 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3271 63),(R Z6572 u99 99),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3618,(R Z6758 u68 68),(R u1 Z44 1)⟩,⟨(R Z913 u86 86),Z4700,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u104 Z2006 104),(R (R Z5370 u86 86) u96 96),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6080,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z318 15),Z3793,Z6974,(R u15 Z318 15)⟩,⟨(R u24 Z1077 24),(R Z4851 u96 96),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R Z2212 u44 44),(R (R (R Z5536 u26 26) u90 90) u96 96),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3015 u90 90),Z6204,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R Z511 u90 90),(R Z4080 u96 96),Z7168,(R Z511 u90 90)⟩,⟨Z1355,(R Z5025 u102 102),Z1355,Z1355⟩,⟨Z2367,(R Z5749 u96 96),Z2367,Z2367⟩,⟨Z3209,Z6443,Z3209,Z3209⟩⟩,⟨⟨(R u94 Z711 94),(R (R Z4393 u26 26) u90 90),(R Z7646 u98 98),(R u94 Z711 94)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5230 u26 26) u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2542 49),(R Z5956 u68 68),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3326,Z6607,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3665,(R (R Z6842 u68 68) u98 98),(R u65 Z128 65)⟩,⟨Z961,(R Z4757 u96 96),Z961,Z961⟩,⟨Z2086,(R Z5397 u86 86),Z2086,Z2086⟩,⟨Z2855,Z6104,Z2855,Z2855⟩⟩,⟨⟨(R u24 Z365 24),Z3848,(R Z7013 u116 116),(R u24 Z365 24)⟩,⟨Z1155,Z4887,Z1155,Z1155⟩,⟨(R u108 (R u100 Z2282 100) 108),(R (R Z5568 u26 26) u90 90),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R u127 Z3061 127),Z6236,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z565,Z4168,(R Z7224 u116 116),Z565⟩,⟨Z1390,(R Z5084 u86 86),Z1390,Z1390⟩,⟨(R Z2399 u102 102),(R Z5807 u102 102),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3233 63),(R Z6482 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4460,(R (R Z7737 u98 98) u99 99),(R u79 Z742 79)⟩,⟨(R Z1735 u36 36),(R Z5280 u102 102),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2596 49),(R (R Z5991 u68 68) u98 98),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3420,(R Z6663 u116 116),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3498,(R Z6704 u116 116),(R u1 Z12 1)⟩,⟨(R u15 Z763 15),(R Z4602 u102 102),(R (R Z7794 u99 99) u116 116),(R u15 Z763 15)⟩,⟨Z1893,(R Z5326 u86 86),Z1893,Z1893⟩,⟨(R u49 Z2719 49),(R Z6027 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3710,Z6895,(R u65 Z232 65)⟩,⟨Z984,(R Z4793 u86 86),Z984,Z984⟩,⟨Z2136,(R (R (R Z5420 u26 26) u90 90) u96 96),Z2136,Z2136⟩,⟨(R u113 Z2943 113),Z6148,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3885,Z7062,(R u65 Z447 65)⟩,⟨(R u24 Z1193 24),(R Z4937 u86 86),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2329,Z5628,Z2329,Z2329⟩,⟨(R Z3119 u116 116),(R Z6310 u98 98),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4272 u86 86) u96 96),(R Z7291 u116 116),(R u79 Z645 79)⟩,⟨(R (R Z1443 u90 90) u96 96),Z5173,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u104 Z2494 104),Z5847,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3259 127),(R (R Z6557 u98 98) u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3560,(R Z6730 u68 68),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4640,(R Z7850 u116 116),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1941,(R Z5348 u86 86),Z1941,Z1941⟩,⟨Z2769,Z6055,Z2769,Z2769⟩⟩,⟨⟨Z284,Z3758,Z6931,Z284⟩,⟨Z1037,(R (R Z4819 u26 26) u90 90),Z1037,Z1037⟩,⟨Z2168,Z5502,Z2168,Z2168⟩,⟨(R Z2990 u26 26),Z6182,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z485 u26 26),Z4024,(R Z7135 u98 98),(R Z485 u26 26)⟩,⟨Z1254,(R (R Z4972 u26 26) u90 90),Z1254,Z1254⟩,⟨Z2355,(R Z5732 u96 96),Z2355,Z2355⟩,⟨Z3182,(R Z6410 u98 98),Z3182,Z3182⟩⟩,⟨⟨Z693,(R Z4328 u96 96),(R Z7465 u116 116),Z693⟩,⟨Z1499,(R Z5204 u86 86),Z1499,Z1499⟩,⟨(R u113 Z2529 113),Z5887,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3291 127),(R Z6586 u99 99),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3633,(R Z6767 u68 68),(R u65 Z69 65)⟩,⟨Z922,Z4720,Z922,Z922⟩,⟨(R u104 (R u100 Z2062 100) 104),(R (R Z5384 u86 86) u102 102),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u63 Z2814 63),Z6088,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z334 79),Z3810,Z6981,(R u79 Z334 79)⟩,⟨Z1083,(R Z4856 u96 96),Z1083,Z1083⟩,⟨(R u108 Z2225 108),(R (R (R Z5540 u26 26) u90 90) u96 96),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 Z3019 63),Z6218,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z525 15),Z4092,Z7172,(R u15 Z525 15)⟩,⟨Z1364,Z5035,Z1364,Z1364⟩,⟨Z2371,(R Z5789 u102 102),Z2371,Z2371⟩,⟨(R u94 Z3213 94),(R Z6454 u98 98),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z715,(R (R Z4404 u26 26) u90 90),(R Z7651 u98 98),Z715⟩,⟨(R Z1629 u30 30),Z5244,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2546 49),(R Z5962 u68 68),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3352,(R Z6618 u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3671,(R (R Z6847 u68 68) u98 98),(R Z164 u36 36)⟩,⟨Z967,(R (R Z4770 u26 26) u90 90),Z967,Z967⟩,⟨Z2096,(R Z5401 u86 86),Z2096,Z2096⟩,⟨(R u24 Z2866 24),Z6118,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3860,(R Z7024 u116 116),(R (R Z400 u68 68) u88 88)⟩,⟨Z1174,Z4894,Z1174,Z1174⟩,⟨(R u108 (R u100 Z2288 100) 108),(R (R Z5577 u26 26) u90 90),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨Z3071,(R Z6254 u98 98),Z3071,Z3071⟩⟩,⟨⟨Z579,(R (R Z4200 u26 26) u90 90),(R Z7251 u98 98),Z579⟩,⟨Z1399,(R (R Z5108 u26 26) u90 90),Z1399,Z1399⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5811 u102 102),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3238 63),Z6487,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4488,(R (R Z7745 u98 98) u116 116),(R u79 Z746 79)⟩,⟨Z1783,Z5288,Z1783,Z1783⟩,⟨(R u49 Z2610 49),(R (R Z5996 u68 68) u99 99),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3451,Z6668,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3506,Z6710,(R u65 Z19 65)⟩,⟨(R u15 Z767 15),(R Z4609 u102 102),Z7807,(R u15 Z767 15)⟩,⟨Z1911,(R (R (R (R Z5331 u26 26) u86 86) u90 90) u102 102),Z1911,Z1911⟩,⟨(R u113 Z2733 113),Z6032,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3722,Z6902,(R u65 Z239 65)⟩,⟨(R u24 Z988 24),(R Z4798 u86 86),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2144,(R (R Z5428 u26 26) u90 90),Z2144,Z2144⟩,⟨(R u113 Z2953 113),(R Z6158 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z455,Z3984,(R Z7108 u98 98),Z455⟩,⟨(R u24 Z1197 24),(R (R Z4943 u86 86) u102 102),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2342,(R Z5660 u96 96),Z2342,Z2342⟩,⟨(R u63 Z3138 63),(R Z6316 u99 99),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4298 u86 86),Z7342,(R u79 Z656 79)⟩,⟨Z1447,Z5186,Z1447,Z1447⟩,⟨(R u49 Z2510 49),Z5859,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3263 127),(R Z6562 u98 98),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3579,(R Z6746 u68 68),(R u1 Z36 1)⟩,⟨Z864,Z4660,Z864,Z864⟩,⟨(R Z1948 u40 40),(R Z5359 u86 86),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2776,(R Z6064 u98 98),Z2776,Z2776⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3762,Z6938,(R (R Z297 u86 86) u102 102)⟩,⟨Z1048,(R (R Z4824 u26 26) u90 90),Z1048,Z1048⟩,⟨(R u108 Z2175 108),(R (R (R Z5510 u26 26) u90 90) u96 96),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2997,Z6188,Z2997,Z2997⟩⟩,⟨⟨Z498,Z4040,Z7146,Z498⟩,⟨Z1280,(R (R Z4977 u26 26) u90 90),Z1280,Z1280⟩,⟨Z2359,(R Z5736 u96 96),Z2359,Z2359⟩,⟨Z3189,(R Z6416 u99 99),Z3189,Z3189⟩⟩,⟨⟨(R Z697 u30 30),Z4352,Z7485,(R Z697 u30 30)⟩,⟨(R (R u94 (R Z1549 u90 90) 94) u96 96),(R (R Z5208 u26 26) u90 90),(R (R u94 (R Z1549 u90 90) 94) u96 96),(R (R u94 (R Z1549 u90 90) 94) u96 96)⟩,⟨(R u113 Z2533 113),(R Z5918 u99 99),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3298 127),(R (R Z6591 u99 99) u116 116),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3641,(R (R Z6790 u68 68) u116 116),(R u1 Z90 1)⟩,⟨Z940,(R Z4735 u86 86),Z940,Z940⟩,⟨(R u104 Z2066 104),(R (R Z5388 u86 86) u102 102),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z2834 127),Z6094,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3823,(R Z6997 u98 98),(R u79 Z343 79)⟩,⟨(R u24 Z1092 24),(R Z4872 u102 102),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u108 Z2271 108),(R (R (R Z5555 u26 26) u90 90) u102 102),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u63 Z3036 63),(R Z6223 u116 116),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4120,Z7190,(R u79 Z544 79)⟩,⟨Z1371,Z5051,Z1371,Z1371⟩,⟨Z2381,(R Z5796 u102 102),Z2381,Z2381⟩,⟨Z3217,(R Z6459 u99 99),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4420 u26 26) u90 90),Z7665,(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5260 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2550 49),(R Z5970 u68 68),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3359,Z6623,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3682,(R Z6870 u68 68),(R u1 Z199 1)⟩,⟨Z972,Z4780,Z972,Z972⟩,⟨Z2107,(R Z5407 u86 86),Z2107,Z2107⟩,⟨(R u104 Z2888 104),Z6124,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u1 Z414 1),Z3866,Z7033,(R u1 Z414 1)⟩,⟨(R Z1180 u88 88),Z4900,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2302,(R (R Z5584 u26 26) u90 90),Z2302,Z2302⟩,⟨(R Z3092 u44 44),(R Z6260 u99 99),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u108 Z595 108),Z4222,(R Z7256 u98 98),(R u108 Z595 108)⟩,⟨Z1403,(R (R Z5139 u96 96) u102 102),Z1403,Z1403⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5815 u102 102),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3247 63),(R (R Z6534 u98 98) u99 99),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4544 u96 96),(R (R Z7756 u98 98) u116 116),(R u79 Z750 79)⟩,⟨(R Z1788 u36 36),Z5304,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2656,(R Z6007 u68 68),Z2656,Z2656⟩,⟨Z3456,(R Z6690 u116 116),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3533,(R Z6714 u68 68),(R u65 Z23 65)⟩,⟨(R u79 Z789 79),(R Z4617 u102 102),(R Z7815 u116 116),(R u79 Z789 79)⟩,⟨(R Z1922 u102 102),(R (R (R Z5335 u26 26) u86 86) u90 90),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2744 113),Z6038,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z263,Z3737,Z6909,Z263⟩,⟨(R (R Z1017 u68 68) u88 88),Z4806,(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨Z2154,(R Z5457 u96 96),Z2154,Z2154⟩,⟨Z2961,Z6163,Z2961,Z2961⟩⟩,⟨⟨Z470,Z3992,Z7114,Z470⟩,⟨(R u24 Z1201 24),(R Z4950 u86 86),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2347,(R (R Z5719 u96 96) u102 102),Z2347,Z2347⟩,⟨(R u127 Z3153 127),Z6336,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4303 u86 86),Z7387,(R u79 Z660 79)⟩,⟨(R Z1470 u30 30),(R (R (R Z5194 u26 26) u86 86) u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2518 49),Z5867,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3267 63),(R Z6567 u98 98),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3613,(R Z6751 u68 68),(R u1 Z40 1)⟩,⟨(R Z889 u26 26),Z4680,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1990,(R (R Z5366 u86 86) u96 96),Z1990,Z1990⟩,⟨(R Z2800 u102 102),Z6071,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u15 Z302 15),Z3767,Z6945,(R u15 Z302 15)⟩,⟨(R Z1071 u86 86),Z4831,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2189,(R (R Z5525 u26 26) u90 90),Z2189,Z2189⟩,⟨Z3008,(R Z6198 u99 99),Z3008,Z3008⟩⟩,⟨⟨Z507,(R Z4060 u86 86),Z7151,Z507⟩,⟨(R Z1286 u90 90),(R Z5008 u96 96),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2363,(R Z5743 u96 96),Z2363,Z2363⟩,⟨(R Z3200 u30 30),Z6436,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u94 Z705 94),(R (R (R Z4380 u26 26) u90 90) u96 96),(R (R Z7594 u98 98) u116 116),(R u94 Z705 94)⟩,⟨Z1553,(R (R Z5222 u26 26) u90 90),Z1553,Z1553⟩,⟨(R u113 Z2537 113),(R Z5942 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3319,(R Z6596 u99 99),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3647,(R (R Z6826 u68 68) u116 116),(R u1 Z101 1)⟩,⟨Z950,(R Z4742 u102 102),Z950,Z950⟩,⟨(R u104 Z2076 104),(R Z5393 u86 86),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u127 Z2846 127),Z6099,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z353,Z3831,(R Z7005 u99 99),Z353⟩,⟨(R u24 Z1130 24),Z4879,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R (R Z5560 u26 26) u90 90),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u127 Z3050 127),Z6228,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4154 u102 102),Z7200,(R u79 Z555 79)⟩,⟨Z1381,Z5070,Z1381,Z1381⟩,⟨(R Z2395 u102 102),(R Z5800 u102 102),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u94 Z3221 94),Z6472,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u15 Z731 15),Z4440,(R Z7685 u116 116),(R u15 Z731 15)⟩,⟨Z1729,(R Z5264 u96 96),Z1729,Z1729⟩,⟨(R u113 Z2576 113),(R Z5982 u68 68),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3380,Z6628,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3688,(R (R Z6881 u68 68) u116 116),(R u1 Z207 1)⟩,⟨(R u24 Z976 24),(R Z4784 u86 86),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2115,(R Z5412 u86 86),Z2115,Z2115⟩,⟨(R u49 Z2917 49),(R Z6134 u99 99),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u1 Z424 1),Z3875,Z7038,(R u1 Z424 1)⟩,⟨(R u24 Z1185 24),Z4917,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2313,(R (R Z5599 u96 96) u102 102),Z2313,Z2313⟩,⟨(R Z3097 u44 44),(R Z6282 u116 116),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u108 Z610 108),Z4242,(R Z7269 u116 116),(R u108 Z610 108)⟩,⟨Z1413,(R Z5145 u96 96),Z1413,Z1413⟩,⟨Z2470,Z5823,Z2470,Z2470⟩,⟨(R u127 Z3251 127),(R Z6539 u98 98),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4548 u96 96),(R Z7765 u98 98),(R u79 Z754 79)⟩,⟨Z1874,(R (R (R Z5313 u26 26) u86 86) u90 90),Z1874,Z1874⟩,⟨(R Z2670 u36 36),(R Z6016 u68 68),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3465,Z6695,Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3493,Z6700,(R u1 Z8 1)⟩,⟨(R u15 Z760 15),(R Z4596 u102 102),(R (R Z7773 u99 99) u116 116),(R u15 Z760 15)⟩,⟨Z1887,(R Z5323 u86 86),Z1887,Z1887⟩,⟨(R u49 Z2707 49),(R Z6023 u68 68),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3704,(R Z6891 u98 98),(R u65 Z225 65)⟩,⟨(R u24 Z981 24),(R (R Z4790 u86 86) u102 102),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2133,(R Z5417 u86 86),Z2133,Z2133⟩,⟨(R u49 Z2930 49),Z6140,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3881,Z7051,(R u65 Z440 65)⟩,⟨(R u24 Z1190 24),(R Z4926 u96 96),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2326,(R Z5618 u102 102),Z2326,Z2326⟩,⟨Z3110,Z6298,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z630 15),(R Z4268 u86 86),Z7288,(R u15 Z630 15)⟩,⟨Z1440,(R Z5164 u102 102),Z1440,Z1440⟩,⟨(R (R Z2479 u40 40) u44 44),Z5838,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3256 127),(R Z6554 u98 98),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3553,(R Z6727 u68 68),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4632,(R Z7841 u116 116),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1932,(R (R Z5341 u86 86) u96 96),Z1932,Z1932⟩,⟨Z2761,Z6051,Z2761,Z2761⟩⟩,⟨⟨Z270,Z3745,Z6920,Z270⟩,⟨(R (R (R Z1022 u68 68) u88 88) u116 116),(R (R (R Z4815 u26 26) u90 90) u96 96),(R (R (R Z1022 u68 68) u88 88) u116 116),(R (R (R Z1022 u68 68) u88 88) u116 116)⟩,⟨(R u108 Z2163 108),(R Z5463 u96 96),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z2986,Z6172,Z2986,Z2986⟩⟩,⟨⟨(R Z482 u26 26),(R Z4014 u102 102),(R Z7131 u98 98),(R Z482 u26 26)⟩,⟨Z1235,(R (R (R Z4968 u26 26) u90 90) u96 96),Z1235,Z1235⟩,⟨Z2352,(R Z5728 u96 96),Z2352,Z2352⟩,⟨(R u127 Z3165 127),Z6346,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z684,(R (R Z4316 u26 26) u90 90),(R Z7451 u98 98),Z684⟩,⟨(R u94 Z1481 94),(R Z5200 u86 86),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2526 113),Z5879,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3272 63),(R Z6578 u99 99),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3619,(R Z6760 u68 68),(R u1 Z45 1)⟩,⟨(R Z914 u90 90),Z4708,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u104 Z2007 104),(R (R Z5371 u86 86) u96 96),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6085,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z320 15),Z3794,Z6978,(R u15 Z320 15)⟩,⟨(R u24 Z1079 24),(R Z4852 u96 96),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R Z2214 u44 44),(R (R (R Z5537 u26 26) u90 90) u96 96),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3016 u90 90),Z6210,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z512,(R Z4085 u102 102),Z7169,Z512⟩,⟨Z1356,(R Z5026 u102 102),Z1356,Z1356⟩,⟨Z2368,(R Z5750 u96 96),Z2368,Z2368⟩,⟨(R u94 Z3210 94),Z6444,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z712,(R (R Z4396 u26 26) u90 90),(R Z7648 u98 98),Z712⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5231 u26 26) u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2543 49),(R Z5958 u68 68),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3327,Z6608,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z146,Z3666,(R (R Z6844 u68 68) u98 98),Z146⟩,⟨Z964,Z4761,Z964,Z964⟩,⟨Z2087,(R Z5398 u86 86),Z2087,Z2087⟩,⟨Z2859,Z6106,Z2859,Z2859⟩⟩,⟨⟨(R u24 Z370 24),Z3854,Z7014,(R u24 Z370 24)⟩,⟨Z1167,Z4888,Z1167,Z1167⟩,⟨(R u108 (R u100 Z2283 100) 108),(R (R Z5569 u26 26) u90 90),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨(R u127 Z3062 127),Z6244,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z567,Z4188,(R Z7235 u116 116),Z567⟩,⟨Z1392,(R Z5085 u86 86),Z1392,Z1392⟩,⟨(R Z2400 u102 102),(R Z5808 u102 102),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3234 63),(R Z6483 u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4468,(R (R (R Z7738 u98 98) u99 99) u116 116),(R u79 Z743 79)⟩,⟨(R Z1736 u36 36),(R Z5281 u102 102),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2597 49),(R (R Z5992 u68 68) u98 98),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3432,(R Z6664 u116 116),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3500,(R Z6706 u116 116),(R u1 Z14 1)⟩,⟨(R u15 Z764 15),(R Z4604 u102 102),Z7804,(R u15 Z764 15)⟩,⟨Z1894,(R (R (R Z5327 u26 26) u86 86) u90 90),Z1894,Z1894⟩,⟨(R u113 Z2727 113),(R Z6028 u68 68),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3716,(R Z6898 u116 116),(R u65 Z233 65)⟩,⟨Z985,(R Z4795 u86 86),Z985,Z985⟩,⟨Z2141,(R (R (R Z5422 u26 26) u90 90) u102 102),Z2141,Z2141⟩,⟨(R u113 Z2946 113),Z6154,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z3918 u26 26) u90 90),Z7066,(R u65 Z449 65)⟩,⟨(R u24 Z1194 24),(R (R (R Z4938 u26 26) u86 86) u90 90),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2330,Z5635,Z2330,Z2330⟩,⟨Z3124,(R Z6311 u98 98),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z646 79),(R Z4288 u86 86),Z7292,(R u79 Z646 79)⟩,⟨(R Z1444 u90 90),Z5177,(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R u108 (R u104 Z2497 104) 108),Z5849,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨(R u127 Z3260 127),(R (R Z6558 u98 98) u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3572,(R Z6736 u68 68),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4648,Z7851,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1942,(R Z5349 u86 86),Z1942,Z1942⟩,⟨Z2773,Z6056,Z2773,Z2773⟩⟩,⟨⟨(R Z294 u86 86),Z3759,Z6934,(R Z294 u86 86)⟩,⟨Z1038,(R (R Z4821 u26 26) u90 90),Z1038,Z1038⟩,⟨Z2169,Z5503,Z2169,Z2169⟩,⟨(R Z2991 u26 26),Z6184,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z486,Z4028,(R Z7136 u98 98),Z486⟩,⟨(R Z1259 u26 26),(R (R Z4974 u26 26) u90 90),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2356,(R Z5733 u96 96),Z2356,Z2356⟩,⟨Z3183,(R Z6411 u98 98),Z3183,Z3183⟩⟩,⟨⟨(R Z694 u30 30),(R Z4336 u102 102),Z7466,(R Z694 u30 30)⟩,⟨(R u94 Z1536 94),(R Z5205 u86 86),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2530 113),Z5890,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3292 127),(R Z6587 u99 99),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3635,(R (R Z6776 u68 68) u116 116),(R (R Z87 u68 68) u98 98)⟩,⟨Z934,Z4724,Z934,Z934⟩,⟨(R u104 (R u100 Z2063 100) 104),(R (R Z5385 u86 86) u102 102),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u63 Z2815 63),(R Z6090 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3813,(R (R Z6992 u98 98) u99 99),(R u79 Z335 79)⟩,⟨Z1086,(R Z4857 u96 96),Z1086,Z1086⟩,⟨(R Z2241 u99 99),(R (R (R Z5541 u26 26) u90 90) u96 96),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u63 Z3023 63),Z6219,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4098,Z7176,(R u15 Z531 15)⟩,⟨Z1366,Z5039,Z1366,Z1366⟩,⟨Z2377,(R Z5790 u102 102),Z2377,Z2377⟩,⟨Z3214,(R Z6455 u98 98),Z3214,Z3214⟩⟩,⟨⟨(R u94 Z716 94),(R (R Z4408 u26 26) u90 90),(R Z7658 u99 99),(R u94 Z716 94)⟩,⟨Z1659,Z5245,Z1659,Z1659⟩,⟨(R u49 Z2547 49),(R Z5963 u68 68),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3353,(R Z6619 u116 116),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3672,(R Z6859 u68 68),(R Z165 u36 36)⟩,⟨Z969,(R Z4773 u96 96),Z969,Z969⟩,⟨Z2099,(R Z5402 u86 86),Z2099,Z2099⟩,⟨(R u24 Z2872 24),Z6119,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z406,Z3861,Z7026,Z406⟩,⟨(R Z1176 u88 88),Z4895,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2291 108),(R (R Z5578 u26 26) u90 90),(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨Z3073,(R Z6255 u98 98),Z3073,Z3073⟩⟩,⟨⟨(R Z587 u44 44),Z4206,(R Z7253 u98 98),(R Z587 u44 44)⟩,⟨Z1400,(R (R Z5111 u26 26) u90 90),Z1400,Z1400⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5812 u102 102),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3239 63),Z6488,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4500,(R Z7746 u98 98),(R u79 Z747 79)⟩,⟨Z1785,Z5295,Z1785,Z1785⟩,⟨(R u113 Z2633 113),(R Z5998 u68 68),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3452,Z6670,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3517,Z6711,(R u65 Z20 65)⟩,⟨(R u15 Z768 15),(R Z4610 u102 102),(R Z7812 u116 116),(R u15 Z768 15)⟩,⟨(R Z1918 u102 102),(R (R (R Z5332 u26 26) u86 86) u90 90),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2738 113),Z6034,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z247,Z3724,Z6905,Z247⟩,⟨(R u24 Z989 24),(R (R Z4799 u26 26) u90 90),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2145,(R Z5432 u96 96),Z2145,Z2145⟩,⟨(R u113 Z2955 113),(R Z6159 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z459,(R Z3986 u86 86),(R Z7109 u99 99),Z459⟩,⟨(R u24 Z1198 24),(R Z4944 u86 86),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2343,Z5688,Z2343,Z2343⟩,⟨(R u63 Z3140 63),Z6320,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4300 u86 86),(R Z7356 u98 98),(R u79 Z657 79)⟩,⟨Z1464,Z5187,Z1464,Z1464⟩,⟨(R u49 Z2511 49),Z5863,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3264,(R Z6563 u98 98),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3589,(R Z6747 u68 68),(R u1 Z37 1)⟩,⟨(R Z886 u26 26),Z4664,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R Z1950 u40 40),(R Z5360 u86 86),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2778,(R Z6066 u99 99),Z2778,Z2778⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3763,Z6942,(R (R Z298 u86 86) u102 102)⟩,⟨Z1063,(R (R Z4825 u26 26) u90 90),Z1063,Z1063⟩,⟨(R u108 Z2178 108),(R (R Z5514 u26 26) u90 90),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3002,(R Z6194 u98 98),Z3002,Z3002⟩⟩,⟨⟨Z500,Z4048,Z7148,Z500⟩,⟨(R Z1282 u90 90),(R Z4980 u96 96),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2360,(R Z5737 u96 96),Z2360,Z2360⟩,⟨Z3191,Z6428,Z3191,Z3191⟩⟩,⟨⟨Z702,Z4356,(R Z7486 u116 116),Z702⟩,⟨(R (R u94 (R Z1550 u86 86) 94) u96 96),(R Z5211 u96 96),(R (R u94 (R Z1550 u86 86) 94) u96 96),(R (R u94 (R Z1550 u86 86) 94) u96 96)⟩,⟨(R u113 Z2534 113),Z5922,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R Z3316 u96 96),(R (R Z6592 u99 99) u116 116),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3642,(R Z6791 u68 68),(R u1 Z91 1)⟩,⟨Z941,Z4736,Z941,Z941⟩,⟨(R u104 (R u100 Z2073 100) 104),(R (R Z5389 u86 86) u102 102),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u127 Z2837 127),Z6095,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3827,(R (R Z6998 u98 98) u116 116),(R u79 Z344 79)⟩,⟨Z1095,(R Z4873 u102 102),Z1095,Z1095⟩,⟨(R u108 (R u100 Z2273 100) 108),(R (R (R Z5556 u26 26) u90 90) u102 102),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u63 Z3037 63),(R Z6224 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z545 79),Z4122,(R Z7192 u98 98),(R u79 Z545 79)⟩,⟨Z1375,(R Z5057 u86 86),Z1375,Z1375⟩,⟨Z2384,(R Z5797 u102 102),Z2384,Z2384⟩,⟨(R u94 Z3218 94),(R Z6460 u99 99),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4428 u96 96),Z7677,(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5261 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2551 49),(R Z5972 u68 68),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3372,Z6624,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3683,(R Z6873 u68 68),(R u1 Z200 1)⟩,⟨Z973,Z4781,Z973,Z973⟩,⟨Z2108,(R Z5408 u86 86),Z2108,Z2108⟩,⟨(R u104 Z2899 104),(R Z6130 u98 98),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u1 Z415 1),Z3868,(R Z7034 u116 116),(R u1 Z415 1)⟩,⟨Z1181,Z4901,Z1181,Z1181⟩,⟨Z2303,(R (R Z5585 u26 26) u90 90),Z2303,Z2303⟩,⟨(R Z3094 u44 44),Z6264,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u108 Z601 108),Z4226,(R (R Z7262 u99 99) u116 116),(R u108 Z601 108)⟩,⟨Z1404,(R Z5141 u96 96),Z1404,Z1404⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5817,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3248 127),(R (R Z6535 u98 98) u99 99),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4545 u96 96),(R Z7758 u98 98),(R u79 Z751 79)⟩,⟨(R Z1789 u36 36),Z5307,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2658,(R Z6008 u68 68),Z2658,Z2658⟩,⟨Z3458,(R Z6691 u116 116),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3538,(R Z6716 u68 68),(R u65 Z24 65)⟩,⟨(R u79 Z791 79),(R Z4620 u102 102),(R Z7816 u116 116),(R u79 Z791 79)⟩,⟨Z1923,(R (R (R Z5336 u26 26) u86 86) u90 90),Z1923,Z1923⟩,⟨(R u113 Z2745 113),Z6040,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z266,Z3738,Z6913,Z266⟩,⟨(R (R Z1018 u88 88) u116 116),Z4809,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2155,(R Z5459 u96 96),Z2155,Z2155⟩,⟨Z2965,Z6164,Z2965,Z2965⟩⟩,⟨⟨Z472,(R (R Z3994 u26 26) u90 90),(R Z7115 u116 116),Z472⟩,⟨(R u24 Z1202 24),(R Z4951 u86 86),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2348,(R (R Z5721 u96 96) u102 102),Z2348,Z2348⟩,⟨(R u127 Z3154 127),(R Z6338 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z671,(R Z4306 u86 86),(R Z7395 u116 116),Z671⟩,⟨(R Z1471 u30 30),(R Z5195 u86 86),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2520 49),Z5869,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3268 63),(R Z6568 u98 98),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3614,(R Z6752 u68 68),(R u1 Z41 1)⟩,⟨Z906,Z4684,Z906,Z906⟩,⟨(R Z1998 u40 40),(R (R Z5367 u86 86) u96 96),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R Z2801 u86 86),Z6072,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u15 Z308 15),Z3769,Z6969,(R u15 Z308 15)⟩,⟨(R Z1072 u86 86),Z4835,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2203,(R (R (R (R Z5533 u26 26) u90 90) u96 96) u102 102),Z2203,Z2203⟩,⟨Z3012,(R Z6199 u99 99),Z3012,Z3012⟩⟩,⟨⟨(R Z508 u90 90),Z4064,Z7159,(R Z508 u90 90)⟩,⟨Z1287,(R Z5009 u96 96),Z1287,Z1287⟩,⟨Z2364,(R Z5744 u96 96),Z2364,Z2364⟩,⟨(R Z3201 u30 30),(R Z6438 u116 116),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u94 Z707 94),(R (R (R Z4388 u26 26) u90 90) u102 102),Z7632,(R u94 Z707 94)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5224 u26 26) u90 90) u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2538 113),Z5951,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3320,(R Z6598 u99 99),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3649,(R Z6827 u68 68),(R u1 Z103 1)⟩,⟨Z951,Z4747,Z951,Z951⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5394 u86 86),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u127 Z2847 127),Z6100,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z354,Z3842,(R Z7007 u99 99),Z354⟩,⟨(R u24 Z1133 24),Z4884,(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨(R u108 (R u100 Z2277 100) 108),(R (R Z5561 u26 26) u90 90),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u127 Z3051 127),Z6230,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4156 u102 102),Z7201,(R u79 Z556 79)⟩,⟨Z1382,(R (R (R Z5074 u26 26) u86 86) u90 90),Z1382,Z1382⟩,⟨(R Z2396 u102 102),(R Z5801 u102 102),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u94 Z3222 94),Z6478,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u15 Z734 15),Z4448,(R Z7686 u116 116),(R u15 Z734 15)⟩,⟨Z1730,(R Z5265 u96 96),Z1730,Z1730⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z5983 u68 68),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3405,Z6659,Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3697,(R Z6883 u68 68),(R u1 Z211 1)⟩,⟨(R u24 Z977 24),(R (R (R Z4785 u26 26) u86 86) u90 90),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2116,(R Z5413 u86 86),Z2116,Z2116⟩,⟨(R u49 Z2920 49),(R Z6135 u99 99),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3876,(R Z7043 u98 98),(R u1 Z426 1)⟩,⟨(R u24 Z1186 24),Z4918,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2314,(R Z5601 u96 96),Z2314,Z2314⟩,⟨(R u108 Z3100 108),(R Z6284 u116 116),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R Z612 u68 68),Z4244,Z7270,(R Z612 u68 68)⟩,⟨Z1414,(R Z5158 u102 102),Z1414,Z1414⟩,⟨(R (R Z2475 u40 40) u44 44),Z5824,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3252 127),(R Z6540 u98 98),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4590 u102 102),(R (R Z7766 u98 98) u116 116),(R u79 Z755 79)⟩,⟨Z1875,(R (R Z5316 u86 86) u96 96),Z1875,Z1875⟩,⟨(R Z2671 u36 36),(R (R Z6018 u68 68) u116 116),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3467,Z6696,Z3467,Z3467⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33867 ok33867)
