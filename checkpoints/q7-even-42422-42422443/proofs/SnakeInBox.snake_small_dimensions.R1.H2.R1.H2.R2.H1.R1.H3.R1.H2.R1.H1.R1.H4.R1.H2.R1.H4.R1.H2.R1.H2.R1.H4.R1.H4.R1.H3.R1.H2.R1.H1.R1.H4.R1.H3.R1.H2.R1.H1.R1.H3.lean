import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s36877 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260711) (lf 8707691942095406694412) (lf 57349)) (node (lf 1237135) (lf 1080969474624847936) (lf 1237135) (lf 1237135)) (node (lf 6778691653) (lf 117660629778496) (lf 6778691653) (lf 6778691653)) (node (lf 13429788193594314408036) (lf 1004413778987139114) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9597722763) (lf 3342675) (lf 8117477200926966628372) (lf 9597722763)) (node (lf 8486285992611741450374) (lf 136349106503696) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 102158438020456222141603906) (lf 8265123242996786741326) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 112434676557187077582389332) (lf 12818366532) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5570453523) (lf 3408255) (lf 1062940778772873254) (lf 5570453523)) (node (lf 131403384938639) (lf 1116976278525345816) (lf 131403384938639) (lf 131403384938639)) (node (lf 53332555816989) (lf 860268902083624972) (lf 53332555816989) (lf 53332555816989)) (node (lf 2072701) (lf 1062970465587028060) (lf 2072701) (lf 2072701))) (node (node (lf 12416393365) (lf 92364614205475) (lf 1062950674377506872) (lf 12416393365)) (node (lf 66524816023593) (lf 7084369471799921393704) (lf 66524816023593) (lf 66524816023593)) (node (lf 1990891) (lf 990873288258060308) (lf 1990891) (lf 1990891)) (node (lf 17249018097) (lf 990893079265738760) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1335431) (lf 3277107) (lf 9002920912068589207564) (lf 1335431)) (node (lf 6510092321) (lf 981902379597906006) (lf 6510092321) (lf 6510092321)) (node (lf 99740291233317385788735498) (lf 16912449620) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 110620845065368920025317422) (lf 6375915568) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1946263557) (lf 3440993) (lf 747687705076613156) (lf 1946263557)) (node (lf 57727649128485) (lf 9298167898639304491024) (lf 57727649128485) (lf 57727649128485)) (node (lf 64327135158341) (lf 9150593986731289870426) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121147495) (lf 129755190755396) (lf 8121147495) (lf 8121147495))) (node (node (lf 10182728842672787832836) (lf 878307490117713936) (lf 1062942977796112426) (lf 10182728842672787832836)) (node (lf 11215908654132681310224) (lf 8264925057125391384604) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 8389369885) (lf 860288693293219852) (lf 8389369885) (lf 8389369885)) (node (lf 141304224719069) (lf 828739301008310280) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12550627475) (lf 927848737299611694) (lf 120952453644356) (lf 12550627475)) (node (lf 1116998273120780440) (lf 1134999473396285480) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 6778560549) (lf 860288694903832612) (lf 6778560549) (lf 6778560549)) (node (lf 3383707) (lf 120953259130888) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483200005) (lf 3408193) (lf 9002749779680795328532) (lf 2483200005)) (node (lf 1351843) (lf 684626313834856464) (lf 1351843) (lf 1351843)) (node (lf 7315431437) (lf 864791189650931766) (lf 7315431437) (lf 7315431437)) (node (lf 62129722695729) (lf 97862910771250) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5301723143) (lf 3342701) (lf 990882084149559332) (lf 5301723143)) (node (lf 32438747488267) (lf 8264898033328603856920) (lf 32438747488267) (lf 32438747488267)) (node (lf 16711950551) (lf 90166329114632) (lf 16711950551) (lf 16711950551)) (node (lf 70926621122665) (lf 6980100166) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1677910023) (lf 878301993096364056) (lf 115454224400432) (lf 1677910023)) (node (lf 1089971177395601554) (lf 8043645193033766928412) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 778319) (lf 990868890211549196) (lf 778319) (lf 778319)) (node (lf 909407) (lf 1098959680723648520) (lf 909407) (lf 909407))) (node (node (lf 121506572230805) (lf 688195) (lf 134148204068932) (lf 121506572230805)) (node (lf 1532061) (lf 7600923345159537033262) (lf 1532061) (lf 1532061)) (node (lf 135255904018598) (lf 105014367158308) (lf 135255904018598) (lf 135255904018598)) (node (lf 3178773) (lf 7453223273088327909388) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13745036271623) (lf 3342663) (lf 7453313349478921994260) (lf 13745036271623)) (node (lf 30239724199943) (lf 8264898028930557345808) (lf 30239724199943) (lf 30239724199943)) (node (lf 1974479) (lf 981890277923520576) (lf 1974479) (lf 1974479)) (node (lf 7718199347) (lf 105015709057080) (lf 7718199347) (lf 7718199347))) (node (node (lf 26939175837705) (lf 3408249) (lf 91264028901414) (lf 26939175837705)) (node (lf 15906201741) (lf 123155503644696) (lf 15906201741) (lf 15906201741)) (node (lf 121510733439131) (lf 111063492804616) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615723) (lf 1062972121162809418) (lf 8389615723) (lf 8389615723))) (node (node (lf 31337759301653) (lf 13087506460) (lf 1062970465587003440) (lf 31337759301653)) (node (lf 100617327796375) (lf 95668786282536) (lf 100617327796375) (lf 100617327796375)) (node (lf 843877) (lf 81370236190740) (lf 843877) (lf 843877)) (node (lf 9445859000902036996286) (lf 93463052107784) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 778273) (lf 981891933365026870) (lf 990907373722501202) (lf 778273)) (node (lf 1564847) (lf 12214501430) (lf 1564847) (lf 1564847)) (node (lf 16846266603) (lf 1004413778718703654) (lf 16846266603) (lf 16846266603)) (node (lf 3522845) (lf 828739301008605196) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 90119) (lf 3195179) (lf 990868890010025996) (lf 90119)) (node (lf 1826959) (lf 113262784577614) (lf 1826959) (lf 1826959)) (node (lf 47834057990151) (lf 136352327729216) (lf 47834057990151) (lf 47834057990151)) (node (lf 139104396091621) (lf 1062954526829281322) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11476787339) (lf 3424599) (lf 8117513229723985657876) (lf 11476787339)) (node (lf 26940786663461) (lf 864770298930003984) (lf 26940786663461) (lf 26940786663461)) (node (lf 102158438020456222074355730) (lf 1080983764853276756) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13724936101522781798484) (lf 111057050353732) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14161191059) (lf 3539327) (lf 1062940778773151782) (lf 14161191059)) (node (lf 1071961176664227982) (lf 9150593950447406153752) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8389369947) (lf 738667311078342668) (lf 8389369947) (lf 8389369947)) (node (lf 114852675792889672658419804) (lf 129755190755432) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1946378251) (lf 981877088682983464) (lf 101162049650744) (lf 1946378251)) (node (lf 94300641436780481776779288) (lf 8264979106917989695528) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 1990819) (lf 1062954525352886292) (lf 1990819) (lf 1990819)) (node (lf 17248821441) (lf 111055641018376) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1597579) (lf 3424567) (lf 990868890815528972) (lf 1597579)) (node (lf 15100813469) (lf 1008926176385433690) (lf 15100813469) (lf 15100813469)) (node (lf 981897982089117834) (lf 138552827412566) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194287) (lf 115455096930352) (lf 16175194287) (lf 16175194287))) (node (node (lf 10537246859) (lf 3539297) (lf 909817289648767012) (lf 10537246859)) (node (lf 31339370061833) (lf 85772107743256) (lf 31339370061833) (lf 31339370061833)) (node (lf 51132995510293) (lf 14965792776) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986667575) (lf 134148203995204) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182981046450943836164) (lf 981891930814890000) (lf 97861098684464) (lf 10182981046450943836164)) (node (lf 1466419) (lf 100066027552796) (lf 1466419) (lf 1466419)) (node (lf 139103053766813) (lf 76972189843468) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249050845) (lf 990868890009567240) (lf 17249050845) (lf 17249050845))) (node (node (lf 14698373275) (lf 1008901984982138926) (lf 945866977925742660) (lf 14698373275)) (node (lf 67623924949035) (lf 100067235512366) (lf 67623924949035) (lf 67623924949035)) (node (lf 134156258156708) (lf 122606552907812) (lf 134156258156708) (lf 134156258156708)) (node (lf 3260681) (lf 1099008059235991560) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11074117765) (lf 3522881) (lf 801722100888240148) (lf 11074117765)) (node (lf 1351717) (lf 9297843639466133225488) (lf 1351717) (lf 1351717)) (node (lf 1495254456089526284) (lf 963870381587464246) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 13577380161132323242032) (lf 945860937054306354) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 11745239183) (lf 3408241) (lf 8117477209723059650596) (lf 11745239183)) (node (lf 10994736881380117200906) (lf 6862972505321892069400) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16711868569) (lf 12818186248) (lf 16711868569) (lf 16711868569)) (node (lf 13872528070710259515448) (lf 134153237332038) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10268893331) (lf 927848735823216664) (lf 134148203774000) (lf 10268893331)) (node (lf 31339772796967) (lf 9298023790048298139676) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827023) (lf 122604942589964) (lf 1827023) (lf 1827023)) (node (lf 2105583) (lf 90164517175304) (lf 2105583) (lf 2105583))) (node (node (lf 10805813397) (lf 14631329882) (lf 1062970465587003462) (lf 10805813397)) (node (lf 2072769) (lf 9298023799943902789678) (lf 2072769) (lf 2072769)) (node (lf 66528037642281) (lf 1062972118612672548) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326229) (lf 747674507178983436) (lf 3326229) (lf 3326229)))) (node (node (node (lf 79790579942186610048679940) (lf 3342667) (lf 8707691946493453205524) (lf 79790579942186610048679940)) (node (lf 88859811120685952419553314) (lf 7084333429808762830864) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 16174932113) (lf 1135012667535818816) (lf 16174932113) (lf 16174932113)) (node (lf 16443662515) (lf 1004413779926663224) (lf 16443662515) (lf 16443662515))) (node (node (lf 10035244966473436872716) (lf 3539321) (lf 8707664934791293583398) (lf 10035244966473436872716)) (node (lf 1941645) (lf 7084369463003828371480) (lf 1941645) (lf 1941645)) (node (lf 120410684874907) (lf 122609640030216) (lf 120410684874907) (lf 120410684874907)) (node (lf 8255266907) (lf 1004423677276291154) (lf 8255266907) (lf 8255266907))) (node (node (lf 31338296188937) (lf 107212853379100) (lf 1099008059235991600) (lf 31338296188937)) (node (lf 9076653869361651925158) (lf 8855220874082240544808) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 942183) (lf 105013293121556) (lf 942183) (lf 942183)) (node (lf 8658067553) (lf 101158828245000) (lf 8658067553) (lf 8658067553))) (node (node (lf 188431) (lf 878307492936286266) (lf 1098993765584797778) (lf 188431)) (node (lf 11806492703664705503264) (lf 138550679928886) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 16846250187) (lf 1062954526560845862) (lf 16846250187) (lf 16846250187)) (node (lf 3473695) (lf 990868890009862156) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359023) (lf 909804095509413900) (lf 77978150488493595035746308)) (node (lf 2214830097) (lf 1008919572671742019) (lf 2214830097) (lf 2214830097)) (node (lf 12027736550504384708614) (lf 131955220676686) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1135039063399416036) (lf 105015708942384) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13624500363) (lf 3440987) (lf 8707854076080038838292) (lf 13624500363)) (node (lf 31339370061863) (lf 9150449830861283524624) (lf 31339370061863) (lf 31339370061863)) (node (lf 1089990970954113218) (lf 1135030259721961556) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1135043461982863588) (lf 122609640030276) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14161240211) (lf 734170311808974864) (lf 8707664936990316838954) (lf 14161240211)) (node (lf 62125695688745) (lf 7084306414808068325404) (lf 62125695688745) (lf 62125695688745)) (node (lf 68725987057749) (lf 860280996711710732) (lf 68725987057749) (lf 68725987057749)) (node (lf 14020102025498824900700) (lf 134148204068959) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 3959644171) (lf 1080971124227833896) (lf 8707773031077955321912) (lf 3959644171)) (node (lf 101717107875993) (lf 9150449844055423057960) (lf 101717107875993) (lf 101717107875993)) (node (lf 7852597349) (lf 1099000914557960212) (lf 7852597349) (lf 7852597349)) (node (lf 3195139) (lf 129749620391944) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1089541) (lf 3326265) (lf 1098955282677825548) (lf 1089541)) (node (lf 12953329809) (lf 1117015865977405536) (lf 12953329809) (lf 12953329809)) (node (lf 6241738821) (lf 138553095848026) (lf 6241738821) (lf 6241738821)) (node (lf 16040911023) (lf 12818645040) (lf 16040911023) (lf 16040911023))) (node (node (lf 10537246853) (lf 3342691) (lf 1098968476816900132) (lf 10537246853)) (node (lf 101716168335525) (lf 8264843990133075312664) (lf 101716168335525) (lf 101716168335525)) (node (lf 1761367) (lf 14965850175) (lf 1761367) (lf 1761367)) (node (lf 16712130743) (lf 122609103093830) (lf 16712130743) (lf 16712130743))) (node (node (lf 702645114753925252) (lf 1135014318145765392) (lf 101159633616944) (lf 702645114753925252)) (node (lf 11289920813158002606098) (lf 10469670940) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1135030266232520860) (lf 122604942311436) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16980484317) (lf 738671705165299720) (lf 16980484317) (lf 16980484317))) (node (node (lf 10477894764999764770828) (lf 12214255651) (lf 1098989367538040900) (lf 10477894764999764770828)) (node (lf 12550824107) (lf 117659421818926) (lf 12550824107) (lf 12550824107)) (node (lf 7047274567) (lf 909832139095752740) (lf 7047274567) (lf 7047274567)) (node (lf 3244301) (lf 7453151215494289850380) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1006706695) (lf 3260741) (lf 909808493555744788) (lf 1006706695)) (node (lf 10773348921001831055364) (lf 8264843985735028801552) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12322848423038629232654) (lf 9150666024534118629430) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 17248952557) (lf 105015306682418) (lf 17248952557) (lf 17248952557))) (node (node (lf 11745222791) (lf 3506545) (lf 9002956954059747770404) (lf 11745222791)) (node (lf 12550758539) (lf 8264925054926368129048) (lf 12550758539) (lf 12550758539)) (node (lf 136354475983000) (lf 101161445556232) (lf 136354475983000) (lf 136354475983000)) (node (lf 16712130745) (lf 990902981514461258) (lf 16712130745) (lf 16712130745))) (node (node (lf 12282159251) (lf 981891931351760920) (lf 945866977925742640) (lf 12282159251)) (node (lf 93696104730989123407855638) (lf 1008892084881096732) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12987084341976450695200) (lf 1098983321835044876) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056431) (lf 1098968476816801800) (lf 2056431) (lf 2056431))) (node (node (lf 10537312397) (lf 16644333688) (lf 945866979402203210) (lf 10537312397)) (node (lf 1564735) (lf 1135002771931168814) (lf 1564735) (lf 1564735)) (node (lf 13282196226605860044840) (lf 105014500917286) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3490073) (lf 747674508655378444) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9740061028098951421958) (lf 3359055) (lf 945837291111743508) (lf 9740061028098951421958)) (node (lf 96218610196615) (lf 102264245534736) (lf 96218610196615) (lf 96218610196615)) (node (lf 16175079569) (lf 8855446067257749012544) (lf 16175079569) (lf 16175079569)) (node (lf 16846315699) (lf 990893079467360312) (lf 16846315699) (lf 16846315699))) (node (node (lf 10805715085) (lf 3391869) (lf 8117396146029278461990) (lf 10805715085)) (node (lf 26941189349391) (lf 7084387477402337886232) (lf 26941189349391) (lf 26941189349391)) (node (lf 8191345281055680184474) (lf 12818645000) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599003) (lf 1062964968028889170) (lf 16980599003) (lf 16980599003))) (node (node (lf 10330428896601853558792) (lf 1135014318951071772) (lf 1062947375842623538) (lf 10330428896601853558792)) (node (lf 1515577) (lf 113260972589096) (lf 1515577) (lf 1515577)) (node (lf 1925349) (lf 81370236370964) (lf 1925349) (lf 1925349)) (node (lf 8658034753) (lf 129749620228104) (lf 8658034753) (lf 8658034753))) (node (node (lf 1319063) (lf 1008913531397734458) (lf 9003074078436385194076) (lf 1319063)) (node (lf 1153027620231119008) (lf 117660227125306) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1941613) (lf 860285396771553322) (lf 1941613) (lf 1941613)) (node (lf 3195173) (lf 801717704049704972) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335429) (lf 3244337) (lf 1098955282677547020) (lf 1335429)) (node (lf 4362346521) (lf 119859854393428) (lf 4362346521) (lf 4362346521)) (node (lf 7181295691) (lf 14630469716) (lf 7181295691) (lf 7181295691)) (node (lf 7584210991) (lf 12818350128) (lf 7584210991) (lf 7584210991))) (node (node (lf 1946263563) (lf 3178845) (lf 9003074038853966594068) (lf 1946263563)) (node (lf 57728185999399) (lf 1080943082922999824) (lf 57728185999399) (lf 57728185999399)) (node (lf 8929206034056095482002) (lf 8855446079352376918102) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 138554908754148) (lf 6979878975) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 15944596496403) (lf 9663963152) (lf 828755796904312874) (lf 15944596496403)) (node (lf 35737416572945) (lf 9297915703657241051164) (lf 35737416572945) (lf 35737416572945)) (node (lf 68725987057693) (lf 122604942131212) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067180253) (lf 738667307118723080) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10537361555) (lf 11678277678) (lf 9003002001051137835064) (lf 10537361555)) (node (lf 136902151184537) (lf 981877083783987240) (lf 136902151184537) (lf 136902151184537)) (node (lf 7315693637) (lf 105014366699556) (lf 7315693637) (lf 7315693637)) (node (lf 3293443) (lf 1098989367538040840) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630585349) (lf 3506491) (lf 7748371182666264117268) (lf 4630585349)) (node (lf 303139) (lf 6420151563962208682000) (lf 303139) (lf 303139)) (node (lf 6241738765) (lf 136355548954736) (lf 6241738765) (lf 6241738765)) (node (lf 62129856946281) (lf 134153237332016) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3154255887) (lf 3342697) (lf 828752498369429540) (lf 3154255887)) (node (lf 101166412513444) (lf 6715371531134182948888) (lf 101166412513444) (lf 101166412513444)) (node (lf 16577650899) (lf 122604941836296) (lf 16577650899) (lf 16577650899)) (node (lf 16577650871) (lf 120959097602118) (lf 16577650871) (lf 16577650871))) (node (node (lf 85771907383428) (lf 878297595049787416) (lf 1062950674377408560) (lf 85771907383428)) (node (lf 133602945163411) (lf 131951865233436) (lf 133602945163411) (lf 133602945163411)) (node (lf 1826911) (lf 945860934504169484) (lf 1826911) (lf 1826911)) (node (lf 1007735) (lf 945837291111350280) (lf 1007735) (lf 1007735))) (node (node (lf 10478164980977407000588) (lf 12885426211) (lf 120953259130948) (lf 10478164980977407000588)) (node (lf 138001260109995) (lf 138550143057966) (lf 138001260109995) (lf 138001260109995)) (node (lf 7986798631) (lf 1004418176631062564) (lf 7986798631) (lf 7986798631)) (node (lf 3408145) (lf 8707529812508821061644) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4765048839) (lf 3211591) (lf 1062930883168043028) (lf 4765048839)) (node (lf 15369281669) (lf 92368640737296) (lf 15369281669) (lf 15369281669)) (node (lf 13893197967) (lf 8265069188806141919290) (lf 13893197967) (lf 13893197967)) (node (lf 7852679219) (lf 1098983324385181746) (lf 7852679219) (lf 7852679219))) (node (node (lf 1187857) (lf 3309941) (lf 1062939679261524004) (lf 1187857)) (node (lf 11476967565) (lf 102264782405656) (lf 11476967565) (lf 11476967565)) (node (lf 104576584825608357357961242) (lf 14965833736) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249018041) (lf 111057654505546) (lf 17249018041) (lf 17249018041))) (node (node (lf 14429905047) (lf 756694358065217564) (lf 990907372917112880) (lf 14429905047)) (node (lf 101717107957911) (lf 8265123215508996046876) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101304993) (lf 738671709124853780) (lf 15101304993) (lf 15101304993)) (node (lf 2023615) (lf 990883183660941320) (lf 2023615) (lf 2023615))) (node (node (lf 8117288054694580748428) (lf 878304194132918326) (lf 9003002010946742485066) (lf 8117288054694580748428)) (node (lf 516143) (lf 9298167915131978907694) (lf 516143) (lf 516143)) (node (lf 7315742795) (lf 105014501081126) (lf 7315742795) (lf 7315742795)) (node (lf 3391773) (lf 765688907030675468) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2885804043) (lf 3162451) (lf 1098959680724041748) (lf 2885804043)) (node (lf 100617059360903) (lf 117657408552976) (lf 100617059360903) (lf 100617059360903)) (node (lf 63227757764691) (lf 9298239982621621616704) (lf 63227757764691) (lf 63227757764691)) (node (lf 66528306159701) (lf 1062954527768805432) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1812111379) (lf 3506557) (lf 945847186716393510) (lf 1812111379)) (node (lf 91277957943849737030778894) (lf 9150449835259330035736) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1810525) (lf 129757338238984) (lf 1810525) (lf 1810525)) (node (lf 16846250203) (lf 120959097700444) (lf 16846250203) (lf 16846250203))) (node (node (lf 10268893333) (lf 13087604776) (lf 909828284765208632) (lf 10268893333)) (node (lf 31339772715033) (lf 123156577386536) (lf 31339772715033) (lf 31339772715033)) (node (lf 1925351) (lf 1004413777510744084) (lf 1925351) (lf 1925351)) (node (lf 17249050873) (lf 1098976173398310920) (lf 17249050873) (lf 17249050873))) (node (node (lf 1269911) (lf 963877535526600768) (lf 1269911) (lf 1269911)) (node (lf 614467) (lf 136351925076026) (lf 614467) (lf 614467)) (node (lf 68727060930661) (lf 122606955561002) (lf 68727060930661) (lf 68727060930661)) (node (lf 3326245) (lf 7453313345080875483148) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 90117) (lf 3309863) (lf 76970512121868) (lf 90117)) (node (lf 1564823) (lf 1080971125838446656) (lf 1564823) (lf 1564823)) (node (lf 5704818693) (lf 119859653066816) (lf 5704818693) (lf 5704818693)) (node (lf 139104396091627) (lf 990896932791222314) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10403029131) (lf 3375445) (lf 909808495569223700) (lf 10403029131)) (node (lf 8486322021408760414342) (lf 138548129792016) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 102157552558725185994768402) (lf 9150593980134220103758) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13724936103172250681444) (lf 6375915588) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10134659219) (lf 3441023) (lf 9002956955159259398182) (lf 10134659219)) (node (lf 855780147877691534) (lf 8265123213309972791320) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6241869909) (lf 666609717040283660) (lf 6241869909) (lf 6241869909)) (node (lf 68727732084845) (lf 1062972122370768988) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12416458905) (lf 92369916166184) (lf 1098979471933341752) (lf 12416458905)) (node (lf 66524816023577) (lf 819747496795750440) (lf 66524816023577) (lf 66524816023577)) (node (lf 1925315) (lf 1004423673115541524) (lf 1925315) (lf 1925315)) (node (lf 17249018049) (lf 101162049536008) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1597575) (lf 3309875) (lf 8117513225325939146764) (lf 1597575)) (node (lf 10805813401) (lf 1008923977362178134) (lf 10805813401) (lf 10805813401)) (node (lf 129207314800843) (lf 119861129461846) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194347) (lf 14965850160) (lf 16175194347) (lf 16175194347))) (node (node (lf 9887580933094851559428) (lf 3473761) (lf 801730896981262372) (lf 9887580933094851559428)) (node (lf 31338833158153) (lf 9298275985030361579536) (lf 31338833158153) (lf 31338833158153)) (node (lf 46734814781461) (lf 9298167939321234718810) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147479) (lf 129749620613188) (lf 8121147479) (lf 8121147479))) (node (node (lf 83418980732527781374738436) (lf 927848735286345744) (lf 8707809052178392956970) (lf 83418980732527781374738436)) (node (lf 11216124835161333678120) (lf 8855220867485170778140) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 105181121531399715726983196) (lf 828739303625916428) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 17249050869) (lf 76970377445384) (lf 17249050869) (lf 17249050869))) (node (node (lf 14698111123) (lf 107214061338670) (lf 6979895364) (lf 14698111123)) (node (lf 1116994424628641944) (lf 8855446054063609479208) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 16443613413) (lf 828752497765449764) (lf 16443613413) (lf 16443613413)) (node (lf 3178761) (lf 1062970465587003400) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630683653) (lf 3440961) (lf 747678906567671828) (lf 4630683653)) (node (lf 1368227) (lf 8043465042451602014224) (lf 1368227) (lf 1368227)) (node (lf 7315628045) (lf 8043645207327418089526) (lf 7315628045) (lf 7315628045)) (node (lf 70926084186161) (lf 122607492431922) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 5301985295) (lf 3211631) (lf 90166933356580) (lf 5301985295)) (node (lf 58827831894059) (lf 9150341748868272947224) (lf 58827831894059) (lf 58827831894059)) (node (lf 15101255833) (lf 122606552645640) (lf 15101255833) (lf 15101255833)) (node (lf 66528306077753) (lf 129755190755398) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3691192343) (lf 878304192119652376) (lf 120952453627952) (lf 3691192343)) (node (lf 1089973376418857106) (lf 8265006121918684200988) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1843423) (lf 1004423672578670604) (lf 1843423) (lf 1843423)) (node (lf 115457138689183988937637950) (lf 747687700647411720) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10537361549) (lf 1597524) (lf 1099008059235991620) (lf 10537361549)) (node (lf 2072763) (lf 864786791604420654) (lf 2072763) (lf 2072763)) (node (lf 66528037642343) (lf 90166933577764) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195157) (lf 8117306059743079727116) (lf 3195157) (lf 3195157)))) (node (node (node (lf 22541129293831) (lf 3162443) (lf 7748461254658811691028) (lf 22541129293831)) (node (lf 56628540203047) (lf 8855193839290336739344) (lf 56628540203047) (lf 56628540203047)) (node (lf 1695889) (lf 1008911876090396736) (lf 1695889) (lf 1695889)) (node (lf 16577896691) (lf 101161445670968) (lf 16577896691) (lf 16577896691))) (node (node (lf 26940249612297) (lf 3424633) (lf 91264163119142) (lf 26940249612297)) (node (lf 1351821) (lf 131951596797976) (lf 1351821) (lf 1351821)) (node (lf 138003542139083) (lf 122609103093768) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615707) (lf 1098989372571549770) (lf 8389615707) (lf 8389615707))) (node (node (lf 31337759301641) (lf 878304192388087836) (lf 1098999263142838320) (lf 31337759301641)) (node (lf 135801968418983) (lf 7084333443002902364200) (lf 135801968418983) (lf 135801968418983)) (node (lf 876645) (lf 860285395295158292) (lf 876645) (lf 876645)) (node (lf 2105473) (lf 909820588183601160) (lf 2105473) (lf 2105473))) (node (node (lf 221207) (lf 1008913531129298998) (lf 8707854110164899299410) (lf 221207)) (node (lf 1581121) (lf 123157516910646) (lf 1581121) (lf 1581121)) (node (lf 15906726091) (lf 1004418176765280294) (lf 15906726091) (lf 15906726091)) (node (lf 3359007) (lf 76970377740300) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 155655) (lf 3260715) (lf 76972793823244) (lf 155655)) (node (lf 8191210140627507527822) (lf 963883583041880142) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12027736550504854511682) (lf 138551351017536) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16175177957) (lf 1062972119015325738) (lf 16175177957) (lf 16175177957))) (node (node (lf 13624270987) (lf 3490135) (lf 945837292588253204) (lf 13624270987)) (node (lf 31338833174565) (lf 7896071233846752313360) (lf 31338833174565) (lf 31338833174565)) (node (lf 133605361377491) (lf 1135026961187029076) (lf 133605361377491) (lf 133605361377491)) (node (lf 13724936103172250566740) (lf 122609103093828) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 12013723795) (lf 1597475) (lf 93463052156970) (lf 12013723795)) (node (lf 8781505959233624260750) (lf 9298167903037351002136) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6241869853) (lf 1004392886252634124) (lf 6241869853) (lf 6241869853)) (node (lf 14020102025499227619436) (lf 129749620686943) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 3959660571) (lf 981891932425502760) (lf 1062950674377523256) (lf 3959660571)) (node (lf 106115288719529) (lf 864783493069537320) (lf 106115288719529) (lf 106115288719529)) (node (lf 8929278100447367282850) (lf 1062930883168428052) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9482761497348356702400) (lf 115454224400392) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1335443) (lf 3506487) (lf 8707854071681992327180) (lf 1335443)) (node (lf 10805780625) (lf 1080983770423492698) (lf 10805780625) (lf 10805780625)) (node (lf 1053955576127045770) (lf 123159932829786) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943823) (lf 122609640030256) (lf 16040943823) (lf 16040943823))) (node (node (lf 86321394720901) (lf 3162467) (lf 990882084149395492) (lf 86321394720901)) (node (lf 57728186064937) (lf 7084252369413516525592) (lf 57728186064937) (lf 57728186064937)) (node (lf 64327672045589) (lf 122606552866852) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130803) (lf 134155384815684) (lf 16712130803) (lf 16712130803))) (node (node (lf 10182981046451145187332) (lf 1008913528579162128) (lf 990889780730806320) (lf 10182981046451145187332)) (node (lf 32439284424723) (lf 102265050841116) (lf 32439284424723) (lf 32439284424723)) (node (lf 139103322218653) (lf 122604942295052) (lf 139103322218653) (lf 139103322218653)) (node (lf 139104664527069) (lf 76972793364488) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8043618171440365453450) (lf 1008913530592428078) (lf 990902974870536260) (lf 8043618171440365453450)) (node (lf 11584834533905444192282) (lf 102266258800686) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1892455) (lf 105014366879780) (lf 1892455) (lf 1892455)) (node (lf 3293449) (lf 666609713886167052) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074183301) (lf 3547567) (lf 828743699055116308) (lf 11074183301)) (node (lf 1315073083908046852) (lf 6198808649475800924176) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1495254456089477132) (lf 1008906378532257846) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 13577380161132323209264) (lf 990896933328093234) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 13892722831) (lf 3441009) (lf 909817291662245924) (lf 13892722831)) (node (lf 12550791339) (lf 7084333434206809341976) (lf 12550791339) (lf 12550791339)) (node (lf 2040033) (lf 14965669896) (lf 2040033) (lf 2040033)) (node (lf 13872528070710259417144) (lf 134148203995206) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10268893319) (lf 107212584943640) (lf 120952453644336) (lf 10268893319)) (node (lf 30239992635415) (lf 7896134290838605381660) (lf 30239992635415) (lf 30239992635415)) (node (lf 1843297) (lf 1062954524816015372) (lf 1843297) (lf 1843297)) (node (lf 2105567) (lf 990882084149297160) (lf 2105567) (lf 2105567))) (node (node (lf 10805813389) (lf 15033983072) (lf 1098999263142838342) (lf 10805813389)) (node (lf 16980123805) (lf 8265069182209072152622) (lf 16980123805) (lf 16980123805)) (node (lf 13282196226605860044900) (lf 1098983323445657636) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3375385) (lf 6567788564747913576460) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9739988966106397196292) (lf 3375437) (lf 9002839851673342902292) (lf 9739988966106397196292)) (node (lf 88859811084653856798556166) (lf 783705505637187600) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1974497) (lf 8265105220901695832128) (lf 1974497) (lf 1974497)) (node (lf 16577880275) (lf 945860937456959544) (lf 16577880275) (lf 16577880275))) (node (node (lf 10035244966473436872712) (lf 3187075) (lf 828753595465138214) (lf 10035244966473436872712)) (node (lf 129753781928076) (lf 819738700702728216) (lf 129753781928076) (lf 129753781928076)) (node (lf 138003407855771) (lf 120959097602056) (lf 138003407855771) (lf 138003407855771)) (node (lf 8255135803) (lf 115461539561554) (lf 8255135803) (lf 8255135803))) (node (node (lf 84626873552489231146975240) (lf 981891931620196380) (lf 97861233049650) (lf 84626873552489231146975240)) (node (lf 9076653869361651925142) (lf 100066832859176) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 942187) (lf 81370236354580) (lf 942187) (lf 942187)) (node (lf 8658067521) (lf 4563795976) (lf 8658067521) (lf 8658067521))) (node (node (lf 778263) (lf 107214866645050) (lf 9003074072938827055186) (lf 778263)) (node (lf 96718788228421268019740704) (lf 105565599039546) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16846250155) (lf 1062972118746890278) (lf 16846250155) (lf 16846250155)) (node (lf 3490079) (lf 76972793659404) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1106053) (lf 3506479) (lf 945832893065248780) (lf 1106053)) (node (lf 4362346525) (lf 1008919579315667022) (lf 4362346525) (lf 4362346525)) (node (lf 98531217821735768159698950) (lf 136353267253326) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1957999) (lf 101161445556272) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 3473755) (lf 9003001981259928535060) (lf 1155085)) (node (lf 26940786663433) (lf 7896134284241535614992) (lf 26940786663433) (lf 26940786663433)) (node (lf 981902380672499858) (lf 1117024657037197396) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1135043461982863588) (lf 120959097602116) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14161436819) (lf 878285499884830736) (lf 828755794488393770) (lf 14161436819)) (node (lf 35737416622097) (lf 756690504942682140) (lf 35737416622097) (lf 35737416622097)) (node (lf 53332555767837) (lf 765688908842614796) (lf 53332555767837) (lf 53332555767837)) (node (lf 139105067245805) (lf 1099008064269221996) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 6107127819) (lf 1116985077504344104) (lf 9002956965054864048184) (lf 6107127819)) (node (lf 136901614297257) (lf 9298023796645367906344) (lf 136901614297257) (lf 136901614297257)) (node (lf 7047258181) (lf 860278799299035172) (lf 7047258181) (lf 7047258181)) (node (lf 3219847) (lf 134148203773960) (lf 3219847) (lf 3219847)))) (node (node (node (lf 872488965) (lf 3359035) (lf 9003074034455920082956) (lf 872488965)) (node (lf 15100813457) (lf 1135030264486920288) (lf 15100813457) (lf 15100813457)) (node (lf 7315480645) (lf 131956428636256) (lf 7315480645) (lf 7315480645)) (node (lf 16040714415) (lf 6980100144) (lf 16040714415) (lf 16040714415))) (node (node (lf 702640716170477700) (lf 3178857) (lf 8117369123332002562084) (lf 702640716170477700)) (node (lf 101166412513444) (lf 8855139800492854706200) (lf 101166412513444) (lf 101166412513444)) (node (lf 65426781003847) (lf 134153237332063) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577880279) (lf 115461539381318) (lf 16577880279) (lf 16577880279))) (node (node (lf 702645114753925252) (lf 756694357796782104) (lf 909828284765110320) (lf 702645114753925252)) (node (lf 11289920815357025861650) (lf 117658213859356) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1135030266232520860) (lf 909832137485139980) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9445872513900345131228) (lf 81367081844744) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 85837127537679366701088780) (lf 12214362166) (lf 990907372917112900) (lf 85837127537679366701088780)) (node (lf 12550824091) (lf 123156980039726) (lf 12550824091) (lf 12550824091)) (node (lf 7047274535) (lf 1004413778584485924) (lf 7047274535) (lf 7047274535)) (node (lf 3260685) (lf 7748299120674179547148) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2617319431) (lf 3293509) (lf 945837291111579668) (lf 2617319431)) (node (lf 1315106069256880132) (lf 9150287701274697891856) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12322920488879339945998) (lf 7600923351756606799930) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 140753663541484) (lf 1062954527366152242) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 13892706439) (lf 3539313) (lf 990882084955062308) (lf 13892706439)) (node (lf 15772115115) (lf 9150368770466037219352) (lf 15772115115) (lf 15772115115)) (node (lf 1794139) (lf 122607894986760) (lf 1794139) (lf 1794139)) (node (lf 17249018101) (lf 990902975072010314) (lf 17249018101) (lf 17249018101))) (node (node (lf 14429642899) (lf 1008913529116033048) (lf 990902974870536240) (lf 14429642899)) (node (lf 93696104730989123407757334) (lf 1080949679992766492) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12987084341976450695200) (lf 1098955282677751820) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056383) (lf 91262686642184) (lf 2056383) (lf 2056383))) (node (node (lf 121506572181645) (lf 16643981379) (lf 9002956974950468698186) (lf 121506572181645)) (node (lf 532543) (lf 8855419035764380090414) (lf 532543) (lf 532543)) (node (lf 13282196226605860028456) (lf 1004400584578973734) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3522841) (lf 747674510937079820) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9740061028098951421956) (lf 3408207) (lf 990873288056537108) (lf 9740061028098951421956)) (node (lf 127005338443943) (lf 105562780467216) (lf 127005338443943) (lf 127005338443943)) (node (lf 131956429406352) (lf 9150593972437638709312) (lf 131956429406352) (lf 131956429406352)) (node (lf 16309182643) (lf 1004423675531460664) (lf 16309182643) (lf 16309182643))) (node (node (lf 87970662170764) (lf 3416479) (lf 828753597881057318) (lf 87970662170764)) (node (lf 61026049777679) (lf 7600923333064909127704) (lf 61026049777679) (lf 61026049777679)) (node (lf 9224371956933029675162) (lf 6980100104) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980598971) (lf 1062972121699680338) (lf 16980598971) (lf 16980598971))) (node (node (lf 10330428900450345598984) (lf 783718705078321192) (lf 9003001997752602951730) (lf 10330428900450345598984)) (node (lf 35737953558569) (lf 11274977320) (lf 35737953558569) (lf 35737953558569)) (node (lf 1990885) (lf 122605479182356) (lf 1990885) (lf 1990885)) (node (lf 8657969249) (lf 134148203610120) (lf 8657969249) (lf 8657969249))) (node (node (lf 1319055) (lf 1135014320964337722) (lf 1099008059235991656) (lf 1319055)) (node (lf 1597507) (lf 119859250413626) (lf 1597507) (lf 1597507)) (node (lf 68727060930667) (lf 860288695306485802) (lf 68727060930667) (lf 68727060930667)) (node (lf 3227941) (lf 801717706465624076) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597573) (lf 3309873) (lf 8117477196528920117260) (lf 1597573)) (node (lf 6509830169) (lf 123158389325908) (lf 6509830169) (lf 6509830169)) (node (lf 5302214667) (lf 15033172052) (lf 5302214667) (lf 5302214667)) (node (lf 7449960527) (lf 6375899184) (lf 7449960527) (lf 7449960527))) (node (node (lf 15944059559941) (lf 3318163) (lf 747687701318516772) (lf 15944059559941)) (node (lf 57727112241161) (lf 8265105194513416765456) (lf 57727112241161) (lf 57727112241161)) (node (lf 51132995625029) (lf 9298167937122211463254) (lf 51132995625029) (lf 51132995625029)) (node (lf 138555110105316) (lf 12818645060) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 46730922074131) (lf 13087408144) (lf 8707691958588081111082) (lf 46730922074131)) (node (lf 62126769446953) (lf 95667980976156) (lf 62126769446953) (lf 62126769446953)) (node (lf 8389369941) (lf 860285394758287372) (lf 8389369941) (lf 8389369941)) (node (lf 16980599021) (lf 747674506507681800) (lf 16980599021) (lf 16980599021))) (node (node (lf 10537361547) (lf 11677491246) (lf 1062950674377801784) (lf 10537361547)) (node (lf 136901614182553) (lf 1008898681950863400) (lf 136901614182553) (lf 136901614182553)) (node (lf 7315693605) (lf 90166329212964) (lf 7315693605) (lf 7315693605)) (node (lf 3326211) (lf 990907372917112840) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409392645) (lf 3522875) (lf 8117306064141126238228) (lf 1409392645)) (node (lf 319523) (lf 83572547584016) (lf 319523) (lf 319523)) (node (lf 7315480589) (lf 138554572243056) (lf 7315480589) (lf 7315480589)) (node (lf 62129856946225) (lf 134148203995184) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 5301739535) (lf 3178861) (lf 8707691955289546227748) (lf 5301739535)) (node (lf 12349415590) (lf 7084306412609045069848) (lf 12349415590) (lf 12349415590)) (node (lf 14430134423) (lf 105013292728328) (lf 14430134423) (lf 14430134423)) (node (lf 9150697582724241866934) (lf 120952655151174) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 85772108734596) (lf 10200834072) (lf 1098979471933243440) (lf 85772108734596)) (node (lf 133603213598867) (lf 136349911810076) (lf 133603213598867) (lf 133603213598867)) (node (lf 794719) (lf 945832893937762316) (lf 794719) (lf 794719)) (node (lf 1007727) (lf 990873288056143880) (lf 1007727) (lf 1007727))) (node (node (lf 10478164982626875768844) (lf 12885450816) (lf 1062970465587003460) (lf 10478164982626875768844)) (node (lf 9224227823600260169882) (lf 7084369475098456277038) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6912794663) (lf 990896932388569124) (lf 6912794663) (lf 6912794663)) (node (lf 3457297) (lf 9002677717688710758412) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208351879) (lf 3227975) (lf 1098959680723877908) (lf 11208351879)) (node (lf 1026913085091496068) (lf 6862945479326081286160) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 16040714383) (lf 1008908577555513402) (lf 16040714383) (lf 16040714383)) (node (lf 7986896947) (lf 105015709040696) (lf 7986896947) (lf 7986896947))) (node (node (lf 9346855575561) (lf 3342709) (lf 1098968476817358884) (lf 9346855575561)) (node (lf 15906201765) (lf 105563317338136) (lf 15906201765) (lf 15906201765)) (node (lf 104576584825608357357895706) (lf 12818366472) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153058410315284664) (lf 122609103339594) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 7896026202252887867526) (lf 878297595318222876) (lf 1062964968028782640) (lf 7896026202252887867526)) (node (lf 135802102669491) (lf 9298140883638609985564) (lf 135802102669491) (lf 135802102669491)) (node (lf 17248821469) (lf 860278798225293332) (lf 17248821469) (lf 17248821469)) (node (lf 1958111) (lf 91266444738568) (lf 1958111) (lf 1958111))) (node (node (lf 270363) (lf 878307492667850806) (lf 1062960569982451786) (lf 270363)) (node (lf 1581247) (lf 102266795671606) (lf 1581247) (lf 1581247)) (node (lf 7315742763) (lf 91265841004582) (lf 7315742763) (lf 7315742763)) (node (lf 3440925) (lf 7453250294686092181516) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2885902347) (lf 3195219) (lf 945837291111759892) (lf 2885902347)) (node (lf 127005875364007) (lf 119856431841296) (lf 127005875364007) (lf 127005875364007)) (node (lf 47834460741651) (lf 1008919572671791182) (lf 47834460741651) (lf 47834460741651)) (node (lf 68727329415253) (lf 1062950674377728056) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 3422724115) (lf 3539325) (lf 91266444984358) (lf 3422724115)) (node (lf 96218744414351) (lf 9298023787849274884120) (lf 96218744414351) (lf 96218744414351)) (node (lf 53332555817045) (lf 134153237331976) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846250171) (lf 120953259155548) (lf 16846250171) (lf 16846250171))) (node (node (lf 12416393367) (lf 837761900606865448) (lf 945857082321043512) (lf 12416393367)) (node (lf 66524279136297) (lf 131952670539816) (lf 66524279136297) (lf 66524279136297)) (node (lf 1990887) (lf 945860935041040404) (lf 1990887) (lf 1990887)) (node (lf 17249050865) (lf 101159633616904) (lf 17249050865) (lf 17249050865))) (node (node (lf 1269903) (lf 981891934036115520) (lf 1269903) (lf 1269903)) (node (lf 680003) (lf 138550948364346) (lf 680003) (lf 680003)) (node (lf 7584194661) (lf 105014769532970) (lf 7584194661) (lf 7584194661)) (node (lf 3162407) (lf 7748461250260765179916) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 155653) (lf 3326247) (lf 909804095509397516) (lf 155653)) (node (lf 1826967) (lf 1116999922857476160) (lf 1826967) (lf 1826967)) (node (lf 11953940565910645915652) (lf 123158187999296) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175177963) (lf 1004423674591936554) (lf 16175177963) (lf 16175177963))) (node (node (lf 11476770955) (lf 3359063) (lf 8707773011286746021908) (lf 11476770955)) (node (lf 8486322024707295297670) (lf 819734302656217104) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 102158438002440724053245970) (lf 9298167932724164952142) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13724936103172250681428) (lf 14965850180) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 10403094675) (lf 3473791) (lf 990883184466690086) (lf 10403094675)) (node (lf 1071961176664260774) (lf 9298140881439586730008) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 68725718605909) (lf 1004384090159480844) (lf 68725718605909) (lf 68725718605909)) (node (lf 70926889558125) (lf 1098999268176199772) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 828750302635278484) (lf 107213658685480) (lf 909828284765225016) (lf 828750302635278484)) (node (lf 66524279021593) (lf 9150404808059149271080) (lf 66524279021593) (lf 66524279021593)) (node (lf 1925283) (lf 105013293416468) (lf 1925283) (lf 1925283)) (node (lf 17248952545) (lf 1062950674377408520) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1204363) (lf 3326259) (lf 945832894541742092) (lf 1204363)) (node (lf 10805813393) (lf 1080981571400237142) (lf 10805813393) (lf 10805813393)) (node (lf 129207314768011) (lf 123159664394326) (lf 129207314768011) (lf 129207314768011)) (node (lf 16175194343) (lf 111063492804656) (lf 16175194343) (lf 16175194343))) (node (node (lf 86321394720907) (lf 3490145) (lf 828752495148138532) (lf 86321394720907)) (node (lf 57728185999397) (lf 6198808653873847435288) (lf 57728185999397) (lf 57728185999397)) (node (lf 64327135158293) (lf 9298239996915272777818) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147447) (lf 129757338239044) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182981046451145187346) (lf 107212048072720) (lf 9003001993354556440618) (lf 10182981046451145187346)) (node (lf 11216124826914795094032) (lf 9150368772665060474908) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 139103322218715) (lf 1004403881369075724) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304224653533) (lf 909804095508938760) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12550627467) (lf 963877534318641198) (lf 129749620408388) (lf 12550627467)) (node (lf 1116998273120665752) (lf 9150593959243499175976) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 15906676901) (lf 105014366863396) (lf 15906676901) (lf 15906676901)) (node (lf 3211529) (lf 1098999263142838280) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630814725) (lf 3473729) (lf 7748380189865518874644) (lf 4630814725)) (node (lf 1400995) (lf 8264825971336519286800) (lf 1400995) (lf 1400995)) (node (lf 1495254456089526340) (lf 9150449851752004452406) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 13577380161132323242088) (lf 105015306403890) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9731956875) (lf 3285391) (lf 1062939679261229092) (lf 9731956875)) (node (lf 10994736881380318601250) (lf 9297915701458217795608) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 2040023) (lf 105014500835336) (lf 2040023) (lf 2040023)) (node (lf 13872528070710259515496) (lf 129749620613190) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 5838675991) (lf 864780748853870616) (lf 6979878960) (lf 5838675991)) (node (lf 8929061901273685835922) (lf 8855301932278463594524) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1827035) (lf 105012756545548) (lf 1827035) (lf 1827035)) (node (lf 2105595) (lf 90163174998024) (lf 2105595) (lf 2105595))) (node (node (lf 14832345243) (lf 14362894422) (lf 990907372917112902) (lf 14832345243)) (node (lf 16980074653) (lf 8265006131814288850990) (lf 16980074653) (lf 16980074653)) (node (lf 66527500754985) (lf 1062954526426628132) (lf 66527500754985) (lf 66527500754985)) (node (lf 3277077) (lf 738667311682322444) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13745036271621) (lf 3195211) (lf 8117396136133673811988) (lf 13745036271621)) (node (lf 56628540137479) (lf 9297915697060171284496) (lf 56628540137479) (lf 56628540137479)) (node (lf 16175079631) (lf 1080969471202066496) (lf 16175079631) (lf 16175079631)) (node (lf 16846332147) (lf 122607895101496) (lf 16846332147) (lf 16846332147))) (node (node (lf 10035172900632860393480) (lf 3449251) (lf 91266444820518) (lf 10035172900632860393480)) (node (lf 1941669) (lf 136349643374616) (lf 1941669) (lf 1941669)) (node (lf 121510733373595) (lf 115461539381256) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389615675) (lf 1099000918181838922) (lf 8389615675) (lf 8389615675))) (node (node (lf 18143619751945) (lf 878307490923020316) (lf 129749620686896) (lf 18143619751945)) (node (lf 135801968320663) (lf 783718699776720936) (lf 135801968320663) (lf 135801968320663)) (node (lf 942181) (lf 801722103908155412) (lf 942181) (lf 942181)) (node (lf 8658067577) (lf 990885382684229640) (lf 8658067577) (lf 8658067577))) (node (node (lf 221199) (lf 1080971125167358006) (lf 9003002015344788996178) (lf 221199)) (node (lf 11806208975238511067168) (lf 131953610063926) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 16040943819) (lf 1004423674323501094) (lf 16040943819) (lf 16040943819)) (node (lf 3408159) (lf 909804095509233676) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 286727) (lf 3309867) (lf 1062926485121695756) (lf 286727)) (node (lf 1318945) (lf 981897981551394894) (lf 1318945) (lf 1318945)) (node (lf 12027664488512300269574) (lf 13825114190) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16980517101) (lf 1098983323848310826) (lf 16980517101) (lf 16980517101))) (node (node (lf 11476885643) (lf 3359067) (lf 9002956945263654748180) (lf 11476885643)) (node (lf 22542605918217) (lf 8265006115321614434320) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410953375891) (lf 1080987063388209236) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104933028083) (lf 115461539381316) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14161207443) (lf 107214597963811) (lf 909820588183650346) (lf 14161207443)) (node (lf 35737416622121) (lf 6420223628153316507676) (lf 35737416622121) (lf 35737416622121)) (node (lf 68725718605853) (lf 860278797688422412) (lf 68725718605853) (lf 68725718605853)) (node (lf 14020102025499227619420) (lf 129757338239080) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 6107144219) (lf 1008913530189774888) (lf 8117477220718175928376) (lf 6107144219)) (node (lf 106115288719513) (lf 8265006128515753967656) (lf 106115288719513) (lf 106115288719513)) (node (lf 1876069) (lf 1062972117538930708) (lf 1876069) (lf 1876069)) (node (lf 3162371) (lf 120952453627912) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597587) (lf 3522871) (lf 9003001976861882023948) (lf 1597587)) (node (lf 12953329817) (lf 1135026965952036954) (lf 12953329817) (lf 12953329817)) (node (lf 1053962173196812426) (lf 131956025983066) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943791) (lf 120959097602096) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731940485) (lf 3195235) (lf 90166933192740) (lf 9731940485)) (node (lf 57727649128457) (lf 702645110390882328) (lf 57727649128457) (lf 57727649128457)) (node (lf 64327135043605) (lf 105014367084580) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130791) (lf 111063492804678) (lf 16712130791) (lf 16712130791))) (node (node (lf 86321931657363) (lf 1080971122617221136) (lf 97863514603568) (lf 86321931657363)) (node (lf 63225878470707) (lf 105563585773596) (lf 63225878470707) (lf 63225878470707)) (node (lf 138553499295962) (lf 105012756267020) (lf 138553499295962) (lf 138553499295962)) (node (lf 16980549869) (lf 1062926485121237000) (lf 16980549869) (lf 16980549869))) (node (node (lf 1286173) (lf 1080971124630487086) (lf 111057654333508) (lf 1286173)) (node (lf 11585104751532957909018) (lf 105564793733166) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7449944167) (lf 90166329393188) (lf 7449944167) (lf 7449944167)) (node (lf 3326217) (lf 6789068428839538032652) (lf 3326217) (lf 3326217)))) (node (node (node (lf 90169886736517) (lf 3178821) (lf 81368424251412) (lf 90169886736517)) (node (lf 1315106069458231330) (lf 85771570872336) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 1695823) (lf 8855401025763917086774) (lf 1695823) (lf 1695823)) (node (lf 13577380161132188991536) (lf 990889780932476978) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 11745222795) (lf 3457393) (lf 8707773020082839044132) (lf 11745222795)) (node (lf 11745452171) (lf 7600842268271616311320) (lf 11745452171) (lf 11745452171)) (node (lf 1843353) (lf 105015306240008) (lf 1843353) (lf 1843353)) (node (lf 16712130805) (lf 134155384815686) (lf 16712130805) (lf 16712130805))) (node (node (lf 12282175639) (lf 963859940656201752) (lf 129749620408368) (lf 12282175639)) (node (lf 65424633258023) (lf 8265069172313467502620) (lf 65424633258023) (lf 65424633258023)) (node (lf 1585337444088922204) (lf 1062926485121916940) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2105535) (lf 90166933094408) (lf 2105535) (lf 2105535))) (node (node (lf 121506840682637) (lf 16107724912) (lf 1099008059235991622) (lf 121506840682637)) (node (lf 2072733) (lf 1008901980485746734) (lf 2072733) (lf 2072733)) (node (lf 13282160193960349040680) (lf 1098968476817285156) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3408153) (lf 6789149493632830849036) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9740061023700435124228) (lf 3391821) (lf 81368558632980) (lf 9740061023700435124228)) (node (lf 88859811120682653817520134) (lf 8855220860888101011472) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1843345) (lf 9150548936441364922432) (lf 1843345) (lf 1843345)) (node (lf 16577880243) (lf 1004418177973239864) (lf 16577880243) (lf 16577880243))) (node (node (lf 10035244966473436856328) (lf 3219847) (lf 828753595599355942) (lf 10035244966473436856328)) (node (lf 1433647) (lf 8855256894083166552088) (lf 1433647) (lf 1433647)) (node (lf 138003407790235) (lf 120952655151112) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980599027) (lf 115455701016658) (lf 16980599027) (lf 16980599027))) (node (node (lf 10330320810210796666888) (lf 1008913529384468508) (lf 909824986230325298) (lf 10330320810210796666888)) (node (lf 9076653869361651826838) (lf 102265856147496) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 106994141370981130044981282) (lf 122605479165972) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034801) (lf 120952453464072) (lf 8658034801) (lf 8658034801))) (node (node (lf 86441664369572614215221262) (lf 963877535123947578) (lf 1062970465587101788) (lf 86441664369572614215221262)) (node (lf 12953526433) (lf 113262180548666) (lf 12953526433) (lf 12953526433)) (node (lf 15772246187) (lf 1098983323579875366) (lf 15772246187) (lf 15772246187)) (node (lf 3522847) (lf 1062926485121531916) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1138821) (lf 3178801) (lf 990868890010042380) (lf 1138821)) (node (lf 6509830173) (lf 1080977173353726030) (lf 6509830173) (lf 6509830173)) (node (lf 1663051) (lf 138552290541646) (lf 1663051) (lf 1663051)) (node (lf 7584211047) (lf 122607894986800) (lf 7584211047) (lf 7584211047))) (node (node (lf 15944059559947) (lf 3490139) (lf 1062930883168501780) (lf 15944059559947)) (node (lf 57727649128487) (lf 8265069165716397735952) (lf 57727649128487) (lf 57727649128487)) (node (lf 1089988771729391762) (lf 1135039055815114836) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 138555110105330) (lf 120952655151172) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 7748434236364146507923) (lf 878294295977984016) (lf 7453313361573549899818) (lf 7748434236364146507923)) (node (lf 62126769446959) (lf 8264898035527627112476) (lf 62126769446959) (lf 62126769446959)) (node (lf 8389402717) (lf 1004396184787566604) (lf 8389402717) (lf 8389402717)) (node (lf 139105067245789) (lf 1099008059235991647) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 6107389979) (lf 1135014319756378152) (lf 990893080071340088) (lf 6107389979)) (node (lf 106115288604825) (lf 927833887852838952) (lf 106115288604825) (lf 106115288604825)) (node (lf 7047258149) (lf 1004393987374891044) (lf 7047258149) (lf 7047258149)) (node (lf 3260675) (lf 990902974870536200) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1409359877) (lf 3391803) (lf 738671705970737172) (lf 1409359877)) (node (lf 15101075617) (lf 1117024662070427760) (lf 15101075617) (lf 15101075617)) (node (lf 5033730061) (lf 136354475212896) (lf 5033730061) (lf 5033730061)) (node (lf 8855513644349823500462) (lf 129755190755376) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1171471) (lf 3211625) (lf 828752495953510436) (lf 1171471)) (node (lf 101166412513444) (lf 9297861658262689251352) (lf 101166412513444) (lf 101166412513444)) (node (lf 12618104422856248672278) (lf 105012755791880) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577880247) (lf 115455096930374) (lf 16577880247) (lf 16577880247))) (node (node (lf 85772108734610) (lf 878294296514854936) (lf 990893079265738800) (lf 85772108734610)) (node (lf 102816619585683) (lf 119857237147676) (lf 102816619585683) (lf 102816619585683)) (node (lf 138553297944732) (lf 909804096918732812) (lf 138553297944732) (lf 138553297944732)) (node (lf 1056879) (lf 828743699054886920) (lf 1056879) (lf 1056879))) (node (node (lf 10478164982626875818004) (lf 13087719478) (lf 115455700910148) (lf 10478164982626875818004)) (node (lf 16845856947) (lf 131953073193006) (lf 16845856947) (lf 16845856947)) (node (lf 7449927751) (lf 945860936114782244) (lf 7449927751) (lf 7449927751)) (node (lf 3293453) (lf 8117234002149041668108) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4764803079) (lf 3342661) (lf 990873288056373268) (lf 4764803079)) (node (lf 11342749829) (lf 9297861653864642740240) (lf 11342749829) (lf 11342749829)) (node (lf 12322920488879339913230) (lf 864793388674187322) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1990771) (lf 1062947375842844722) (lf 1990771) (lf 1990771))) (node (node (lf 13892968591) (lf 3178869) (lf 8707854084876131860516) (lf 13892968591)) (node (lf 8633913991695749628042) (lf 9297942723055982067736) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51133398278219) (lf 12818350088) (lf 51133398278219) (lf 51133398278219)) (node (lf 141303956283577) (lf 1004423676739420234) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12282159239) (lf 1080971123154092056) (lf 1062960569982206000) (lf 12282159239)) (node (lf 93696104730988573316399126) (lf 1134992876326518812) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1585337444088922144) (lf 1099000914021089292) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2023663) (lf 828753594659684360) (lf 2023663) (lf 2023663))) (node (node (lf 14832345237) (lf 16644595832) (lf 990902975675990090) (lf 14832345237)) (node (lf 516155) (lf 8855446057362144362542) (lf 516155) (lf 516155)) (node (lf 1925227) (lf 860288695038050342) (lf 1925227) (lf 1925227)) (node (lf 3326235) (lf 8707610877302113878028) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1138699) (lf 3457359) (lf 81370840334356) (lf 1138699)) (node (lf 100616656707719) (lf 113259361976336) (lf 100616656707719) (lf 100616656707719)) (node (lf 1728595) (lf 9298167925027583557696) (lf 1728595) (lf 1728595)) (node (lf 9224480056519836713138) (lf 105015709335608) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1204243) (lf 3441021) (lf 8707691956389057855526) (lf 1204243)) (node (lf 91277957943850287122169870) (lf 8043645190834743672856) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9224371956933029609626) (lf 129755190755336) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846315739) (lf 1098993770618060882) (lf 16846315739) (lf 16846315739))) (node (node (lf 10330428900450345582600) (lf 878297596123529256) (lf 1062947375842918450) (lf 10330428900450345582600)) (node (lf 35737953558553) (lf 117659019165736) (lf 35737953558553) (lf 35737953558553)) (node (lf 1876163) (lf 909832138022010900) (lf 1876163) (lf 1876163)) (node (lf 8657969217) (lf 97861098684424) (lf 8657969217) (lf 8657969217))) (node (node (lf 1564833) (lf 927848738507571264) (lf 1564833) (lf 1564833)) (node (lf 565315) (lf 123157785346106) (lf 565315) (lf 565315)) (node (lf 7584194667) (lf 105014769516586) (lf 7584194667) (lf 7584194667)) (node (lf 3260709) (lf 828739301813977100) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1138823) (lf 3162419) (lf 909804097522712588) (lf 1138823)) (node (lf 4362346513) (lf 131954482479188) (lf 4362346513) (lf 4362346513)) (node (lf 7181393995) (lf 16107044948) (lf 7181393995) (lf 7181393995)) (node (lf 7449927759) (lf 14965833776) (lf 7449927759) (lf 7449927759))) (node (node (lf 1140957189) (lf 3375457) (lf 6789149506826970382372) (lf 1140957189)) (node (lf 31339370061861) (lf 8855446040869469945872) (lf 31339370061861) (lf 31339370061861)) (node (lf 64327672045651) (lf 9150666042126304673878) (lf 64327672045651) (lf 64327672045651)) (node (lf 2023543) (lf 6980100164) (lf 2023543) (lf 2023543))) (node (node (lf 15944596496389) (lf 878301992559493136) (lf 990885382684442666) (lf 15944596496389)) (node (lf 62125695639569) (lf 7084333436405832597532) (lf 62125695639569) (lf 62125695639569)) (node (lf 6241820701) (lf 801717705861644300) (lf 6241820701) (lf 6241820701)) (node (lf 16980599005) (lf 76969035268104) (lf 16980599005) (lf 16980599005))) (node (node (lf 12550643867) (lf 13087653934) (lf 111055641034820) (lf 12550643867)) (node (lf 864792845495894168) (lf 1080956277062533160) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 7852564549) (lf 122606552743972) (lf 7852564549) (lf 7852564549)) (node (lf 3350935) (lf 1062964968028782600) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 3350935) (lf 738671709728833556) (lf 2483134469)) (node (lf 352291) (lf 7084234350616960499728) (lf 352291) (lf 352291)) (node (lf 7315628101) (lf 138555109113976) (lf 7315628101) (lf 7315628101)) (node (lf 62129856913457) (lf 860288695843356722) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5301723147) (lf 3195245) (lf 909817289648930852) (lf 5301723147)) (node (lf 12349415588) (lf 756688305919426584) (lf 12349415588) (lf 12349415588)) (node (lf 1108007568553951382) (lf 81370235961352) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2039929) (lf 122610311200838) (lf 2039929) (lf 2039929))) (node (node (lf 1237015) (lf 10201096216) (lf 4698177584) (lf 1237015)) (node (lf 837769598262853778) (lf 138548935098396) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 778331) (lf 1004418175020449804) (lf 778331) (lf 778331)) (node (lf 1007711) (lf 81370839941128) (lf 1007711) (lf 1007711))) (node (node (lf 86322065875085) (lf 13087801408) (lf 1098999263142838340) (lf 86322065875085)) (node (lf 1581243) (lf 8855256906177794457646) (lf 1581243) (lf 1581243)) (node (lf 16040911015) (lf 990882084351082532) (lf 16040911015) (lf 16040911015)) (node (lf 3490065) (lf 738667307924226060) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208417415) (lf 3260743) (lf 828743699860488212) (lf 11208417415)) (node (lf 1368103) (lf 7084306408210998558736) (lf 1368103) (lf 1368103)) (node (lf 1071978770998050958) (lf 9298086860234290741312) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8255332435) (lf 101161445654584) (lf 8255332435) (lf 8255332435))) (node (node (lf 26939175854093) (lf 3252619) (lf 9003074047650059616292) (lf 26939175854093)) (node (lf 1400973) (lf 113259898847256) (lf 1400973) (lf 1400973)) (node (lf 121510733439179) (lf 6375915528) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056315) (lf 1062960575552520266) (lf 2056315) (lf 2056315))) (node (node (lf 1253401) (lf 10469269532) (lf 1098993765584617520) (lf 1253401)) (node (lf 101717107859607) (lf 8855446047466539712540) (lf 101717107859607) (lf 101717107859607)) (node (lf 2105569) (lf 860280997248581652) (lf 2105569) (lf 2105569)) (node (lf 1958079) (lf 1062940778772611080) (lf 1958079) (lf 1958079))) (node (node (lf 270359) (lf 927848737836482614) (lf 1098989367538286666) (lf 270359)) (node (lf 1564859) (lf 105565330604086) (lf 1564859) (lf 1564859)) (node (lf 7181262891) (lf 122606687125542) (lf 7181262891) (lf 7181262891)) (node (lf 3473693) (lf 765688909446594572) (lf 3473693) (lf 3473693)))) (node (node (node (lf 5033385995) (lf 3277139) (lf 990873288056553492) (lf 5033385995)) (node (lf 6715398561535624495238) (lf 123154966773776) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 63228026200147) (lf 8043744299713359953998) (lf 63228026200147) (lf 63228026200147)) (node (lf 68727597867109) (lf 1062972119954849848) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5570207763) (lf 3359103) (lf 1062940778772856870) (lf 5570207763)) (node (lf 131403384971431) (lf 8265069170114444247064) (lf 131403384971431) (lf 131403384971431)) (node (lf 6510321755) (lf 134148203995144) (lf 6510321755) (lf 6510321755)) (node (lf 16846119099) (lf 122610311299164) (lf 16846119099) (lf 16846119099))) (node (node (lf 101715631349909) (lf 864783498371137576) (lf 990893079265837112) (lf 101715631349909)) (node (lf 66524279136281) (lf 136350717116456) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892547) (lf 945837291984273428) (lf 1892547) (lf 1892547)) (node (lf 17249050849) (lf 101159767834632) (lf 17249050849) (lf 17249050849))) (node (node (lf 1564827) (lf 1008911880586788928) (lf 1564827) (lf 1564827)) (node (lf 1663171) (lf 113262583201856) (lf 1663171) (lf 1663171)) (node (lf 8389533805) (lf 93464864276522) (lf 8389533805) (lf 8389533805)) (node (lf 3211559) (lf 8117396131735627300876) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 286725) (lf 3162411) (lf 945832893065232396) (lf 286725)) (node (lf 1564815) (lf 1135014321366990912) (lf 1564815) (lf 1564815)) (node (lf 56630687948871) (lf 131954281152576) (lf 56630687948871) (lf 56630687948871)) (node (lf 16980484331) (lf 105014769811498) (lf 16980484331) (lf 16980484331))) (node (node (lf 13624254603) (lf 3408215) (lf 9002920916466635718676) (lf 13624254603)) (node (lf 1384489) (lf 7084387473004291375120) (lf 1384489) (lf 1384489)) (node (lf 102158438020455122562727954) (lf 1008926169741606996) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13724918087124272316500) (lf 111063492804676) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12013707411) (lf 3506559) (lf 9003001991155533185062) (lf 12013707411)) (node (lf 1071961176664260750) (lf 8855446045267516456984) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51133398294557) (lf 860277698176778252) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727329366109) (lf 1099000919389798492) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1269787) (lf 963862690173468712) (lf 990893079265853496) (lf 1269787)) (node (lf 11511308769138242404392) (lf 837761895305265192) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1990851) (lf 81370840555540) (lf 1990851) (lf 1990851)) (node (lf 17248952513) (lf 1098979471933243400) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1335435) (lf 3359031) (lf 9002956940865608237068) (lf 1335435)) (node (lf 12953329821) (lf 1135024766928781398) (lf 12953329821) (lf 12953329821)) (node (lf 1053962173398212802) (lf 136353804124246) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194319) (lf 122609103093808) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731940491) (lf 3514795) (lf 90164517273636) (lf 9731940491)) (node (lf 57727112224777) (lf 6420169582758764707864) (lf 57727112224777) (lf 57727112224777)) (node (lf 64327672045637) (lf 9298240000213807661152) (lf 64327672045637) (lf 64327672045637)) (node (lf 7986896983) (lf 134153237332036) (lf 7986896983) (lf 7986896983))) (node (node (lf 10182981044251920580612) (lf 963877532305375248) (lf 1062942977796407338) (lf 10182981044251920580612)) (node (lf 11216124835161333628944) (lf 9297942725255005323292) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 123709890977949) (lf 105012756250636) (lf 123709890977949) (lf 123709890977949)) (node (lf 17249050861) (lf 945832893064773640) (lf 17249050861) (lf 17249050861))) (node (node (lf 14698111115) (lf 981891932828155950) (lf 134148203790404) (lf 14698111115)) (node (lf 1531963) (lf 9298167911833444024360) (lf 1531963) (lf 1531963)) (node (lf 16443547813) (lf 90166329376804) (lf 16443547813) (lf 16443547813)) (node (lf 3227913) (lf 129749620686856) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10000375941) (lf 3506497) (lf 9002758786880050085908) (lf 10000375941)) (node (lf 1466531) (lf 9150269686876188377104) (lf 1466531) (lf 1466531)) (node (lf 1495245658788495372) (lf 8265069186607118663734) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 13577312605488510992432) (lf 122607492448306) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 9731956871) (lf 3375473) (lf 1098968476817063972) (lf 9731956871)) (node (lf 10994736874783047434250) (lf 95667712540696) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1761433) (lf 105014769303560) (lf 1761433) (lf 1761433)) (node (lf 113643749955258445950943288) (lf 129757338239046) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5838921751) (lf 878307490654584856) (lf 129749620391984) (lf 5838921751)) (node (lf 1499191) (lf 9150449837458353291292) (lf 1499191) (lf 1499191)) (node (lf 1827031) (lf 76972794044428) (lf 1827031) (lf 1827031)) (node (lf 2105591) (lf 828752495148040200) (lf 2105591) (lf 2105591))) (node (node (lf 88521223348365) (lf 14630469667) (lf 1062964968028782662) (lf 88521223348365)) (node (lf 1581213) (lf 8855301942174068244526) (lf 1581213) (lf 1581213)) (node (lf 66528037642341) (lf 1062939679261450276) (lf 66528037642341) (lf 66528037642341)) (node (lf 3293461) (lf 8707601870102859120652) (lf 3293461) (lf 3293461)))) (node (node (node (lf 22541666230281) (lf 3244363) (lf 828743702276407316) (lf 22541666230281)) (node (lf 88858040197222780681601030) (lf 95667175669776) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15101190289) (lf 1116998268757901376) (lf 15101190289) (lf 15101190289)) (node (lf 16443662547) (lf 909832140437930040) (lf 16443662547) (lf 16443662547))) (node (node (lf 10035244958226898321416) (lf 3506553) (lf 1062940778772693030) (lf 10035244958226898321416)) (node (lf 15906152589) (lf 138548666662936) (lf 15906152589) (lf 15906152589)) (node (lf 138003407855819) (lf 115455096930312) (lf 138003407855819) (lf 138003407855819)) (node (lf 8255332411) (lf 990907373118521426) (lf 8255332411) (lf 8255332411))) (node (node (lf 31337759285257) (lf 927848736091652124) (lf 134148204068912) (lf 31337759285257)) (node (lf 7010591510958326464662) (lf 8264925063722461151272) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 876647) (lf 860288693830090772) (lf 876647) (lf 876647)) (node (lf 8658067569) (lf 97859890708488) (lf 8658067569) (lf 8658067569))) (node (node (lf 778267) (lf 1135014320695902262) (lf 1062964968028962898) (lf 778267)) (node (lf 11806492703664705568800) (lf 136351656640566) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040943787) (lf 105014501376038) (lf 16040943787) (lf 16040943787)) (node (lf 3440927) (lf 945832893065068556) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 155659) (lf 3326251) (lf 1098955282677530636) (lf 155659)) (node (lf 2214830105) (lf 1008919572671741987) (lf 2214830105) (lf 2214830105)) (node (lf 12027736546106338197510) (lf 123159127523406) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16980484325) (lf 105015306240048) (lf 16980484325) (lf 16980484325))) (node (node (lf 13624369291) (lf 3391835) (lf 990873288862040084) (lf 13624369291)) (node (lf 57727112241189) (lf 8855301925681393827856) (lf 57727112241189) (lf 57727112241189)) (node (lf 133605361344659) (lf 1117015860944044116) (lf 133605361344659) (lf 133605361344659)) (node (lf 139104933028069) (lf 115455096930372) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12013756563) (lf 107215269134371) (lf 990885382684278826) (lf 12013756563)) (node (lf 26941189333009) (lf 92369446043676) (lf 26941189333009) (lf 26941189333009)) (node (lf 6510321749) (lf 1004393985764278284) (lf 6510321749) (lf 6510321749)) (node (lf 14020102025499227553884) (lf 134153237332072) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 6107127827) (lf 1080956280485314600) (lf 909828286778523704) (lf 6107127827)) (node (lf 136902151184567) (lf 8855301938875533361192) (lf 136902151184567) (lf 136902151184567)) (node (lf 7315726437) (lf 1098983322371915796) (lf 7315726437) (lf 7315726437)) (node (lf 3187075) (lf 6979878920) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7158066364012550996100) (lf 3178809) (lf 1062926485121990668) (lf 7158066364012550996100)) (node (lf 15100813465) (lf 1080987068958376032) (lf 15100813465) (lf 15100813465)) (node (lf 8634058124478159274122) (lf 136354072559706) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911055) (lf 122610311200816) (lf 16040911055) (lf 16040911055))) (node (node (lf 10537279629) (lf 3309923) (lf 1062939679261065252) (lf 10537279629)) (node (lf 57728185999369) (lf 8043483061248158040088) (lf 57728185999369) (lf 57728185999369)) (node (lf 12544308438262509879364) (lf 12818571332) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16712130775) (lf 111057050353734) (lf 16712130775) (lf 16712130775))) (node (node (lf 86321931657349) (lf 1116999919636250640) (lf 1062947375842476080) (lf 86321931657349)) (node (lf 63225878437907) (lf 113260167282716) (lf 63225878437907) (lf 63225878437907)) (node (lf 123160135155868) (lf 76972189859852) (lf 123160135155868) (lf 123160135155868)) (node (lf 16980549853) (lf 1098955282677071880) (lf 16980549853) (lf 16980549853))) (node (node (lf 51129237020685) (lf 1116999921649516590) (lf 1062960569982206020) (lf 51129237020685)) (node (lf 11585104751532957843482) (lf 11677630510) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7986815079) (lf 122606552924196) (lf 7986815079) (lf 7986815079)) (node (lf 3178765) (lf 666609715228344332) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1105927) (lf 3195205) (lf 81368558469140) (lf 1105927)) (node (lf 10773348921001831055364) (lf 7084252365015470014480) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 61028197556295) (lf 8265123229802647207990) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194349) (lf 1004423675128807474) (lf 16175194349) (lf 16175194349))) (node (node (lf 13892706443) (lf 3482023) (lf 8117513238520078680100) (lf 13892706443)) (node (lf 15772016811) (lf 8043564126041450856472) (lf 15772016811) (lf 15772016811)) (node (lf 2039961) (lf 105015708942344) (lf 2039961) (lf 2039961)) (node (lf 136905775554745) (lf 1004418179181199434) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14429659287) (lf 963877532842246168) (lf 134148203790384) (lf 14429659287)) (node (lf 93696104730989123407855654) (lf 981870486714220572) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1585320401457348640) (lf 1062972117002059788) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 2056439) (lf 1062939679260966920) (lf 2056439) (lf 2056439))) (node (node (lf 14832378013) (lf 16643981347) (lf 8117513259410799607882) (lf 14832378013)) (node (lf 138551351525532) (lf 1080959575597416494) (lf 138551351525532) (lf 138551351525532)) (node (lf 13282196222757368004648) (lf 1099000915631702052) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3424537) (lf 747674508521160716) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9740061028098481635332) (lf 3457357) (lf 909808493555908628) (lf 9740061028098481635332)) (node (lf 100617059377319) (lf 100065222246416) (lf 100617059377319) (lf 100617059377319)) (node (lf 1974417) (lf 8265123235300205346880) (lf 1974417) (lf 1974417)) (node (lf 16846315731) (lf 990896933730746424) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731956877) (lf 3375485) (lf 7453313359374526644262) (lf 9731956877)) (node (lf 26941189349415) (lf 9150404799263056248856) (lf 26941189349415) (lf 26941189349415)) (node (lf 9224371956933029675210) (lf 122610311200776) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599019) (lf 1062964973599031378) (lf 16980599019) (lf 16980599019))) (node (node (lf 10330428900450345598996) (lf 1080971123422527516) (lf 97863514751026) (lf 10330428900450345598996)) (node (lf 9076653868811560468630) (lf 105564391079976) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892581) (lf 105013293137940) (lf 1892581) (lf 1892581)) (node (lf 8658034785) (lf 6979715080) (lf 8658034785) (lf 8658034785))) (node (node (lf 1319067) (lf 981891933633462330) (lf 1098999263142936668) (lf 1319067)) (node (lf 17248559289) (lf 12482936890) (lf 17248559289) (lf 17248559289)) (node (lf 9224444023324234301610) (lf 1099000915765919782) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3178789) (lf 1098955282677366796) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204357) (lf 3211569) (lf 1062926485121712140) (lf 1204357)) (node (lf 2214797329) (lf 1135020368882270286) (lf 2214797329) (lf 2214797329)) (node (lf 6107553867) (lf 14362001492) (lf 6107553867) (lf 6107553867)) (node (lf 7584211023) (lf 4563918896) (lf 7584211023) (lf 7584211023))) (node (node (lf 1140957195) (lf 3539291) (lf 1098959680724336660) (lf 1140957195)) (node (lf 31338833174537) (lf 1008885487811330064) (lf 31338833174537) (lf 31338833174537)) (node (lf 1089990970752647314) (lf 8265123247394833252438) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 136355885498596) (lf 122610311200836) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1220629) (lf 878297594512916496) (lf 8117396148228301717546) (lf 1220629)) (node (lf 62125695688721) (lf 8855193845887406506012) (lf 62125695688721) (lf 62125695688721)) (node (lf 6510321693) (lf 105012756086796) (lf 6510321693) (lf 6510321693)) (node (lf 16980599029) (lf 1099008066416705644) (lf 16980599029) (lf 16980599029))) (node (node (lf 85232590957988797898440714) (lf 11677319203) (lf 8707854095871248138296) (lf 85232590957988797898440714)) (node (lf 136902151184553) (lf 963862685006069800) (lf 136902151184553) (lf 136902151184553)) (node (lf 7852630117) (lf 860280998322323492) (lf 7852630117) (lf 7852630117)) (node (lf 3285391) (lf 1062960569982205960) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483101701) (lf 3440955) (lf 738671707312914452) (lf 2483101701)) (node (lf 8265006124671490523280) (lf 5756068777307456864272) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 7315628107) (lf 138553498501216) (lf 7315628107) (lf 7315628107)) (node (lf 1974385) (lf 129757338239024) (lf 1974385) (lf 1974385))) (node (node (lf 1140973575) (lf 3309929) (lf 7453313358275015016484) (lf 1140973575)) (node (lf 11342758052) (lf 92369177608216) (lf 11342758052) (lf 11342758052)) (node (lf 12618104422856248573974) (lf 76972189384712) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577781943) (lf 122609640030278) (lf 16577781943) (lf 16577781943))) (node (node (lf 83572884127876) (lf 783715955561054232) (lf 101162049536048) (lf 83572884127876)) (node (lf 133603213631667) (lf 123155772080156) (lf 133603213631667) (lf 133603213631667)) (node (lf 138553499295900) (lf 1004413776973873164) (lf 138553499295900) (lf 138553499295900)) (node (lf 1056863) (lf 81368424022024) (lf 1056863) (lf 1056863))) (node (node (lf 10478164982626875817996) (lf 13087752250) (lf 1098993765584617540) (lf 10478164982626875817996)) (node (lf 16845856939) (lf 136351119769646) (lf 16845856939) (lf 16845856939)) (node (lf 7449927719) (lf 945846088077295652) (lf 7449927719) (lf 7449927719)) (node (lf 3375377) (lf 666609717644263436) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2617368583) (lf 3162439) (lf 81370840170516) (lf 2617368583)) (node (lf 15369314469) (lf 6420223621556246741008) (lf 15369314469) (lf 15369314469)) (node (lf 16040714443) (lf 9150449853951027707962) (lf 16040714443) (lf 16040714443)) (node (lf 7852679251) (lf 1062972119552196658) (lf 7852679251) (lf 7852679251))) (node (node (lf 7600842263877932630150) (lf 3277173) (lf 9003001990056021557284) (lf 7600842263877932630150)) (node (lf 1400997) (lf 100065759117336) (lf 1400997) (lf 1400997)) (node (lf 67626072694811) (lf 6375899144) (lf 67626072694811) (lf 67626072694811)) (node (lf 16712114361) (lf 111063493050442) (lf 16712114361) (lf 16712114361))) (node (node (lf 14429642887) (lf 1135014318682636312) (lf 1098989367538040880) (lf 14429642887)) (node (lf 101717107957927) (lf 8265105201110486532124) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843421) (lf 860277698713649172) (lf 1843421) (lf 1843421)) (node (lf 2023647) (lf 91264028819464) (lf 2023647) (lf 2023647))) (node (node (lf 14832345229) (lf 16913031292) (lf 8707854105766852788298) (lf 14832345229)) (node (lf 516151) (lf 9150593962542034059310) (lf 516151) (lf 516151)) (node (lf 7449976939) (lf 1004403883113906214) (lf 7449976939) (lf 7449976939)) (node (lf 3375389) (lf 6789167508031340363788) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2885787659) (lf 3490127) (lf 1062930883168206868) (lf 2885787659)) (node (lf 127005875314855) (lf 9664364560) (lf 127005875314855) (lf 127005875314855)) (node (lf 50033618231379) (lf 9150666030031676768320) (lf 50033618231379) (lf 50033618231379)) (node (lf 2007157) (lf 101162049855544) (lf 2007157) (lf 2007157))) (node (node (lf 1543675923) (lf 3473789) (lf 909818389160558630) (lf 1543675923)) (node (lf 91277957943850287122137102) (lf 8265006119719660945432) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 9224371956382669815962) (lf 129749620613128) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846315707) (lf 1099000918718709842) (lf 16846315707) (lf 16846315707))) (node (node (lf 101715094462613) (lf 11275624488) (lf 101159767932984) (lf 101715094462613)) (node (lf 66524816023607) (lf 119858042454056) (lf 66524816023607) (lf 66524816023607)) (node (lf 1876131) (lf 909808494965243924) (lf 1876131) (lf 1876131)) (node (lf 8657838145) (lf 945853783786012680) (lf 8657838145) (lf 8657838145))) (node (node (lf 1826977) (lf 107215269298240) (lf 1826977) (lf 1826977)) (node (lf 581699) (lf 131953878499386) (lf 581699) (lf 581699)) (node (lf 8389501035) (lf 93464864260138) (lf 8389501035) (lf 8389501035)) (node (lf 3309861) (lf 828739301948194828) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204359) (lf 3195187) (lf 8707773006888699510796) (lf 1204359)) (node (lf 6509830161) (lf 138551552344148) (lf 6509830161) (lf 6509830161)) (node (lf 58829174300683) (lf 16643981396) (lf 58829174300683) (lf 58829174300683)) (node (lf 7449731119) (lf 12818366512) (lf 7449731119) (lf 7449731119))) (node (node (lf 1946296333) (lf 3408225) (lf 747687702660694052) (lf 1946296333)) (node (lf 26940786647049) (lf 9150593946049359642640) (lf 26940786647049) (lf 26940786647049)) (node (lf 51132995624981) (lf 8855446081551400173658) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147507) (lf 14966128708) (lf 8121147507) (lf 8121147507))) (node (node (lf 46731190542357) (lf 878304191582781456) (lf 93465468239914) (lf 46731190542357)) (node (lf 62126769446929) (lf 7600842270470639566876) (lf 62126769446929) (lf 62126769446929)) (node (lf 68725718556701) (lf 1004400582834143244) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224719085) (lf 801717702841434120) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14698127515) (lf 878301994572759086) (lf 115454224416836) (lf 14698127515)) (node (lf 1116998273120780456) (lf 1116985074618368040) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 7852564517) (lf 860285396368900132) (lf 7852564517) (lf 7852564517)) (node (lf 3482023) (lf 1098993765584617480) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630618117) (lf 3375425) (lf 8707601874500905631764) (lf 4630618117)) (node (lf 417827) (lf 7600743184681767469072) (lf 417827) (lf 417827)) (node (lf 6241689613) (lf 7600923349557583544374) (lf 6241689613) (lf 6241689613)) (node (lf 70926084186217) (lf 105015306387506) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 3154239495) (lf 3244397) (lf 945846087204765732) (lf 3154239495)) (node (lf 1400875) (lf 8043537104443686584344) (lf 1400875) (lf 1400875)) (node (lf 1843415) (lf 105014366601224) (lf 1843415) (lf 1843415)) (node (lf 66528440393833) (lf 12818645062) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1677910035) (lf 13087473688) (lf 111055641018416) (lf 1677910035)) (node (lf 1089973376620322978) (lf 864776895999770652) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 778327) (lf 990896930777956364) (lf 778327) (lf 778327)) (node (lf 974959) (lf 1062930883167813640) (lf 974959) (lf 974959))) (node (node (lf 10537361557) (lf 13826023502) (lf 129749620686916) (lf 10537361557)) (node (lf 16980123835) (lf 9150422825756193669166) (lf 16980123835) (lf 16980123835)) (node (lf 16577781927) (lf 1004423674189283364) (lf 16577781927) (lf 16577781927)) (node (lf 3522833) (lf 738667309266403340) (lf 3522833) (lf 3522833)))) (node (node (node (lf 91269532598407) (lf 3293511) (lf 828743699994705940) (lf 91269532598407)) (node (lf 30239724216359) (lf 756683907872915472) (lf 30239724216359) (lf 30239724216359)) (node (lf 1843407) (lf 963875879145603136) (lf 1843407) (lf 1843407)) (node (lf 8255332403) (lf 122607895085112) (lf 8255332403) (lf 8255332403))) (node (node (lf 26939175854089) (lf 3375481) (lf 828753594659766310) (lf 26939175854089)) (node (lf 1941675) (lf 10201235480) (lf 1941675) (lf 1941675)) (node (lf 138003542139091) (lf 14965850120) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615731) (lf 1062960569982378058) (lf 8389615731) (lf 8389615731))) (node (node (lf 13745439023113) (lf 10469531676) (lf 120953259130928) (lf 13745439023113)) (node (lf 135802102669479) (lf 9298167905236374257692) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843361) (lf 105013292957716) (lf 1843361) (lf 1843361)) (node (lf 1827007) (lf 828755793682972680) (lf 1827007) (lf 1827007))) (node (node (lf 270351) (lf 963877534855512118) (lf 9003074068540780544074) (lf 270351)) (node (lf 1564855) (lf 113261912113206) (lf 1564855) (lf 1564855)) (node (lf 16040960235) (lf 122606687141926) (lf 16040960235) (lf 16040960235)) (node (lf 3490077) (lf 801717702841729036) (lf 3490077) (lf 3490077)))) (node (node (node (lf 5033517067) (lf 3293523) (lf 1098959680724058132) (lf 5033517067)) (node (lf 8486322024707362447522) (lf 131951059927056) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 63228026216531) (lf 8265105228598277226574) (lf 63228026216531) (lf 63228026216531)) (node (lf 68727597867093) (lf 1098983324787834936) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3422773267) (lf 3383707) (lf 1098969576328691750) (lf 3422773267)) (node (lf 131403384971407) (lf 1008889885857841176) (lf 131403384971407) (lf 131403384971407)) (node (lf 68725987057755) (lf 134155384815624) (lf 68725987057755) (lf 68725987057755)) (node (lf 9298289549712696230074) (lf 1062970471157170268) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10805780629) (lf 927833893154439208) (lf 101162049634360) (lf 10805780629)) (node (lf 35737953443865) (lf 138549740404776) (lf 35737953443865) (lf 35737953443865)) (node (lf 1892515) (lf 990896931314827284) (lf 1892515) (lf 1892515)) (node (lf 17249050817) (lf 909828284765110280) (lf 17249050817) (lf 17249050817))) (node (node (lf 1826971) (lf 1008913531800387648) (lf 1826971) (lf 1826971)) (node (lf 1728707) (lf 12885590080) (lf 1728707) (lf 1728707)) (node (lf 8389501029) (lf 122606955577386) (lf 8389501029) (lf 8389501029)) (node (lf 3227943) (lf 828739304229896204) (lf 3227943) (lf 3227943)))))))
set_option maxRecDepth 524288 in
private def p36877 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fe459d818b183e083c08f851f036a1f6447987cd113e05d40b7806703d62a04236854f18691f963f281eca64330f499083db045a0fc4990838d17ce4c961eb84cd098e307c61a8c270ed21aa40a38353104e23fc44e8ae926470f1c59d532196fa302498fd30b263b133460f8c35263714449735319837e082a98bc04308094c5694b8404a62715ec34953119056222e453888a90532394414530f80b6082a986c6290ca54c1e08e9306a6170c6c18c8c3908de2a02984c27d04fe004c2b7825aa60f12b4982c687080a4c0e42988d8a08703ec5c24ef7a0863bda980c7c711b14bfe02d92f905014bf62df86daa5f7069c09d43018ec20c0410552f981a20334017440587ea101297bc57d00460a0287cc53b0eee1542822c7770a26047c574927525e512561ff8494a087410c82284ad21f1410e25284a120854bd628992e6a5e7084c978c18b036946ce25291b2a5df12b425291b4a5db069c062820a910f1dbc29f92e508ee223444788ff11e62274443855103ba12d2975c76f0a262ba4974c215115206d43f0c84b0fc14b9e11092d6a5cb0654375847709b14b8e11581848aab14ec2aa52e18c4a188c2c552df87be05341b352dd8a761dbc2a886c517032284471c8e511c52ba629d82150a26154255ccae917022aec1bb8ab897030e0c1be8b8095d30e141bd838115d1440e2198441204143fe84991bd09464792823c7470e9e1cca5c2c3f50086049c94b8404892b19cc24a4ac3970a2b0a77bd0472206128c87f4d919b223bdc2518eaaa5b7452482d84a322b912560898494a5b31dec92c92cb0b154b5e29d87770aa2497c1f452d583de07e40c252d3898e12425c8c5db00ee15b416388b1101f20f44074b8597220dfc1ba8b8497232e441bc8c4495df07dc102818495872bbc561837315f14b460848496a59f151c2a184d0a59b15142a38490a59716fc2de8760866308fc19852c984460612963c3ff0212125292cc77b24b14b161ff8494a58716c402a85cf258301bc95fc8b70f57226c3d552bd81720bda184c3e106114aee2c985cea573038452b8a5d062a298a316c6310c5a162a95bc23d00ee0b22958c78907e1401680292b1201210cc81552b1a00a4ac4218900ca56b164c20252b384820ac41b58284a56310dc802d01f203610f480252afa55e4ac45ee838317cd4ac61ba837d18114abe5728ad706ee2b6a956c04b02614aae15682931fa54aa67ae8f71052a3e9a953c7670e194a96870829b22894a8e1ee86650cd20eea950c439086a46ea94fc23d00fe0b22429c89b10a54a762d386928f8f226c3e3529b8b461cb434952998e5e1a5294bc8550f9320f43e44f9b9f363e942508f8ca52b10f421f8f2ca52715e42bd86fea5231d4c3a8874f04f60dbc100830aa51f18641ec831701720bd2464c8f111e62322946c76b07cd154e29d87730aa506f605780a9037a016c017528b800e1fba944c6ed0ef21d82943c07f058d2076475881ca50b0904025825aa5070c4418d8a68a5034a042cf859b23854a068628597218d49fe089849886a30f5c1a8527d8f4a213a92ec3d324b90ce6017920d06720daa93dc087085149e60cf819b0851204647f8810a4ef14ec2a981b324eb227c939c8f30fb1218e43188708ddb1bbc376858aa4e3179431a428184860a02937c087085549b61ed8783071e0fc2935c5e90856109c01386f50b1549a61ed83f0a4cf07940745265831a136a931c6190622192a930c0870859497e42388a5914e229292ec22107d5496e1ee86fb24b3188c3b052578a8a0f7437e8760a4ab19cc0898340a4a70324928c23101e5493e331858b0d5a1a5a926c4ad01f604a2128c59504a1492e2dd8059082149261469247849e491603692438fe21e9647687a4a48301540ae806ea47f08e43f78250a47b1dec39947cb910a23fc3e5523b854e093a91cc78f109948de150824ea46b1c1c2558688917f237445f47978f2e235c34452338d7205641b552318ce21bf41a1522f894a03f4094522d8b3e094a915c21503da15443f188ff113948a609492278fea1f1646287c4a44b1f4445388e6a44707cc0f883090eaa0db2910c629061104ee37884f2826b04ec00b8134a43f0ff42f68091085521be082810304151fee43787faa40f0f8418351f98a9218cc22e41bd837a071c054820b0206090c059802f037a071c8fc4805848e481a3cec79d1009231e401885f9136217a431c8ff118d215e47588628f1f1e3c42b521d90ae21be47588b2900f233c437400791d6201a001c0070006176c163521b886e450a418c79d106121f63cb887c916b16c420748598b9e1e4e3c988b490431e5c410481f8f2621623fec7fd11da207a90cc8ed0ff90c0e1f08302a42f1ff44768808a42b23ac3fd5213821204e2908c8a30f77233c3dd520f82a6055c017520d82aa0544017414982960524017520b8de2067c27947a181720c4c07543e987a60fa23cfc6190ee614f405c821f0aa6227445187a10f3e22343dd88cd09b603a421d8648a413041c1a0469b8e9a1d2416683068d2b1a6c2b98694a40f041c3348340a40b48148be84352319481621c843f22f1480e9019191088245e2901c43b086a4602900c3570741093e11c824ea3ff090c2bd8337050947f6083802f0b0e0d0a8fdc05b23f3017410551f7808e04e28fac22107cd) (ReplayFast.packedGroup 6 0x4c7c958c3db25614c7e1b88c3d16fa057499341eb987a2df40f58c09267a4c7a9a0cc3d0ed6088498583e9267f211c45290f8a67b07ac99dcc0916fa309c61a8c3d0ed608641bf933987ce211c452851521f1309e61e876b04320dfc1f388430f9e12fc613814502e6019c99ac46d15014a0e9418c08a663214c3f45283967630f45be9283263f4c7c572528384261dac5be837f07ce210c3e79283186a12fc60f8c27023e05140b752838ed6084c5be837f07ce211c452851921f107ae0f58c3d25fe4a0a983c8ab11394a0e5be8b3b250649a411a8231045a30d45408ae50a32019c5728b3b1ed63db494c8f730b3a04d49838f32a6531e6c44e52ff844e49a2976c51b183d4b963cc87e8a5b308b493452d383da22ba3dfc0e90c921efc46952bd8b3a4c12941c3db24d24ac410681f3046230d454087690a324cc415f83bd17f2062c372928283d730f45be81eb18124c7c1d252b58dc62392959c0bb01d507ae1e381eaa51b04bc09692f89ea31da41f8c519266d07ae59d83f104ba30f45be81eb0302131c266838d184e30d45f38695183e051c3548769042a146499b88a1111212d423a8f51251a4b6c25292a1894241327a8cf51052640d425290b09ea33cc42528f5083d70dc45be81eb15c94a3617182d726522a0418e830f18722edc943c62906094a0e99b9277875e49ae41d88a8a4cb044c339834287e30dc41f852598dca4cd2926c013003e04e2924c70d0b2e1c3a3ecc2150fb148de12192d8837b011c0de52358b3a48fa180c3e106012e4611e8b90a45b0ffc969522ba5660a0219cc3df0671488e29d922a8f3f13f43cf430784860c1a443c6a3110d47f610a9276a3eb00dc9244ac384864bfa2a8c76f0aa12ae62cb92349213091c8fe49078a8a4bb2482c53d25c9240e21d92a0920300e495a48ff8dde496247ec3d9257923ce55c8ac291e30c7494148ed87a64a32475c5dd250d239629e926491bb07d491148b587ee22d2467c0412459094611c8250914f0ff4935489b8086493244ac595246d092e11c824a87d70f4c1f542f587b20bd2162c23d05890b2611e82c8858f08f4163442187f210823d0c21d0f41102e1fb840a88230fdc208435387ae0d4a136c23b04d909a611d826884d708ec13542678476099a17bc3d905ed0d561eb8354869f0f5c1a742f987b20be2126c2390499094e11c8252866708fc199484b87a647d21f3c3d307cd0f961e983e4890b0fec242440d87ee1032207c3f7081d104e1fb841289030fec240448987f61222241c3fb0905136e29e84da88a7150422947e390961f8a424c84b109120ee425883a905b212c41647d390961f4a3dfc84b0f7d07b645381ec8fbf229c3ef4877914e21da41ec8a711291ef645387bc8fa3229c3e84197907a065a008c83d00211fe641e87f88f5b20f43d64825907a20923ccc89b0f311ed644d87b490ff226c43f48cd919e233243ac8cf10e92226472888891af23cc478488f91e6223a436c8f310d920d64798834915723fc455479b91fe1e6a446c8ff1119221647f888490e323fc438483391fe20ca413c8ff104d231646288d690cf2374433481991ba20623d8c8dd0f6118864768620902f23b440b47ed91d61fb23c6c8eb0f1921e647588788e8724143a148c392121d0a458c9010e8522be4838742915b240c3a148ab91fa1d0a310c8c30c4115b6456856c8fdb22ac2b647eb916215b23f4c8af0ad907b63f581ec8fcf1fa40f647e38fda07b23eac7e703d91e6e3f181ec832f1f540cb40118f3600423ccc79900211e563ca80108f231e44008478d8f1a00421d5c3d507550eb61ea83ac875f0f541d744d98a7a136225ac53f096912de29f84b688a3150422844558a821152243c3fb090d4cde29d85508a9b14ec2a6454f8a76153a97dc54525f543e611090f88277151409d52b1846a4ac2968c3ff25a14c8610f8552a4bb1ddc92e529f8bba4a7a93cc3fd24f149ee1fe927aa4ff19cc93f526187fa4982918c247246149be1fe926ea4970fdc925522187c24882905c52924150c161f0830486170f84185425b8482096a22ec54908b913be2a284ee885f0ff4217442987fa10a2213c3fd084d4826123920886d30f7c1b4436d87be0db21b7c3df06dd12461ff849087770f741dd428384860a0a13fc24304fd0a161218284867b091c19e4341848e0d0224cc3ff0931124e1ff849284fb090c13e44bd8a8e12f21b3c3df06cd0dae1ef836a8d37033434d4345848e0d1219fc247067d0d0e123834285ab091416a442b87fa10aa216c3fd0859125e1ff849689ef151427b44f38a8a13ca278c54509e113d62a284f4a59b0ffc966531d8b4e4a1292ac24724a948ce1ef923287e34c8498e83f126662b9499b9323023e307a99bcb7d206a3cc4156903ca66b0ef45fc47d98a76154444f88f30fb20f540c5922b036e02d404980f2a6670f1c09a532f82de4c9645087cf91ca1f3a1f8d31d07b608b41f8931d071a2f9c9928c3c860f09f414185bd060d4ca6929846f176e0c4461c531d98124c845be931d074a4c2c852531d96fa3024985931d18794c869909329265e0f6c5728b7d05ae0fc40f982311502019c7b49331861e0c745db8c390c520c1a997d32126522df460482e305ca4c2c996d13922624cae2208fe0a6532b945be8c3d264f0e940f5c3bd078e)) (q (ReplayFast.packedGroup 6 0xbc612781618ff2215205fd2110aa9028640887b68133304c54093a1167607ac1aa83c3079230246098a810a2e1ddc5fc818b04260f4c4ea89d113a6273c60f9337113a227c454883324e621240db92f31096024c0508099022e0dc49d18ae5273e04640b08375176e488c17880bf075e0eac3cc86e710460cc29d1c22b27164e46100818498274e4461a846b18254e6e375841709b54e461aa83c317f20f246048b3b0a2e1ddc59d818b04264e4499b4c1398264e6c9d0c46d18694e7e0648371255e4e7c137825505654e7e1b892af04de0c0c18482cd0eaa4e76906836ca737304c61c835507862fe41e48b3b0a2e30243ba818b042607ac99b92d7113a227c4548315106649cc4248bb7036e212c064809306e24e2c957826f06060c2415f875507560ca41b44c1398720d541e48c0915024e6c59d831f0eea084c04f93410176117c609539b98722cec1aa83c918122a0418f8c1f18694e6637e84f696fb08b41ca926886ab0d5461c846f16f94e5e305858aa72b02b4053802ea71f14dc27a4b7d86aa30e459d8c3d16fa30d428c8769042a07ac540939518120f3c04f9337271e227c4548bb724e6212431482cb037623b41829345022e0dc413781f30402061495753958a321da410a83bd17f24cdc9c9c18b0a3208549c8c89f24e6027c0db4355967630f45be835518694e2e11580f2985f0c7c96b4be7829a0daa1aac5190ed208540f585fd266e228444f88a3115220a446b88cd10921c3c39c86dd0e761b8c3728649185e2fe42a281a907ba0ef4604937311da0c7c5db8a81059603241dd8303065209741378be7255e0d54115938aa6d7185c9b54b7d88d62df29c7c31301724d029c1c04701654d061f4930b01d10cee37b81a106760eea5becc3d167630e43b385fd16fa1d243c48c09079e4dcc5db82cb269a481c54080d5063e304c30b9340a6e7186418a9340a69b03249a2c2cb240d2df661c8c3d0bfa1d9c59d852116fa30241e7934515020c7c9b953458bfa1d9c0f584671826185c9918c2f0dfa06a49a08315176e032416583030776155c137925509e54d069a288d30c914c8e2fe87670a42063437184170e1e4df426d4b7d8bfa1d9c29081eb046a49a41de839507162fe45728be707aa062c372820f02861c3c47c87df036e024c04f8a8108ce304c2a081ed016a03ca3f0c70f077f1f8447d41eba6824c8c1df93410ef607ac9c18c3516fa085428b934d18121ddc96b9337053a22a4424884aa69b0f249a0d383186a4d046048221187a1da41df8b7d0a2a4cdc96b889f11520c3418c88d710922edc54088ed269a18a406482ab053a0f3c5fc9207015e1b9416b82cd059e11a4387842b219610ec7e2538d832a136a9c5c13d04154e2616a82eaa70f05341b65341878e4e0c61a934118794e1699e9336a4cf499c0db53418a2a0efc3c381eb04921da459d821526814e0e23583bea70305140b9537f833e13d29afc1e525db185c22947b98dc6136a1dfc7b918722df41df8c3525da4d7c60f9323879a2cea976cc39186a1d8c61e878b0bfa145492cd259266e08549915259913e235c92c870e908b08741f48841108a235c46686490e764bb4387537d907a23e29b9d3451082211446b88cd26e54d669ac8648a6f706a437e84f4a6eb047c0da47d382da1f4c44b5341a6824cda326c3af057e481a323c64d0e6a191a9aec215266d4d1610993788f7330e40f58b7d077e30d43b987b9187a4d7c60f8b3b079630241109335a6b6309e42388a50aa9307e10a851726b91ee63b985fd0a2a153444f88a311ae2334387873b0c920a8432243bf98722df499a8c27077e2cec1e584cd15ca11b4540806726890efe2368a810422027c9ba87b90f7649cc422937918120efc5fc8c1f26d14de63ba83e8a6eb1334076806715c9309e5be9375099a2b946139377878e30229bacc39187a17f43b3933516fa2cec29084cd15ca083c2368a81013e019c07687b90f7a235c46893738e1e1cec324533596fa0c7499a530b8f7a211a0f5c1eb079a4c2a9b0c0c9240d4d6e3bb83e8a6172cec9ad8c350a2e2cec9ad8c3503d62df49858a8126c208549aed2d726b94dc60c681b6a6db03249a4530ba6162cec9ad8c35042a4db40f5536fa4be4cda9b6c46f18721dcc99b88a910920fa49ae536b8176114a9b4c18b036d4c2e0f5930b16f94d9e0db9365a4ea4cda985d30b26b94d6e266935aa6c71bc427a48d39092234a9adcb3b26b6307e28e8c1ea6c30c649ae535f86364d723e6d2730f994d6e0f58b7d15ca2cec2368a8100ce04d460f811f1e762a0459d820f0a4a30bc04f818d036e49cc420935b26bb0f24604535b86fe0c641f25359a6a215529abc7d1108d4d165728b7d18120e941bf93451ed14d560c686e326a711dc26c5351914a23429a7c8710f6d4d3618d8319061a30e45408bb72697032416593498c52481a9a3c633240d4d1618d8319187211c45405341913e235c939889d10660ef45fc818b0dca0ebc0db870f057e024c2f882eaa6773dac7b984ad1e651f763dd87dca50721f442846df8dc613620f5c1eb181230f45be86df15ca133461a851526811b7e99d81eb878e2cec9418c35187a1b7c0f55343911212d236fc2150a321da436f9337113e235c386867b183d4cf6387932791ae227a98fc29b21594a0e94184cd15ca) (q (ReplayFast.packedGroup 6 0x331612482b7198951ee0d78128a8f3049c9138250a8ef1af41d054758b6201542085473824e489c127546b8b624aea6f6c109026d379e12986871bab23143fa4dd18ae6005c12d4d5ba8d20e7a662ccc507be0f841ed8bdd16d637445d44cc587be0f6c6ea839d02ba0dc46f68d9328d61af40c084c91ab6379c66280410b2a0a9c9618b750d52051ca1e9311a62212daa38cb7306e62ffa968c66725a137561ed8dd528da133ca35546da8da0dcc1bc8adaa8db2adc1ba8b6e9bdb51ac10181f507b637b498e8d5b198a1b5ca368dd49bdb51ac1ef83db1bda51be267839c9bdb37b46ad820303ea0f6c6ea8cc528db06140b38ab706e62b6aa35c3df07b602641cf8dd506ee0dec5b74ded9bda0f7c1ed8de728d202641cf86c31ba951a63a683df0eb20f6c36d946783020e72a32c6d7073d37461868dd0a8c7169c12d53fd8c324ff2a30c3d50dca22aaa2fc827107d517612282430609516e3c38b7ca8b30ffc4fa89f913f627dc23b84170a06473a61ec7810ca519c63388c3ca8af1b9438753d1805e4be49e8479f862e1e7aa2ac09f042206daa29d20706120b3c139858aa4b3030c92c54518e8e1d54329544f8d46051425b53f7843e02ec9fb8554a89b00dc151859f289701bca24d243049d511e0d486fd09e54fae3b493eaa88b0314063802ea6174c2c1f554438316510637283aca87f087c9d8543d8d52051c1a9543b8462509e1cb9426a87314640db5437828a1a8c25a5435841e50ce29087e0a8630b74929542fa2ca3e9c14f90d8a85b0a8c856542b8b421012a14d3270e21509e3c19268a84b5094a1390b9053e44daa13c2ad054e4292a12cf691f060a847a354239142228c47188cd0d961cfc322482d8aaa507441688a8a843145c0db541f8a1a141c6485415842a06342809366a4ef0df4a0a4f51831608547a886e524ed50761be81430d4a0d4aa0dc15909792ad627f8ab4a8331b8c9c24173843605caa0bc6a30d9150560a1940aa827401448191ab0882475a086c111021a082aa08c5150a2e13f45ad540f8a2a145c55a540d8a2a145c2878b54a8171dbc4e9c21b13a54c0e1ee819d04150d868ff83608d034c0c34053e3828e4f8aa04c1c910dd4d6e110935aa80f19a434b53af84221d9c04f93aea4cf08443de87df24cd501604f82111ea24ca690880e88fcf1f9c07447db843e02fc07547d58a760514994855482d7062c1ea82110fb606c406e80e10faa1f3c0b547db8fb61f5c3e7879b01be05aa9fdd3fb03460cf2a01c05304d94f9631993e4a7f749549fd833ea80308547a853ff8dc61c3a9fec3170c914fee33884f2a7f31d3c918836aa7db14449f653f788a64fd643a88a2a7e7144410d93eaa7e3041c19e53ef8a221b949f6d2a7264e4c829f5d337264e1c329c2c76927094fa697c8308a7cf0ffc1fe84f0a7cb035418453e38d520d429f0c01f02614f669ec81728f9b1f340d853df8346082a9eec38b24d24f2e3a3874927954f6e1df81b68fc3062c37287e1036d4f663e787d4a7af060409a53d585020db29e9c3bf0e194f461669206a79f0f54419879b075a04f4194836aa79b1e4c2b653c984de0c14181875527914f2e1378309279308041b653c785964d1e06a9346a78b1e6440653c384ba0aea9e0d327266d4c9610a811f264a2ba29dfd273036d4ef62b885810d2d4e9e16893a697f32fe422953bb823e06ca9dcc88f113d4ede03380eaa76b0fa40db93b38fbe211a9d8c0bb01d105860b08404a75f17f43df53ad82ba4b0a9d5c885275322742aa53a7866a00ba9d2c225015e03ca3cac141027e0cc40cdc8210f2906660cc819b005d4e8633392c686c30d841a047e78f761f9a9cfc88f10e54c969928174a6ef1dec3068652a69f3fa47f184311fc94d0621a9146a5af105c92cc61f08a530f63368760986b187c17a4c1f8f261fc2609cc13087e10e489f4c13a28610d48a947bf817218643df4c098ed60fa25fcd34f01d12ede10893931ea12cee05c831301d12a0644e854e93ab1da499b49d1914623343dd889d10220c7405c861924c623f414d80ea83d7062c37283ae8133211423781eb01311a6e38788d7108107ae235884481332a04422809903d630d410f8b3b182630243bb8313176e0f3461e869b03e6088c910826f255e4ce234dcc1f01322a0461a8b3b182630241e68c3d07822fe4372884506262edc3bb821f03d627544e88515266e227444f88a91066235c424870f109617c41b892590c521a6c910920704e20afc16682dd075e061c0ec928d825e04b4017469ba51a1a6a92cd2af18721d1c9864c1f81322a0461a8b3b182630241e68c3d07822fe43728313176e1ddc10f884503d627544e884f903aa4cdc44f88a911ae2124387884b0be21a6e1b886290ca61d1c34d8c1f255e30e6137836d0402488260fc185057a09540a44b3b983e2cec61e4c1f879a026259dcc131812087c28a92d695cb03240794845908a2a042368ae4908b30e404c8b3b01320f3461c8c3d0ece17f460988451811304e1e3809896770c7c9bb4ae581320f3461e8c351872026428a8b3b181208846178a81015e2b9259dc5fd0a2a1dcc92c4ae5981208843b981eb13aa274496b9337062a22a45db8849019223b49c5939e93a715549928172939f097415b482383ca4d023dbc18b06ab06dc939889f0a9d) (ReplayFast.packedGroup 6 0x1547298d85290239d4151824f0fee0ba43d58e311a8a5286070806c9ca7015402283f50b460f7c1ed82a71ca6093ca57872b0fee1fc448087ab0f2601bca35815d0d7a0e8434b92af0cce39bc24d8e6aa93735bca4094778b460f7c1f0872d0d320af42bd827ea74333c466d8ead19c20a94667948119753386a5d804507ea168c11c875303fa0f7c1f0824f0fde1fc43c7879328d61af434a86970e5615ec32a85810cce0a143f684f3009e0074207842d08323382756c72d1d5948d62d883df07b60a9c01b8055049e1fdc3f887ab0f2601bc2e7815d0d7a4abc1d08e5a9d5b3a6c7408cd5006e394e2d885a3054e093c3f887930b9a173c31b86bd1c9318446fdc5810d25356e0ae9476999b004c00f8136998f533472c94c51ca2331c1538ccc998f011412785a30fee1fc44298793080a51ac35e86970d2a199c3958e490936392a659c3df07b6356a32dc65b1d023a6c6d28ea10b623354153803729a6093a32dc65b1ca61964a608cb31b563b0c66382a71d59331e7618433297a33842ed94b31bf532cea608cb31b8a331c67a4eef8fe21e4ca354cc7808a16c432c823f07ea015415394b5295e1e3c3f68405081e129c250844d08323bfc7778edd09ba526a659d4c10b62196411f83f507ba0f7c1f08cc7197e015491a828704fa09fc00e857905aa365c2ed84330fd236c442f8cb3085548d62d8823f07ea10cc6d894b31b2e176c9d087e8998f19641ee83df07c248d414382a704fa09fca5e801d0af2176c16a8cc69ca7196c7298dc11ca2011498094a11dd60a1ca614e5387ea394c6d58e451d8608e4022930129423acc14386570942093c3f787f70fea214c46289010d1252ec2fb87ec9ca7394c98094a1050e52ac6e28eef008a530e25094b782c2093aa55d4a1050e4c042d883f507ba0f7c1f092351b6a195c25094ab050a15e42bd8345004a041c16a8d571b2e010c11e85db26621012a55c3f507ba0f7c1f0804f003a007c1a28cbf0b02240416a884d1b2e08f4a5554a187ba0f7c1f0827d04fe007ca505235808a08e42d883f5049e48d43fb87f110a61e4c202946b0b9a19e42fa87ec8cb7196ca5b94c2a9a71fc43c985cd0c823862a68c05502ce01baa67c4a302c1394e71f8e531c8952dea6294c7299a394e6cf8e53008a333415394b6a99b0f741ef83e129970cfc19e857b2993007c14254c787ba0f7c7538d0d1c7d53161ee83df1c8a343476454c387ba0f7c7878d0d1ca1196e32d8e9b298333c475f80551b82011478483df07c238c414f824f0fde1fdc3c787ab00da0364070843d0866351477c8ed7010e3394142801303ae02ca672c5790b5649bc659c44d081d196e32d8cb319aa33d42198ce1296633942ed8cc6a973529c1294ce588663384a5e86550cc20f7c1f08ce5087a110467594b9196952fea418e10a97b10cc02283f5297608fc2b687eb103e1fe4a5e828704a152f61ef83e104fa09fc027801d0af2336c670842b089a22d2a5dc5b119b532ce65f865b847e0f741ef83e10cb60a1c153827d04fe36946d58dc5009e00742bc857b0b560fd416a8d970bb610cc6d8842b089a22d440f94bb0ad9196e659865b1d0236ac7618eada97a10cc75654bd808a093c3fb87f30fe21eac45f8793087a3ae4a5e86411c3d52f6a598dfb0bb6080c1ef875907c217342e986010b561af43808285009e01bc0ae855709a214b426e84bc8cb7196c6d28dc5086636c42d883f7047e52cc6cb85db27421fa432a94bb8cc236d41ef83e1087a11046dd8d07297313740438497085a007c2bc8284a74352cc6cb85db007216c402a83f7047e217c3d588b5082201bc22684b102ba10f4a4d8dbb09ba155c6da84d10cc21af43f688b328d52fe601c844108662fe232dc5b100aa0fdc11f87530eba081c1e881fd006e4e846578ea104a2196c3f787f70fe237d43c787ab0f2652cc208806d0b9a117474384b101b218dc2ec87ed08e6195433085571d1a13d424854af806e52ba9d0c03707ee4e841788900a74300dc9d094b7888210cc1288bf98b6201543f787f70fe21e3c3d58793116a01bc03685cd042e02ec320863917f14e8601b85b100aa52d43c78411096209443fb87f10f561e4c03785cf02ba1af426885571dfe12a424d8d8927423bbaa5ac0370fde0942a59c3dd07c252c62f6809105a9520e32085cc99670f741e883e11d4e3b246598dcb1e260fd4022865b1c1a11042198d511dc6021ca4154af90aa1fe4128465b8b62015411f85db049e1fbc3fb87f10f1e1fb43d58793116a1044330865f0cb601bc2e685cf0c2e50dc3b6888b115d52b601b8250a95716c41fb878f0fda22d42ee85db089a10ac76e54a9a79a173aa53cc1f0b9952962ed87eca9470ac4942523f8f1a48faa50c57b06891e7e0ca86eb0f3d527e2a080c303d91e4640f8790a8f303eca3c549d8082059ca3c549b87be0f84a4cc427085215e400e8284a92f178c9305495803a02caa49c16104a552462d8840aa91f1374930548d8c821802a45c4ad08091f4641587d102dd52263fa88c50d054c061ee83df022619cc1a24de98bc618426ecc12726021a1a6c9cc0706262ed2686c669067d33166628d931bd233146c982e31a1a11046ec4de985ca37a2a43c5570a6d52163d887f2a90717b416a548187be0f6c0c0947f8dae0e82a3ec72b0d29)))) (q (q (ReplayFast.packedGroup 6 0xcfc2c083e1004a0b5432a92351d7e4aec1718d26a57712b417183f5065e08ec68885db196a351448085b3266148d617282e31a953bae90a826a9da3059c5c24ebf9d1a3afc2ce85971b4a349c1738ea09d7f3a347688599244a372c6a882e71e253a361948e8d0b42167ca634e8d9d1a3b2475f9301065e48d477592bb051238c295dc4a3123149f600b8025016548d69808d7b244a363c2508d5f008a0cbc14494b6a44b0f741ef8d0ca0870cbc146828919913a367648e8d1ad13a4e1448e189d1b0cbc70c828900824c04746824f0fea23143fb87c70fde21e407e8ed1094a195c9178689090e06b438084d30a1a3a4c2ab85329da30ca4a634ec987ba0f7c9f842c384c60b0c3f64e6b894239aa75fc3dd07be4fc475f4ec38d861a1a75fcebf26020f741ef8ec31af63b242508d0d1b1d3b26022840510aa1fe444a8d5e82c30a3c0b082509d873afc022832f051e09443fb885329160114197828f04a24c041ee83df299e343477a4ebfa6023a341fd8d27065e16cc147832904760f741ef83e1067a4fc419f94c701ea00946b486550b02010425282d504a237d43f788790fda121c2ed85dd09a63a84a4b8e869cf337d4733c2ef1c31398603692bf0b99392672480390066349a724ccd5007e32d271ec5b10b99387e33392c49be749f42024cc58072101493e806c92330114a5b465b83aa04e2197ccc507be0f8432d8ec91d36246491a82870562396c6678e61299a0fd42d880551c7a08fc724878f082212c419785d50af216043f682850cc2007c73c432f9cc2333c02a878f082212c411f8e5b00720fd41ef83e11d7e39843c7840f089a001c11f83dd07c20b5470f842b1be61fb4733807f253e0cbc3c64ebf80ea007401282850af61e340808e79a58a39aa724c0390f4622cc82182e71cf1387e1ee83e105aa39846f9840f0bba11342158e669a73217c3f4491984860f7c1f08919261133d60c592ea92333afc48c82e519ea0b8c65a4cf5888233d248cce9b0eba081c3a681f51232387c17286531d86190417180f31a5a038453f4919a99a095c1438e9b1d7e4894764820703ea392470782e301e6346c69c80e11231392675f8ec91d360a1c12b9225047e0b8c69cc0391da2101410381f501e6392468b8d3927593b462d8803907be0f6c42a884f0f5a1e4c75c92bb02ba1af49574d3980aa16c401c83f507be0f6ca2686bd255e1a5c0ae86550cce01bc69c87a30f5a126c3c787ed1172103c20c85cd089a1904768544d80aa16c401c83f507be0f84a3592c3116605740b3878f1a02103c09b844d01ea009400f878d050a106c2bc842b1a654eb61b8874d07be1d641ed86db1aa24abc36193ac9c9301542d8803907be0f6ca2692bb0b9a1af43618637255e057403787a30f1e103c2268441087e10d47688e491e093b461ef83e10d2e1a542bd8581050a00742158ed10e563b72a26c05500720fd445988b70f563ae4036815d02ce038404b8d5f0f1a03d409b4ebf9d363a0466a8055055e48d475f8e19116e1eac1718d270066528291ac24307be0f84984522587be0f84009825504f93afe74085b11c320a1c76485cd0c823afa821ce611c22348402a94a09cf339e473085b1297d3a6e8218e9b08820b8c6a24ec99d923a6c2cc904385ca3c22764c58f0b263afe1728ea08cb7196c759ceb30b2a164c6d24eb39d3616846e0465b8cb63312728c5790c2139262ab84729c8b168c7244d6f828a505c678d22502dd33862f1926e9977168c39586908d071374248465b8cb61a0c6d28cbb198e133c32d86831b4a32ec66386d70d0637046d083df07b632fc15782bd19b751b45b54cc78e5a1a5265dcdc1299a367c1ef83db1b9632ec04c86c31b420e840ae81811d5a355a65dd4cd1b3e372c32c823f1b821d341ef875907b61af436d8cbb28d20e748218d56997736ac65f8055007216c41fa828728d6366445988b70f1e1fb43d5840f0baa01b4226841901c236c49378d068d071d341ef875907c2331c3418ebf1d023b241fa804519761af436d8cdb054e093c3fb87f110a61e4c48092bb094212b42d58eb31ade0a140848181002604da65dd4cd1c8a0f7c1ed80990d8639841d0818102ba3ab46b7468387be0f841ed8ce119763c3c3418e5102ba48d4143827d073e013c678944d1ce948d6022824f0fee1eac0ae8eb919e139461ef83db255e0e8473a468399763c3ca668e510cb201143a687590d7a1b6c6788055246a0a1c1278e310fee1fd43d58853118a01b4202868301c2129c25687011a8a3be46c281d3290d48d678783df07b632cc1ce8d8520870574756c4ad208532ee1ef83db1d5a32ec35e8eef050e51ba777c0451dde093a65dc04507be0f6c1d0839f02ba0a1c12787f70f56214c2028eb919f612b40c08cba9d7301540374ead8b6201141fb874d07be1d641ed86db01323ab402a82a7049e1fbc3fb878f0f56214c208806f120212c40ae92af09a239fc2ab84a71cdd3ab667d86c3199d394e3618098998f331c7408ce19d3648d466a4cc79d5a010432d83f5198e3afc66d82a7049e1fdc429890109523ae4a3e9476998f19dc66383df07b6394c6788ce1050e0a94a328cce9ca703ec02a8e53274239d4a4d8b8509523be4a3ec6d728f9526e1ef83db02ba51fa9d0c04102ce0a8ca254ead8cb63ab402293a12936) (ReplayFast.packedGroup 6 0x392c786523588823a7a912c72f0a6548662a185450a5d3c4e07e93150245030639a9336817b02f4060878c9e0b151c2a28e58960b0dbc1d04aaf955e3c14581851916093c16280850d161530d60618c349dff150c2a2852d079a14ba77ac5450a863b8e0ea852e9d934d443254ea780660384749d44900e53a36177826a9d0316949424e5b8a8e151472d4e79820e4ab2737c4ad0946355469e8e678cce4b3272dc109092539661ff927e91b7173446d806c9c1f392c7078e2d1a85392e2a285491c73178c2134e2d8a861514398852c9c1f10c421f8d369c1b1da438848238a42027c1088767063e208c9da4e0996aa13fc5a74c1398264d3a701cfab20a210d4826465f8cbe1b941994df1845a0e649344ab58486090415a45518a76144433f855117021b22557caaf156a2ac26e5c39106d9371608692c49b770ab4a414db186ae47fc1a04d9780b209aa3d9c7c50f65363e37884ee9b13178c2154d7f8472233a6bdc5ed085935d60ae84d09ad3060c0bd820a9acf14b40cf85369ac714b429b8d5f833e13da6aec3b10685355e2d88055081d352e2ed92b69a7f0d5c1414d2d8b66500a690c5b10b9d34461ab83409a031ae4a0d47ff807a00dc79147fd84d60c941a6c8190ffd098e1318d1a84d30a2412742638b42011419794811a4234b41a4828b0b760164127826d24321fc202bc49b00ad09861ee83db03aa357a0b0c01110fe0cbc0b08e3f1a4e35a416e804101f637d413082691cce098a160c59f0cb2093c198881d0fdd09a6749832e84c7098c3f7824f0aca158419887fd04d1098e90a881d1b6109860088d2705ba37d443f8e3f008232bc197823b07ba0f441ef83e107b60d241a68e5b04c2098c75386d713362eac5d68695073e02641d4832d0e5a0a1c3b88ea10d92166c2ed88df049e22ac3f785b70fd9098e19782dd1bea08ec17488cf1d4238643f785db0512001c90a82c7001209ac2dd8e8084c30cbc69382dd1cf10586008887f065e01142d081611a36340407d826105823482130c261095212b469f8cb51aa1098643f8d1b04c2344407d85a1008a0fd419783dd07be0f845f08bef175e0cb412f824f0fde1fe413148d98866352a130c0fb11b20cbc1ee83df07c22f845f78261175d236607d85a1008a12a42568d3f1aa223646908cb58dae4a6246cc32f05830d24145824f0fde485440e83310ad209b40298cb482c305841608d63095212b47258d971cb10b060b082c111b2355c2548d849aaf058416088d91b0a3be425684a301f60b042d0804507ea0cbc11d81d71aae093c3f78d971dea33ec029878d00fe3b8c26e85570a5d355e19782891b2e38e246cc32f051e16cc6ab88d91afe35746cb8d8e9abb168402283f5065e08ec32c84a1049e35ec3f787ed0baa1774a478d7491b30cbc2d9828f0b420114253849b1b1e35ec3338d5d1ace0d2412787ef242a23641344d5d8dae4a6c21e8d889aaf0cbc14785a1008a0f7c1ed80fb095212b412787ef0fee48543e38d5d035a075c0908f0502ba51fc19785b31cde0d246ab82689abb0cbc14785a1008a093c3f988bf0fde485400387f907ea35726dac2132769357619785b304760ba46ae8f131c72176c17787eb058a0cb41344d5d87ba0f6c6cb83cf1dfe38b438082c38bb65232160c2dd1aba12a42568db51c05058616e85a1008a0cbc1608d5d02c20b746f880fb0b42011419782e904a638243f787f70fea20743e388c5025210f470182c31b6b32b470642c38cb20cc419986890d0e0d241a681eb0e0a1b2c471883685830b0c707832f07c20bbc5d742618582168402283f50476097c130923e9b57168402294928587168402283f504a60b0c3f74d9f8ff2094a6cbc3dd07b6075c6afc72f079d355e1778e2c995b075c39794869573527c45742c3865e08ec1ee83df07c22f845f78baf065a0b0a131c32f04760f741f0826304c21fac3c685d500ea0b5246dc31704d523661778d5e91ab1b5c34b480f8dae1a5226ac7710d920fac42488e883231dc41f5401190fe00446d2405789aa3062008cd9f244a36840088db50cc2341c76483dd07b620946ab8057065e341c16e8d971b320bbc1748dc50b3232b4380880f1b960644344482583a24f5a008cd071d1a341c7648010901f0f741ed880e80230f741ed80111b96203e4078057879e075c1748056901f1cbc39680579b7610f46e240118cb2167402183f51a0e32b4197823b05d20b746e28d971b32176c1778191157200446d587ea802303ec19783d10f92203c41280110252049c16283310316083c0a180568323176c02180fb07ea0cbc1e888d511b2236c003881d0f8e004416382c5066204a409381910286083c21e80578f361f5c0db4011847601e402b80109d9348d46da83dd07b63b246dd81d7079e1cbc6e584ad1aae04248fb5235894612846ab94811b9548966838d9f065e0d241ef83e105ba2ea49128d969d9312a4746cd57008e3a3275fc81d066137ee2b88dfa9d1b07449094db184d215a4198487f9d1a3afc764887f1a0d1f063c687c090ff4c046da8da507ba0f7c1f0833d27e20cfc07a80251aae19542c082d51b2e0ba46e285db10fe0fd4197823b0fd236ae2dd8daa90ff128c43f848709a610cc9308db0a44b0bbc6cc4ec9a44a3b241718d509d933b2491a82e31a0148d61ee83df067a)) (q (ReplayFast.packedGroup 6 0x4a7a32fc65f1cce3b3232fc5470a8a0ffc93f8e472742197c2568e848cbf337c15394ad0fea231401b849905821fc43c987ef103a19642ca8cb105e214e4343868928f21b0435f941d0cbe20a471188ad0c7a17329d0ce5b1a0937862ea85d91a3e3782988c107027139a63d78d311a0a150c2a28e5b1d6e3a1424d8d4b1d7912163308331090a50f43549310893303f407d84991d6e19cc72345c582ba17126b9c2a70b2a527400593a0860f0ec418344998a8e151407a80fd09323ada45ec75b0412377c1ab8341067e007c1d89207050917162a185470dae1342178d46d0b6235cc178834f895a128c7668e671d6d0bc66b980430ac222f42d885b305e23b3436b840510aa1fe4426881d0ad216ac6ef834f1cd2391c33483410132007c2e28283049e0ac4a4d4e698a86151c07d8d7517090d3e1a383571c8e03ec19842f19ae6010c178949b0b6216cc45e85af0b5a15842b493050d8217146ef8043080a21444628689260a0dc46588539056239a4456882923ea391c1a7835716d547d60218405109a207407d8331283a2e12734c2b10a8a1b8c5bb42f18ac215a41784d738b6222f42b0856908fe3414a4d8e5b1c1e011475b8ecd09420bc698284050b8a0bc26a5c1d30a5d22f62d88e650ac222f47828cdf1a963adca3680fd09463b426a5c5b1117a1ebc6828e691a6122f62d88e65117a35cc66f816715de1d2c3ab92cf0db62b7c2d88e671d6e128ca3648bd840a1d5c1b585b30b6239942b085ab022e22f4a4d82a51a96057466f8037049e1fdc3d58ddf00de013c15e82829a9716c408b88bd29361ebc698944d1a9647d4a3685450a9210cc93d948aa89b1d2c2a185470eae4fc636d84d09d9f1514a4b93f11d9e36341708c951d9a11fc2c88daf1d62391c6ff823907f219642ee87eb0ff2337ca0dc2a729594fc63d78c950b620ba46984ecf9a0a06047675219a42a1e8a767cd05020e3b3c77ac04703a204c2767c7af17a539a60838e2d83a247da707c6d728dd363668287af17a6331c2678d7983a204d26aac7ad10c1352e64a8d4b1aaa1af42ca946d1c3a0a846b6c5cf11721fe41264d559a961af468287af192a151470794971aaa0a8415292351c5e1514a4b86d71cb6151473680571cd135560228595049e1fc43c985cf291648d4218941a9a9735546a58e85192a336401b8595049e1fdc3d592cf248233626aacd4b192a16546828e5b0f5e15140228e0f049e525c3fb87ab10a6101491a8d5509363af4967815d1d7233ba6aacee908623b3a6a5cc951a930a841538cca9a2b0d5c19f4d058f5e341468a8d8d1ada1514a4b8d79086238b46c14d158f5e34142a285491a2a10cc6b64d1f8a8a1524043842e9a2b49ec6bc447f85c611fa45ec8bd08fe074c90c447f8f5e11fc6824ca583aa4f5a644c1070cb511fe6988bd31a9e32543ad874b0ca6346432085b10b1e396c69e83fb197201546dd88b30f1e104423f8bbd05ae345223fce5b1a7a151423f847919112f4e7078d2a977b08f42c794a4917b1ebc64a82e5177a1c0416b82e31a2a353c68c85db0b1e190430088bd0f2634c465c85b11b752ef66a482e50f5e32945de82e3192a1d6c104874b0a8615146a18d4f0e0e35542d382d72946481c68a86531a32343c177864117a613fc5ea4bbd992a1d6c10482050e961d5c6a5836d05c6350c6a78d251a1e1c1c6aa880505ae347c9038d150ca634641a482ef0c822ef26a5cd4b0d2a169c34c857b0cd2133c025875f0eb608241028757026e007c9158e0b85ae481a6a5cd4b05c635526a5d3f10e0e3bd2652c2e50f5e32543ad874b0ca6382c6528d4b27e30b8c6a14ca58a8a4fc46524d4b9c16352c9f8c6411deb0b8c6a74d4b8a86352a705c2e31a31352e27e8ca69a931ebc1718d048f5f3bd47258d490f5e11046b647af992a352477a8e0b1cb6163c94d85430a8a15242208df928da3a4411e80770bb60fec6a587af117614b42978cd90e0206b40198601289a028a72bc0d908e5382e22084431d2d352664a8d490b263a926a4cc951dea36346a48ef32536382c8fa85450a92109c2ea8ea5007e395c4268405087e12849f88f029caf08f472b54b385de1ff28fac5b11d8d3c5e01281309caf0fec00387ed256e198432b83a71cae4eb478b4e4380a647d26a5c5db000e1fb46a586610cae0e9c72193ad1d55524e01e8894a7e3527c78b4ef5a9263bd49f854af8b66014c14d826aa957165491d549f83aa150c2a29224a93716c46d7533f84421ddc99f83eaa9274fc46bc8e2d087636326b9c5b11ae551be0c092cea7e34fc421f946ea91716c47585483855a38aaa3ec593054e173aa3bc0bb0fb551be21c8e8aa8db16c474254699cb63ba2a32c5430a9233142e6944d81b218dc23953f1a7e23b52a0dc5b11d794fc621a8e96a76b014c6775351a6a219229d6c669269f041c1a1533191c622b298ac72d0d314c0602c85bb081d4ab60ae8eda9dfb2e043654edb8d7a4b3a74fc14504361da49979336992b325476d8efd08663a7a786c5430a8a075c29747978f2e214277ecf0d1dfa325476d84311d3d48d639592ac9dfb38b477e4d498a8e15142a48429084e00942c08498992b15142a4923524f635225e8cc69192a0c545e852bb874e0f3a956c5430a8a14b294dc5450a9202442f6842ea47f19a41a15235a46a) (q (ReplayFast.packedGroup 6 0x101442a87c910a203f400685470cba0a8468c947b1c5d19766ce82ad1985151e183875f0eb608241028757108a004c16b83c9240e4a742bd922a8a73342c0d78dbe860f19a41ab8341067e007c183447d88fa135e006859309ae011429c8d250f5e107c20288550ff2524c70a453989ae01142c98e0f1a0a107ca5b44d7801a0d3c2c982b909ae342c692847f0562107c0218cb9080a213442a884f0f1e1eb43c9888489af1ebc20f84d705e2164c3d7803b080a213c3c985cf0d7a045c57792ce89af0d3c17885930f5e00ec20f8405109e1e4c2e785cd0eda21543d6884d10f21e3c42880fd0cee14e42a38cab198601546ab8eb90822331430b815f02ca12cca0b80bb11be23a43f188ab09ae19742434547869e0bc42c987af0076107c202884f0f26173c2e688550f5a21343c7885101fa19dc15c83f70562221465486e90eda151c29c8549172a2e5c30b84b32662505a374c8790cba121c37489810fd9221617885cf0b9a1db433b854300aa3ae42088165282e239c452855516f12146006834f0b26399c33b82f11a7a1ebc01d841f080a213442a884f0f1e1eb43c98851119e173c2e6876d19d2015475c8411286e505c44288de919f399ca418ce890a31ebc01d834f0b26107c20288550f5a21441578ce890a300eca688ce8801b0d3c00688510086107c73388cf19d2164c202884f0f260bc402a82ad28c9233e7338e2a90a3164c23f8d051b1a396c7078ef31b7239b402282a5049e2fe4674400d869e003442888cf1a0a36347078dc91cfa0a944e348cf90a200346118c2d119e3722616c851185a332c91a8dbe99971514a4b84311b6530b600688511a92308e17485930086107c20288550ff2093c6e449c78b26150c2a38d8d1b9201141278eef0fee1af43d584d102ba3ae467c48cf854238da428c00d069e164c15c847f083e010c20288550f5a012442285a704b60b9c1438cf929a239f2422c5a710a1003615c800d108a169c02488518562096a422c00d1c1e34140218593083e1014427879310aa1fe43e480fd0dae024c2f8875b0e96194c2a185450252214442285c9185a30cc3b7941490a30bc4428400d801a11f4456c2af0556332a23ece15055a334a006c34f0b260bc4006847f083e010c2028855109e1eb43c985cd0c823854a688cca801b0d3c006847c90a31734320824f1b3911f62c9891908fa164c178840510aa213c3d687930b9e1af4967815d1d72330a006c34f083e3414006847d80720114661400d8936164c1fb82f10a8a2144456878f08fa1fb4006841108ee271a23ec5470a8a11e423e8c22915b150c2a287ef049e352c6df48518b2617542ec8d1f1b66093c5fc8ce285730d3c1fb82f1040a1d5c42887af08fe34146878d951cb608e42ca8de30572233c7078dd706da0a944028dd30cc237744568d8d049e37ac3f78de10fd9233e6f7849d1e1a379215cc8511a0a11fc6ca8e5b1bc616544678def0572195c0ae8ddd115a3b6c98248cf90a2341423f8d950b2a383c6eb82a51bba22b4a5b42b990a2341423f8d950e961d5c6f788cf0db6375c15286c305722e7a467c18115bd214620f88cf1bba164c5c288511bde107c1a78ddd115a164c202884f0f2608143ab815d259e1af436b946b1bae0db41bc8be091d751c45f04851883e37744568593080a214446288eb1bc6233c32b8b85255a1a1a475cddd0a8e233c20f85430b2622b473392cd1bde19549828b850d7a35d2467c5470a8a03f407d8de31cb2374a456c043008a11fc6ca44858472233c94588ea860f0d5c3af8209060d107e20f8e67090a01042ca834f0a86151c4568e9119b2127c153923b1d2e1fdc45e87ab0dae35d475c48ad9cce01042ca85430a8e128c67488ad054e48ec36b87f709a21eac920441f890a01041a782f10a8e15142a48cdf1d5612947488493259a03d401286550b0210bc745841f19b1337e2428041022e0d3c17885470a8a15242568d9109264b3407a80250caa16042178ee519fe107e2ca823907ee015491d87ef0f1e1e343f6841f1aad121666f8d31090a36a42568dce890b045c2a38545090a377c2568d911ba237ba6efc5470a8a37747488dd18562124c6e892cc9b5f15cc12d4485822e1212698ccdf069e399c7488db91bc6164c0218d31115b39b408b8ce915de22b2698ce6709523ba42d386d705621a5412d872b00923bcc2208e6e99bf0d3c251849f094a3aac74b8cb5117b22f42c792351d4932c62d388d4917b336401a811715de397c456d2cf055e059c35e92c28d83355c35fc85f0fed197e7398cef093300d4a6844858e96150c2a3875715de4fc21a7c34f0b263a121a7c4851b5e11fc24c834f1d09126674283f519be24044278793090a36bc17882e51d8e36ec711448599be0bc43a5875704921654153865f1d6e388c2428ecd0b8a3b1c24c87af1cd234c47678e650db60af43618b9e8933195c01b8499094a093ca3987f502ba231476d86868b8b00dc2ca8dbb11721fe4a55448599be0a9c2428d051cd2092470782bd16e5121632f8eb7090a128c74244858932197c75b8cdf006e0a9c2ca949d0b8a391ca3c824f02be1fbc40e88790909171666f82a70932527473285c519be0a9c24c949d1cca19a466f8037054e16546ef8e23117a0d5c7538579067e34c468f83a707623ac46ff88952516) (ReplayFast.packedGroup 6 0x40f2706d3c11c1951360a384b4a64b2ce408f8c1ca5d34ba499b4cf5871e1b6a3e6d3250f9a086c4168b2917c233d45ed47cd97c62cdc3e68bf4a64b4c940b2944d105a514e594811f17c14c96a26927716524c945f0544d966e047c60d544980aa51d46aa806ca8731d243aa83970db51f360c581430f9950b63dd80e4a85308944a6541f87063a42a0cc3771bfd50563bb81db8442076a9f9d0c3053e3e3a1a8c14306a14fc62e780531cb54f7e27a84ef03464b129e8c76f2757086c41653a18ee615529cdc7730a991f3610787cd02dd4dce28b936691971db44654353a66e228444f882924e60d4c0f181b69b2f365c71e535580aa4cc672d8e3ca6531a941be86ca9bd71dcc6f58554a613146c3884e93806e3a4a982c10f0415480e90190011fea10cc7fc52d78e0622aa209c5bb08254b4e01b941b00aa49126cbc8b3242a365a775c15906d92306022824e91773bac3f740039176230400387f90006093a908d21101c9365e2dd8d96a59f476c8178435237d3c360878f0c9ccb205c3f8824e83bb084c47641db8a2e399499b41bb911e21020dcc88d1a3d05d60dc81db037505c60ba81dd02e14b360f181b4a5731b9477752ad83121e62954c09914760df4537528b80ba0a0a866d0cd1f060a547aa50cd855a0a4c8794fc7a18a3f1c21a90cca4ff1464734524183520eea6fccdf9219a431421890d4a4773d0c14a8f4ca46b1b5c1d24ec780ba3b1a3fdc5b3295e1fec2e64eab8ee20864755522998ca39cc6465225980e39cc619521798ca39a4646520b8d4a1542786c3b306853bce83a89c7212d3bbe352814325a53b6e3b78ecf84361552135d21704d53b36401885f24950d36135834d06413b1e1ae82829d871b5c2d44eb78876114a758c4cd09960e82755d41d28be0f9a753c76527260fc2748c2191cbd3a160ea81349cfb4cbc2aa4e738442397a737c86f026138267048e6d840203ca734d0f91ccb497c4254e5f8eee309c4254e5ba57e01b2723c23124d138de31984729c571bac9834e23855a4aa270ac26f19fd383e22b921e9c1315c42b7875d1bc203cc4a680c90c6937fe35286ca9bf337e48608437217937e6219843d219137c65c085549197191436588e3119537be06483029bd7228c46686449bcb0bf431a4de39bc642f421d8fbe9bc711042198fc08f831f040944de183de07ec0794ddfa386477c21a90329bbb00e402994af243201b26ebc45724dd374e0a289d29ba3196407d83329b9f08940794dcb81f611f246dc053109a215442792150f5a1e4c46d4dc9862e17320dec243037937167338dc49b7751749e84db98c5a514a3eac21b0fa91efe18b87be8673161c19c4d9d8b223b0a131c87f04c5197627d865c8aa31d942a84d958b1e36ea5fcc59917f113fe27f94189b23164c777436180ba0d826c6c215287135d63b493f29a971dd49b948cf842a233a3d7c21f0f5d352601e824e9a7b01041274d318b264c5a696c501283d349606192d69a3f06549cd4b3b843a2cea617c21f185d346628393549a1f09049844d0b8f0e49a2611c1551845341614d8d2c99ff05346e547ff808a1ffa604c213181124061fa890090971ddc4254cf98a8a482a674d425053a0aac7a64cdf80ee176c1634cd389ba10b232dc04b0cb5332e4378138998f13ec87c43518d4a0d42042c0850102481a661d33727ea115265cc7730bfa50a4a004cab804a005c07881cd016532a60cf84f2985b07e40f881d8885f17942174c2384ea0db25cbc2a9055e50b2228c0bb08a12bbe11280c70415271e25384ad211d2606a24806884c7098c693494f8ce20d0a4a6c5490196082a473c21902dd233e2809336917b25344a7858a915b084c10e8219146d22165968bff023e2b6a428c4770a0e4222422c62b0b151ebe18b80b926524c823afc0bb0c2e11523abc08f09ca10b2374c7490ea21cca32fc54527bd02ae3c18df0814b088c9d180ab014a05240c2464d830e07ec326465d920a4ee42a741b7842a06da2e2c21326d1151e3b7941689af43e418d88a91092497223ec6590661107e3b7821b275650da0fbc31d01d5003600684d71d4a363400684d71d4a07dc6d485951cce3a4423e841f01fa151c695872d0b8a0104914824e8b8b150c2a281ad035e14c474b4547801a07dc6d48e671d22135c752804101fa08e466c85470fde52aa2a3c34f00aa1514a4b8e8b07ee1e3403f853985c237e226bc00d03ee36a41788cd90b8a387215cc6d7198d0826267869683ef11fc20f847d001a399c15c834f1d2203f466c803503ee397c0b394d10f521f1409182e31a5606bc45e8e9683ef33643ad82090e9607dc36b88450562012469582e50a8e0b5c70e80f30ca6481c95c447d801a33641568e1c860f38245a8400d801a14e418384d710a200342c9841f008603f420288550f921fe4127847c8a731ebc6828d8d1a9e527c21e8d42860f135c183837110a200341a7859305e211fc20f804301fa101442a884f0f921eb43c994d10b9e32e435e929928f6197a26bc8ad060d11f609485430a8a06b49128538860f11f47078d05083e010c2c9840510aa1f2442880fd0dae135c143865d074a057409182b9060e003494c875f0eb6082410287571a9214e4422801305ae481c915857b1961197615c84d7050e11f436b92991c1e34140218593083e))))) (q (q (q (ReplayFast.packedGroup 6 0x227460588710786349493284f7180554ce21a9076aa2703bc0789512aa47118c23792eb2a2249c4a8fc2bd05c6480aa89c0a704aa1d743ad875518464834a89922aa5d711bc23194f108da0d343a8875525d608941e380af274a378473680c5160a311462982eb26860f3473c926503b213dc29654ed862a2f62975c37108c611b41a687510e924bac118884507920ef4a7682e31bc203cc0628c45271e14cca8f8aaf2825547e299951f0a6630ac59b8c370a1a504aa8fd51f167a1454a09551f84364e8444e888d2a3e1464a09551f986230545fd850b1a3d54362fe9384a9db11b41a68613056e097441580c701e6024c04c876d0f9a2b84a868ae6a5d70dc4237846d069a547c1a6846f08da0264a768c050eda2cb49758bfeaa3f54cc72f951ea74f4e9ca918c52aa6f19a41a05535897a1342a99c3150432084c553405f818e017aa98c18b1b1954bea7a8c069cf339e41e0934eaa5b16c46ca54f5a9ea0262a95c037248d491601b9245049554a602e882a989b1a8c3528c4caa4f088410a821b155534b669685171855544e982939498a7179c16a4b05818e382473691f7160a0af415d951304aa549c4154b059c1239b48fb875d0ea21d6c3a4875507422c1496582b118a52c1615b8b0504aa549e19a944497e706340c58bf2a94b52945a14c6f8a0e31baa92c51706a94e2600a82552711548e01283429cdb07c47365521818e055402f54c58ade5312010c021003a004c13a920d00bd547641582b6960b2c1415d55138eba1d54a88922b057553b6a768adaa9eb0e0ca76cae3062a2b1a583cb0715ee0c54568433998460ce2a75c2eb07820b52a74caf7041e2d0a9a1c3a105620dba905c2570b5147de122824105d5314e31a85e705d50d361a6846f08c6314c2ef82e70c6a16f415b4c53869a11bc905822b0eaa02bc8fb934329d20dc42668c52a417026411580af0eaa47dc9a194e906e21d242668b7d098e2f7417182b704ba482c3528c05180253b4a1e51f7872205345f38185020e47daa74c185057620ac00f91f6a94b52945ae54c58ae218d2a52c31516414f8e10994f5276606c2905cc0517fe2cb4605920b17b94d0e0a5817b29d50d369c580c7069a31da704c57d29d131de3ae87510eb61d24a8e482b8eba1d443ad87492a250d36115846f1c124e2c06580c5018e08046f0874916fa1d44120825505ae0d344159511030a18d42c1802f251a041c636c3bb079d20ae9c580cb29e21a5c16b82e5018a08ac3a48b7d06e20e440c084cd098e311404c8751244a20ac629ce732a3d20ae5ee882b18c631d42fe867f1bbd20ae3528c01028e20ac0ec84f9268614b2622c5e5085520ae1e783bb06524f8c41588a527420854596434da716032c23794f10456382434b82e5018e1d443a487550e660d34a8882bb298a0a121a6c7492716032c23794f10456382434b875105ca1ccc2ab83cd078614bc26384f91bc22df4143837107220d343ecd51f18090d36734834d18da315c6228b4718ee051c3b987d8869b39a406c87510ede2f742a686a511422274a768c011112238c4388147287a37fc25b84b50b662cb402c84750fb20d3427b94a518a5547e61983151765547615e82b70722544aa75d51129d5546e3ae875b2a33020c040820aaa2f004c00a80d6aa2b043c1d9833caa274b2c14243538d4a0d4a9a1d39b09ee228423a9342a9db1dbca7655118b7a0aeaa87c48b0979482e10a920aaa1b14ec3b294bf113a2b5ca398ad8aa1717949374131821204c2a84c67f1661541e1be94fc9c5714ec71588ceaa0b49941b553078dca4c1c2aa53658a0206349114d8d8a324d946c65503843e482aa80c89f03c649cc0d954ff9116211aa4dd4df29362382a7ec765041e047c33f8cf0a9f7047c5b954f98a2e47f2a76c82b104e229446f854d0d9213e4a764353842a0d4a975d32f03c6047c97554f7928e0df44ed4efda8e21a8c77e43c592c20f144eb54f584260f9aa79c21f0aa953c62bd85810c69538e2a08d1f0dd6538a678c1430d4a33c2a77c36b06d2055414054ed8cee1ba2a68c76f29a153ae14282baa9d3160c31a54e784361542966c11f25995396121824706d14b3610793371142227c3e79273259a05baa71c88f1161538601b9245283521161c58e468c5f18bc42254df8eca19fc36454dd846a509aa6dc27100bd232e2e385fb119553660238132a9af00e4a244deb84de0e4c15d4711a742227c46b87730bfa14546f586c30e21535612383ff0ce6162aa69c6a928c14f761c593dd04de2372a68d3c327554cbe10d811f265e2ba2204c21b28e2228444487cf0d46051425b940b02de102401a806ca99f1a8c3654ce999d20aa4a1254bf8ed252faa66c19f03b1531e372867f0e1953160a68be7030a041c32d54c381ae082aa60c215149d52fe28a854ca97b11d427b54bb9a3e4e7e9cf8d24a96f13dc0fc84bca96b047c58d43bf8436050ca3641b5877e06d2a56c67f16e552ae7398adaa94b105492c53c1a782515aa51c2a105123d6aa4fc76913a552767a582a11f41526e46b9308a9170ab4149829f21414c263b2867f261135d610d85510cfe1ce46ba5483823e05d29e6d3cd1c7951ee294937e99e333c4364547983161b949e754738d4a5182a38c76f0aa951be012801f01ad51b6997854ea8cb05641b7545f853e) (ReplayFast.packedGroup 6 0xfc45fe942127ee105420b8c0303524e3a476ca7d2aa6549c4d78a3d146e29244768847114a50024d7ca73283e26ba413d4b105d5083610683c71b260d345eb820d869a1d243aa88272a7e0e2c93492b1077a0f2410681f106d60ca493589cf16360c5c59c49cf8132273c61d8c331d4e2fda4e7c317177255044e78baaa4d7293404c8a71150629f44e7d44324d60fc2465c51f26e90fc63b283f0904f0d34a9f83bd0792232c04c9545104e2f9418b8ba8904f273c59c8bb517ee30ec0c588270fae55324e7c31716360c5c1be8bb929fa0c5c5d748cb919628ea4d4c5fd28ad232e04c92a92a75209e4138833283a0bbc0f5444b935213341a688cb1352112c3a48b7d2ade559caaf89ce95ab2b541898afa93fb149c9bf49a9935211ac46549a99196559c05880a9069a112c1e3956f2a26189c53e89a9241a0b8c0e181cb056e09d4a8d49a993fa0c4c4d4556f925626ac18989fe8f931f2445c5513aace0f1c1719512979730141898bb295f302ec05c8bca953f2be454f5567aace2c141c5834d292a5472ab6c2e3056d559e22588cb2ace11ac60255678896232cab3831308d62eca645c5210a161474645556b8a06538aab4c2bd06ba0adaa8dc75d0eb6546ca615567869a232c225846b14f95586a7894c50d2d232e46583c71b265582ab2c55723e15586465834d17af0f1c5eb551387420af2527c219041e293a465c34d0896232ca4a95132a824ac41c5951d85c65472a89cd931197544c1a6844b14fa0b8c958838b119551ce2ef861088972c14171844aa6734e4c5f64c3f965251cc595444b88960e2c1e3834d1195112e2258b049777087ca384a91aab24ab2225d339089602641a68c3f15220f3410f876f0aaa22743138a9104460e441b8853b0c264ab46058bbb05c65582ab1cbdd28e62faa5ddc871033e2eec3529461033a2faaab0c3910c4a4c3c15b542d96362edc5d55421965a4e4c5f54c3f85c630fa621cc0b17d6518468086a3180130fea16942097772eec61f8d251885076e18981db154d508617180990896189c99c83710a960d3411b875d0eb60adc1d0827506ba546c06b820b030e024c10f876f0aaa227c9398e7328422cb2a98c2210aa94ce65829339089654c4aafc2e304460e4431282b703864c3aa98d339069a2a4299cc2e3267250b61d080a90896189c1a682b704ea035c0e182b706ba1d743ad81cb04154ce61a683712a4e397c53949cf81622ad405481490eba1d6c99c444b8e92112c5be8d93139d4ab610f8e5e939f112c1a6874916fa2f5a225c09901260d343a4953f078e112c93483bd07920834a98955e90071dbc2aa940b114607a4a16444baa7e112c1b8838b10065512465d4952a39200e1e3809910062f9417189ce9007087ca3888a111c620a444e876f0a760c5c4cd899716362ea41eb814324ee4eac1a88dff1cfa037c0308065295e03ec3cd92ad1005112ea9f834d013228ec1c58371078e024c1438613043651c444f886d1142238c3b78a4d14de29fc3528143275649dc6ff88cb0a2e4cbc0298641198a112aaadc51728a9552e307858aaa270d345eb550191ae1c224e7c76f139e4eaa99cd55b25920aec00f81bca5d74bac0174aa384421ddc99c4a91a92a0b8c63b4a539522505452949af8a962a44551951304421ddc9b788ec925f26bc497530f8eba1d6ca94930f050951b610d854f2a0251b2592cb4706262c92908d211266d1f763ee80e4aa631dbcaa58c3b17ee54c459c554b862e2c6c5d5954b1771557e3b78a4d14e254c45414efd8ede3bf2aaed27d29b1556e054928d259155661c18313158d555e0898496aaab14943995553813229cc1c18a3aaaa30c4c1bb8ba8aa9f29cc04c837714dd55362909454aa9714643db441380b2104aaa4c769198526be5028313135d551e4a38313127155165719543862e2b1aaa0cbb3062e30caa9fc34d2a7b364c5ebcbd714cd364e6c9831f062e2eb2a9dca6f149a29dca7e8a82aa731f7c0ba4bd794fe0c545394af997ae0c4c6394ad395f20c4c56954c1844253021a9c75506720dac1a992e0aa5f49a40f8836ca92b004ca4a5523a4fa0d0aa89ca9f1546146452954f58cce4a72a5bc7510eaa52da4a0d4f706ee25023fec0590ff94f0628c93c0a60b168c30852eb8eba1d6c085930495732cdc5d98c37181e2f8c55c8bf4979b466c7ff844122fd02360468c529573083c1ec818b0dca1a942a08ab895db1dc41f3434d869a193c1a685df08c618d42de82e5056d2ace5f58c03165a0f5471548458d2e1cca3e6c31517991c462fe91f086a700b41a1434d8e2211bc1a6874908da0d4c723952f24490d4e237846308da1c441a687510e920dc497583c7046221141e483bd01320d4c15b82e31bc203cc0628c45271e30cc2998b390a2e504a1a9c46d04ba20ac06380f3012630cc3b787cd15da2acca0783528f9b1dbc3e652eb86e211bc236871124492c1617182bc8e2311bc1a6875d0e921d54231846d25d6391ca8882bd05761c4405793a51cda031c582922b1c134994a9a4b0780aa33148c0471188c611bc975951124e20aec55a82bd0e92391c704846d069a1d4430987552a464abca7a95131bc239b41b580992a722c1c5658af32a4e4e84388889d15f621c41e18d2524ca13dc57a55398ea2184c5968bad17fa301410793a10e22)) (q (ReplayFast.packedGroup 6 0xd52488c3130eee2efc481c18b041920b61a68a7d00fa1d245be834d14e60f4c1a6874900fa2df4225808d029e053419b83cd298202643b782f90c4e1d541c88be724ca131c3119389184647dc3a8861314ea29c4533891b149a29e440d86a306a638ac53d81a70aaa13dc44e841510e2496240dd1f70ae6095c9d382ea829f1d2403e8b7d10362f2c03e844b23ee0be419b881b013220b4481876f043e14ec3a48b7d0c261d544018beb17ba251497083d50d4a053c2aa889d11561baca878c0291db062c1e68b46905b188c12b82eb05aa007463b4337878602363a4807d16fa1d54416808d12220e445f39265098e02645e58613043e0cdc476495d834e13da476c76f0a76310c9d44337843e0f4c189876f0a762ec45dc88ed1755023641682f90e9201f45be844b0eaa24441c88be710060cdc8fb808c922320b43a4807d16fa2f2c03e84c7013220b417c874900fa2df44888945843e1dbc29d86270ea2184c6008bdd17fa1fac351814707ae02ec20a94f31142227420b88890f36300c25a8937830e52f2488c82d0132240eaa88e72905b0d3453e807d0e922df44168099098e0d34541876f0a76184c4818a69150e2a2c1ec86e50d4622ac44e94be9207184c11083d30ede14ec53c8a7111db1a8c983482d85f21894311844b23ee01f41a6875510360e445f3833707620bac12b891b0b15206e03e834d10361d245be8a7290370d3453e834d00fa1d245be954f1ce502361d8808d25c11fae5e593f717f910262f28457084d023612b82ea81131d743ad85e705aa0234044820a85f31d2403e8b7d2a7d083610f881a83b719fc28893ea83374014a098903088610fc8d7407d841a11ac03e40ff8ed6347c9be945680fb01f41e3820d0c4e1894311875108121834305819b01fe2b5456982f92a8e1d940ed894515962bdc2c5821f0a2a4cdc44e88711a4a496457a84150fd5076e1e382f901762b4c3b295470ea2184c189821d126e2b442c58515266e22744388453082a105c3f58ace81ff066c03e83c71796076c0cd8217041a102430685f100fa0f1c04c876f28e2227c46b80ff18162fac28a86e50e1219fc5ff41db833601f41e381db1795205646b945683b7066c0ed809883370834204860b0c1a01f41e386270c4a188c1a687510336292451e8a45122628e45238a3f122214543b282210b164cdc44e887124b2349420a8a430fd7357c24584d0881301f41e6807d078e0d3420487eb1492554c51e8a45148e1d9428a822126de2bb2204c07d03360f1c5e5807d089603fc0cd809903b6085ca38889d10e21dbc29d91f7078e083431386130eaa200c5f58c0b2ac62ff45d69461188634943519265180630040ac848b24661a5497093430b51076e1c192ac833701f41e3834d2aa629f47488a7281ff0f0403ec07d079201f4106834d08d603fc40a8ad3081208441e1819b0316076c57b876f1037027c9b941dbaab20c4c3b881db15a12056aa98a45146e505451e40ff841a11ac3138815103602645e580ff0ede085c416955917fa2eb45f580bb07b2062c04f85172446058c908482d842e51c444f92731ce62fac0c5955a902b0834235834d2aa6205453e941f14e5206e1e1807c902b294c54f4803933a0c4c4de47eb958e0c4c56d440995560c4c55342f9959a0c4c579419b95e20c4c56440ff965a0c4c58d407d81fe01f20cbcc0b06262ee207fc46b041901f603e8ae100fa2cdc10688ed00fa03fc61b862715f2026410b8c0f0a821d943a4875517660f640cb838b24d20ef40f88bf506d6062c372832924ca0eb441c81ed028a340461241978c262f8c0a183bd157103fe03e834d14f901f6476807d01fe2b9c554940127260ef456c40ff869a28ea03ec8ed05f20264204820d0c4e066c10d9471113a1dbc29d861316362cbc1ec80b927ee03fc594837d00f903fe3a486130eaa0e2c93483bd03e22cac1b5946124ca1a8c6808b3280fb257c4ae821b28e222844718829113a1dbc29d8b29187e1a940a193ab06a237fc1d388ab0d921e6c2d9865901fe1b8c370867d00fa065c3f5419b843651c444e88330ede1d2410686270ea2184c3aa819b06e20df493483bd03de07c4a1683d901724ce49fb84151006206c1b54803a7262f6a0cdc21b28e22274419876f0e9208343a886130eaa200c05d93f7082a0fe40cd8815071649a41de81ef03e250b41b583d910370ca493294431a0213dc5f88bf30fa920569c983bd17b5066e10d94711142238c414889d0ede14ec1eb86a5028649dc9d5835128c21b243cd806100ca08ec32c80ff066606240cd48038c4e4e4c1de8bec88132cf404c82f911da08343b787490c4e1d5460a8bb901760f64204837106fa49a45f483bd03e22fec1b5818b24ca1f546808c288813184c3b78627182a4fdc20a80bb043651c444e853b0ea2027c28b8417100651b4618815f0f36061c9c742f991da0d3404c8a83149a083431b83e3050e0c9c40d87ab102a1e3c003821b0a76189c1a6875507e2227417c83712552299c53a83bd018651e453842f98c4e299c53a80c304361dbc1f8889d10e2204428c853b050e184c3aa954908a61024925882d05f229bc94f838b28f126be9328d0091db0d3447689af1795273e02c826c935f0d34476809915222cb410686270ea20d34476861301322a44605876f2a4e) (q (ReplayFast.packedGroup 6 0x497c4a24cc789f6331c9dc8904a6cf1414482463187c218c43b041a7842a4d9a0d1c1a703454f6e9ed870ca82b1c8434a54138e421b4c34a53f586ee23d447194dea7a714dca2353bb9de2128c75153b3a7a65152465c51f27a6232a9b7c3fd0b464dba0d1c1a3005d1a6e34d83e6a75f4ecc1f353ab840212f29d4c1fb09ed4e9e37884f6a73306a49cc46f58dea1be42c5539780724a0e2ce9282a713023c216537d803200ac0994f17802a3c5a9bcc5fd1d454dd62a0853b18f54dce6ca8e1aa6df178c2c55351a6a2506a9acc5410a7a01fc2ee8420801f003c0515357820e04da9a8c6bf26714a0e250840525064d0e29e853f0cae120299cc5410a7e524299ad283266314f429f80fd09054c7e3c79474a617015420653078cc20cc2134c5a104d14bae019806ca5cb00dc05980d9248d4b8e3fc941aa5b714646174f5d81863d72317c68d0d1e18ba956c3df0d621d82954c605272d35ee0488d7aa3f747ec14252a18ce20cfa6f3c59f1bcd49de4eb924b138549ae848907708624212925c67f0131490e90f9021085548ee2908509166948de337866b0ec11ace35987610cde12f285fc49d217d433e25090cea44f487471e52239b12487c810c0cd240d015e810902d201e015c8134323a9260a843f98819064539967328322a3d319943318760a35f169c34c47cb845602b4572416f823e05bc3e584b4a3271ab4355858aa2f7186447e50e386fe438a872c6072a9508ce119878924d138563588e14928b0c7c4a247c98f9204a2871c067063205cc9ab925ca1b71e0c7234b8fa6ae25125b4c60d261901ce3b994f280e31de4399400180e600040384a5794ae2da45318313171d21162b8858110892d8e89a91390e0e44ea52bcb63063e0c5452b4b6396c60c5c52e48458dde2112185c2430615436610e8c30a14308741f44f5d8c3e49647ae82f6a1374c2c0745089829a0612831c041049e04869138120959f2b3c8e050399bca450c8b184ad20a940de2549140a00f450c8ac84a320a940162f484269fa31d443a286529eef44c489a843d227120b6110882c9ed305341d24f5d90ee204a095c00d1929049609580050249327e02a86410b1e0ab49984b1783ca114a586cb0d162e0c545884c798ee61da463c4b418a2613ec5a04ab3993e329c2868b5c954f2acc5534f53895a36aa1b0c10b06c133fe18b93ae910f13ec44345e78bce33fa5e2c5a117892b560e98ad4947317c451c4a4f842e293a1a8c37d06a13d36378947a9dd71ae47754dd78bca375a7a1c3fd28b11e560a1879496030dfc1c08b00804f18cc1fe802718893ce65128a2b08ee287279bc5e5084d009e013862c9d4f318c59f850118c10a3e1478ace9d23142c28b8c869bff12948034acfa3d2128c84b428f894212b4567828f21152bc65678af120812b3e25084ad207123b656788ed25b537966f2905b094e41326f2c4ab095245225e7c30d06362f3a584c38116112fc63b9935127352f562de827e95672acc186831b17a9153e3b9854e959b2fc45664aa7954e2e32469c8d31289377668084d099ff16f46f24cf19ed244dc14d90de98ef3cac14c8f1a98af315c7d382991eb9315e15782972211310ea178c3f9ee20a9c8574c3191a64de2613cc271e95234e46989109853129c24d8f9e984f3d2421f8f1880b301649724b2f85de2cba5f9c14925c52fc6a4594a324752fb65b28b8b062a2e725ebc59d21b52e1682e906b0942418a5a3c0fd09462e12146c03700d6490c129428b851a0a2c7a68f4305323d1a145cb47054a0a2c7ad4b47968e3e0a146c28d055e0a5c15190a0851b0a3484e829b21710a36153828d21e52f162cc859321b12efe2ca859b0b4246fa5d8c5bd05012e8e8b484ad20b12d1e1478f54965f0a6c6ee4b25964a12b42519192964b460c252917a95f3016411d807f25c92bd632b86591eed2bce5798f371e7212847a04af395e612b42518f9e95e73e4c2528f8a95e3128c8684ad5808e04c2566cad51ede2b347a24ad595aa4c7c84d4ad5854e0a348724ad39ede0a947a24acf959e4b6a568d05120aa413402b9052959f12942569140959b0a9c1478f52959742fc81b84a5218d2b2628b8ab9842a0d52559cc7106222f12553cba3062a2d9a54fc5951c852a4612392ea951701540298fd0950f0154029910094d3010c25692bc94a7015402990e2949319ccaab424ba90a092a523c0411e6d28e62cc92808897112c51c47b7842a1eda521d3f524b128fe1be8cf09473549ca74495f821a124a4aed089094241ca4a2c77507d525064a0838329ed24be07d82c092231dd432448eda542414a416cc2724b9206e3b993588a9f4d442a74803841e4eea3fec2210fd71ddc99a444baa4e08641098ab081ff142407f41b58dca062c0da870e86a703249d2434d90da227a19bc1a3271d0be62dd87fc829f5314a39408d84aa0af203ec07d0c9e0be203ec2f908d60be4225874900fa2df4046814f066e20b41a68bcb0e920e443aa8be7029a131c1e68b7d11da1dbc932862327121d54611862723ee1d44309880318021fac40d86a3082a0d4c4ae8ab291db0c4c3b78bab12062c6a1a6c82d00fa1d540a78cff05f20e445f38337089602341e686232712308c3a48b7d069a1d743a8875b125e2a7c592881b246e19a4399891118ae23b427c821f013e) (ReplayFast.packedGroup 6 0x114a191d54b13ea06e427c8921043e1f8405d88e5266e0c8c44e48e58ec64c32191d54b13ea105c438888d08a6347c39d89e911ca0f044b241b99242087caa589f50fc20bb4014801b07fa0c8c059953f13f613f420b915323563d0c98684fd2a9627d43b19337078222740dc89e89e8718dc17391d52192164c15080451cc90c8eaa589f50c6e0bb41fe819b18263d0c4fd84fd082e406c8ea832305ca43227a1c3fd07fe4e64a9f93e709de27a44b281fb0de24d245038947857e3d423f0d54b08e624844fa802900360ff41ff89470fc23d0c4b280b323ae27ec378852509dd475e490809f07fa105c285855720353d0eaab852b097e3d0a3f0c9f51406281c1d487670bfa475c490802900360ff41ff89650166148404f87e1203e27a420b954ca3af280c2fe89f507fa555c4fd84170a12155c8eb4947842e13344a355578a4e54faaa8c4cb1409552e319954aaa9b4e644fd554b87fa035422e497592ea0c64186891692eb24541898974aa8f4784251908eaa8b0ff4313845caa7f067c9f3553b8a36140c516552787fa066a8fcc0d523f1546e91f9265021e04eaa89c38f0d620dac0f8926caa1f15bc2bd826aa9fb19bc24853038bfa153a7e3c2232605378e6f18fc6a9ef08b43c3838d24d1533611194cca9d30e141c08afaa98739a460354c18ec2139ca5ed237092d2d9e5b383131719529e10a850125d13c2678484411a89528e27e85170a1e2d3a76ec441086a3b72a50c519042a4e122f5c5eb076e0b52a49c4df0dfd524628a850f174125f6a488b6e92e7263c4b9831512f9330e10d8cc2a9232dec18a8b60a917177c2f0876082e7050c1be81729987030c30f8cc2a90b49fc525547baa32530aa36cb6f14b20c4c5b04e518ade3942a01d46d280551e63338698a807301ca018a7ea8e32dcc18e8a76a8db51b4539831d16dd51b618d831f14b151a63a39268a8cb0c6c5445325a64a2b8a862d3e5188a487c1824bc597ca2b8c1ba8c06977f2efc5e290c50b1e430aa2cc68d0d1e162aa01c31916f54ed654c93b517394ee69f2921ea76b0c64632509f863a0c7c5c54fdd87c20334047820a979f3f4c1778fdc97872f3c5e1831118c92f1e5e3830f061a2a225e3cbc3063229aa547c3370a6529b6536909f052a430a536c2a1051243ea478c8f114da0c3c1868a8e94db29b418c8bc6a633032c062842aa60f18a403e49198b422462969c72b26094b460648308a5370dec5ee528b8ef64c328b5c14d251511ee35c946487f70b4c37d83ba847b01542d883fb0066163c11e80770bb615b43f4881f0f3211eca3a4f75888244a48b7844122d638bc7ba48179012205c1924e2f806638ba271c5e909c610b292ecd7b268e10a2923c08b08b210a20e0c4e5038214ba90dc78f1aad486633384dd092d3c1e13783088f7f084404f87be9e0b0dd418a88d29e0726bc9194ee98ae2160434c4ed5854e4b4a764c2ef295d11f626e92d084cb207411d865901f61fb43c6826508f93a8609a90389d2f15cc3084893863e30c20efc4170dd6065468f84db1126077c43a84528757062c1d54e8782b21ae4919836f04de0e926ecc65701fa37626dac86f026e04e40bc931881db015414985bb00da4864a0140e781ce077c0764d9987ae050c3f14cbf865e32fc1498d988cfb19f42fc87088a1b1dac0c6850d1b69399e27e841709b74cdc9dc84da9c9f10cc90d49a98ece26a2724c0531c7f164c6624e198ade38362bd869890c7218c6924e0586320e0492e4df5862e18646dfc7731d9201ca5c2c4df09212c965928b849b4b52b45bf4d8394923402693c3a506d9341e1d4826699ab04049834cafa06212848124bd78bc610b2131c2631a0d22ee1e891f68c8716842ca917e8b7316642c9859d23e516de2c98bd687a316142bb86108753160c2ba861086170914185434b8d620daa135d2e10ca5099e2ab819a8007383469382e31c320cbc66a829300a6383443f8e3f1a4e36fc7508e051bea176c6c18caf07ba0f441f083db1b4a05842cd8003006e0744135824f11760f3c03d80790fde16e42db8701000e485430082c504ce190c1d4834b11862c6c5d682130fc5383670c832f1c1a0a4c66a4e0d9c0a37d46df8ea11c32360c66f880d0f56024c1978cd51c92014ca504e0585ba349c1f083dd29623a1c6df843b1d4136fe70c832f05be37d46c18cd500a60a4c17482e51a4e39242b18da484d737d41978d83051209aa6c1c32f05de37d26a1c219043a2912677cd831d2e33bc6df847f00863254178859307ea10144268e0d02563c1c7278d431daa4a6c7258e05177a3c0a6a1ccef1b7e10d42198d4305ce3c0a706ce970a8a1524706807508523b5421a843300fe350c78182e11c09360e6778dbf08fe3a5c6c184a31cce3c1a706ce9719de36fc23f80431c1a0fd411d93b50f193af611e80770f19399e7338ee880b308ec02c4e2f81c2327a677ce971c5e18dc67785a1192a3c1417894a7283538be6778ebd0b4201142a1854908e60364717829f248d360e25684a128d2360a75ec0551d79383607e80fb1c193c1664a82a11c5d393e32c86571c1b393c7828ee88acf1da4706448781fa129432b84868ac701dc135c5670ac6158413582c68acf093c45d87ef0ace001c163542d8b2a0a9ca0d8c1f1a4122ee45d824ea8431e1c329525f80e6)))) (q (q (ReplayFast.packedGroup 6 0xc5c3dd88cd111e19249c689050876288c07484c7042e254a17ac1950dd614f4aa5886b07aa02641fe84fd0a9a22a445282f5115e184c30c845d1346245c05a8887043e267c4d28d99098e24e217ac6a30d4a267c3cf88e4847b0f5404c83fd07fe286451489a7134224a4287853b0a9a02e418b8df50c32087c3d7889d1146153c40888ab0f7610ec22082f50dce03ac8ce823d23510d56226847283bf21ac231863d142a399c06080c90e76077c50c8a2912d6143c110818b208a0d544a880932715399e4358e670c2e077c50c8a29134e25ac1e489bd062a4bd2733ca2f1456230c4d64a1588c618f41a98a150c2e187c4d64a1590d6077c50c8a291456269c28783cb137a0c5497349a187fe1a8c35291d083bf268427e81de93430f5404c883d2ad6286a39dc73b0c2e28bc5158221032a399a31ec86b07aa02645048a13142a283429d888709f61bac4ee854d0d4a228445288af11c618644d080c106ee506431e933ea863402481184a120594f661fe9147086a45529d3d307284113be1fe83ff09ee359c277536da43a34829a5d32727fd478e8f191bb094247c273ec21b1cf94c8e9838652a56b0ff451848cf8ede233a783c77f1c8d25961ff86a312c927e61ff86a30d4a27e258bc465139924760648f0686471d94364832311c120f61ff86a30d4a24723dcc877107a105c58b87b8944314fc29e8a209a0f0ff468349dd87fe27746808a0a91cb0ffc47249658d4a25924cfc3ff133e34044d251d787062bb28e8ca211a0227827a1d501113d224e30b8892950344c48998a35886644e2518c0cb08b9281e17583bd05a9281630b86191426552c4d54a0388ca18424ffc09f0f5d27ee20b92b483ff07fc3b049f9936a34044e248c18b4223024fac6b106d11f7607e9062891314fc29e848882eb05d410887dc93d302e4061891b08c626fa2b1c03d0ac5279e3b48d8c939f16ec4e7496593ce340451348c389fa52ea2dac3fd07fe4e9a191c8d70e190306aa580c10646276c46189f512ca281c2a089f91406185c3b389fb13d21b9429085fd135223bca50946113fe16d4aa849fb93b6030419188c3140e27e4501954b13ea25941fe83ff27324c8c4fd49f9864603044ed88c312ca11c44ff936d057e281c7a8934b13d1230e11880230afa230ca13926d1409230e04c88c3077a25844eb89b7127e1b943b2818b041e275c93b88cb1385230e2c3802d077a0d0c011857d118627e4502c283286237ba4fcc0c916fa4e2c3a489f785ba4d824edc3c91379250e29284fe86470d4c06041f7842e019c0fb40c186461874060492186be0a0a47dc227284d18761e3896086470304191891b12420ef430e88fb136a161c01683432a960ffc68093dd2a26250c0338978928708444df89b7138a25e404c854101760f540c58145070a4f6247dc61d077a246caa589b702860f5c10884f9031626fc2a080bb0f361f5ca2a461d9236552c30e80bb137d18761de891b09f2187449f8587005a0d0c4da88c3845a0e340a6946906d520ee1c6814d27f11876aa5883b077a18740c589b6907714ec29f8541142625242618a0a8c3b0ef4108883b115224fc055861d028e27e44fb9401139518761eb879b03da1f5c41c89b713ae23ec1eb954b05da0fcc372936903d6510c19689bf01321d9435294572492230c30e8b9090770f5c1a383bd0422161c01185750b0615f41ff883b0fc604f40a389db050627e45028943117a07ac25e82bf0eaa0c12502c4c7138927e64ab84c7144d27de0a384c31389276e49f83ff16fa1d1c25e89c492db019c78e49218792030248ec9e31a02288a487c4171411239648e8d01124d0c8e48d80c1078e0c8a435c86b14621dcc51a486b8eda1dbc51747e1843e206a191c0c10052006c05983228c37161c2ba86988b970ff41ff93e709de07ec3a892068647549c1e4832289ff0ff41ff8d8e864717c41d483bd0c5211ac16f84ff269225c40fd93e7064513fe108861b13e627c427f85cb13de061c9f3461baa96186c5098a170c9b1b94a50461b8316027c10883fd0b9628cc29087350dca406c3eb8417106628a432693e68b97027c108952488a7185c40d444f882e2722191c96d12d6087c27f41b9a05a3e940709162818303044ff846b0fc10306490954b13ea161c2ba83fd07fe087c0dc84f9064627ec9cc89e90182114c50387690dca4cdc44f88d70c36113c2e58a0513ee1a4433f87090866469a39ac09f26d1172e3f081b909f2248410f8453140e1da499b889f11ae0ffc1fe832313f64e642e589e88c3706e427c89212a9627d410f8453140e1da499b889f11ae22741ff83fd064627ec9cc89e90fc21504a3085b5140a172e3c094570be24c322dac3ff0d4a1a8c4ed8d0113f1114e3f084518ef62da2060c1b909f2248410f954b13ea02ec060873508a621c454040c19242552c4fa81b909f202ec10f80c108a211242f8832313f61f8499b889f24e60ffc1fe939913d213e49b489651abe1d149864451aa9627d449080bb043e06e427c80c1064627ec3f0890f07fa0ffc04f89651e9a357c50389f70dba1da499b889d113e21c446b845108a616d430d85cb088244fc0708f888b9718dc1f983fd07fe11143848401094219fc33d87ed1166172c8e843238372152c3f084d30646183429640c190d6201c43888a30182) (q (ReplayFast.packedGroup 6 0x3f9a238c3fd083b4584727915284cf19fc2fe9168832b00a409c80990b0e15d41fe83ff032a1a8c352846527322684238953b0d220ea44b2867f0bfa099c8ef91c3083a14b2238c099032a04e435186a5078611961ff89ed1a0227620d3c139034d065609c81a70329100628785031451069e1e189b6832b069c04c876d0052161c2ba83fd07fe1a441d48195273254ec29682671466153445088e30802190493b86c488030ffc8f142678cfe1c420cac5870aea1a4404c876d005204e41fe89f113e6145433f85fd23be470c8f881950a5a1b7427741a7805204e404c85870aea0ff41ff81a70d220ea413389bd063e10049cc89f30cfe146c20544018b0e15d43488029013254ec200867f081717f4ab2440188da24c2133c02902720264958837104ce0ef44f942678bfa526a0d3c3c313b604e418f846d123d015e8dc900b087246b2014c13913d600a41e18a1e805304e44f5840100ae04e44f580990eca161c2ba87010d22069c1ff83fd273228642848029003606b429a863d0dce02cc23883a924ee47c202bc13913d602643b28701034e0ffc1fe93991432142450d852d00ae4d2c46740578b0e15d4380869107fe0ff409c89eb27322864284927700ad069e1ff83fd2732286428487010be2099c50d852d03361004049818d034d099e2fe8a1d0be20ff4014801b04ce10040d68471016510061e08968827304e44e14345a8ae4c9c87c41f98e1223e41e388a521f226f20cac51508663d0ca5f405792d20ff41ff91d9237a54fc02b41398a9e161c2ba81950d220e9c04c802d004600a42c183f30afa0ff41ff867f0a3604e41a281f908ca030416a828508161002232c2f5107a1d9417a94c727ea278a205c1f9032a14dc2a78099078e26f417a89ca8807377c88191b10876403a0fcc099032a07e42a7813912c2555c2c385750d22102c23283c7137910068ec91e5237a472c8b99125220e19840808401080616ec2ee8af88817146c33f86a30d3e1a8435289a1121a155c20544658a3619fc3b283e3298e23d447194df06ee25044f084c30b96277a09cc54f0a36026433f85870aea0654348802d00360ffc23287712a7e04e487f47718aae11941ff8d010a9e146c04c867f0eca065401684ef09a2053441d89bd05ea531c51188f511c6505c1b893f8883b15d42c1841708662774501956488170fcc1fe91d9237a472c20b841d080234e4205446587fe153c28d80990cfe161c2ba81950d220ff423291d9237a015e21a843300ae0ba48f8446587fe34042a780990b0e15d40ca86910a6a14b423281d71a0d119623289c90a3619fc3b285cb1416347c44688ef298d172e28d86e507fa0ffc23b9367236e474c446843311de1c2226cc37d29cd0bd6372822103b5097e27c953f2a7508ce1ea876d05e907e626c86e5032a06b40fc85350b8a161c2ba8691013200a400d85cb1432097c31e86e7016608cc23887df143a23e44d446e787fa341c80d8465121d18f6049809f1a0e11c4492425f89b202643b2818b143608549e08d8d0be2024c12f45cb8eca0ff41ff867f23b247948de870d086a128ca9c88f889b306540d681f90a6a17141ea809912ca28b437585cb14661dbc4678e2b113a184c4468d1f142e4ad426c45cb943e28b40d6802d00360ffc266813312ae047c42884bf144d1716290851d143d08ce04c8765032a17144de823324ee0dc438688f511c627e4364454f832a275a0fcc1f9032a153c014801b035a02cc2358d068a9f11b40fcc1ad032a0ff41ff853709de4f9c3a786dd0e8a07e425e84d90a9e066c16e82e30b96134431e8b7d25ee2b344bc463d835a065495d454f8aea160c237861089b300a400d81ad0166097c2f8818b032a026426c8a1b146624ac28e87650cfe4eca26cc18b0ede085410693c11261097e0ca81ad0a6e549a0cac4d9032a13fc27c85b5030e250c04c825f01260f244de8771034e272a12fc25f032a37842da44d9832a0ffc67c896084bf06541ff8cf912c206544a1809904be1dbc4e5425f832a16d40c389431396083448d41df933a26d412f8978832b27240ef819509b211b422f8029003606b4059850b07fe2824491809f0aae1e7c23b902289b327240ca850b03be105c23681ad005a00a400d83fd0166155c266901b0266027c2a78924832b27240ca8503079a25a20cac9c903be270c0ca80c1137a0f2c4ad94bb0c7906564e481950dd6077c37387af109213623d7c1df1392225c68f89050f3f117c25f8a0a89b314ac04c85870aea160c2be84cd08be11ac25f846d09b211dc79c88bd124e1cee1c18219128913661fe83ff09b2473c44884171112282ca1b89488dcf27240ef84cd005a006c09985570a9e105c31ec45f12cd153e1fe83ff2356473c251908085eb185ca7141df8132077c3bd82f514521dbc306846f1252087c2aa889d114622a443887bb1092276c702898b08c24c343298a0d134e4c1c92c8b3b08764f6217ac1df05ea276c27e90f9113a223468f84610132282444389dd06ee39a217ac1df1436140c230877b142652ec5b489aa847b11dca2641df83be02641ff83550c7a552c11e8a1d145e28ac4d6892d110e14ec0ca80b9043e28945dd8d01115227946cc84c712a908f61aa863d2a9621ac1ea8099047a14f437582f5107a286c4d58a0512561d0c45885030172) (ReplayFast.packedGroup 6 0x16f4987457786ea3aaa2bac027061a0c4450043e5908e0f922a7c4371f1909163b48554804f266412182451bde009a29ac24104862b3227ac3030e9207cc93442338482090c15b4027933208cc013847304860914943430b8bfa0874449423381aa18cc18540278aee266412193e5048a4a1ca2e8751060607ec2c48027048e0eec11985570b1200ac120824309ea133425f849726fa2b3415b89891306261c4998959023e2142119c7510482090c4fe84bf09962b3415b89891306261c4c9897f12f6263c28186a3046508262c48577041114ae28b92e6879706a41e544ff87321a52277c6b107390fc610a83f089b3006c5f944778d9a1b4c3b0447183a611a6043938288cb01542dd82932965113e327865123d110062d08593215904866bf804102410ffe35685c087fb010c78943f395ea3de43308f9e80b316ec02c43d38a0e147c2898ca28797091c12286fd07750f1610a8517013e4842102c8f114ad063e27b84f10de214da095cb9b16262e2c93f8ba081833f9489f844122a900a69da909f28ca297a00dc01b031e00a41e284cb099e08144de8775089e088449f89c5138603040a2932f0256258418a83531339081601484cb1396270c01484cf127e006c3b983c5031e27140a2932f0c3907e610c8b8f11cd030600d818f1236497c4e5402d8b3a1012011c7812619006e01484cb13960f2c014801b005a008c2be80c1137a0a140c9c3970575006e4bc8023005a15f414185750036096c566412b831e0ea2016c12b00520f4c36b838f137a0e4c0c984cb139a11bc01681f9129500b600d802d026e0ffc4768205126a0c644894205831e086472f8204851f23b477b8a6d052a0a3a1e9c0290256064c36b802d00360ffc09b8af313850ea63bb882c840b0ffc4c68a1b1256019c57941f9930a019c492412b87fe34040958a25032625540a283a9132207e40c7802909962874517877721c64cbc496896f274a00a410080c925ee097a095c3a903f200a435883df0b0e15d43c0846f040a097c12e92f70c521b6c986812b07e61d82102c20500521e0435883df0b0e15d41e987610db6194c1f9c7130d310f4e3148975031e44c41fe91330c9e28d21e5c18f1ce50ea64e680290d6230e40fc846f133a063c1d483cb22610ea615e83a907970c4c48d43a9831e0ff4899843508663f84173913883f326f41de81f8847b1aa411e41df8c32218c488418f831e24fc0c9c4cf0051063e01484cb03be063c1b880290b0e00b42be834303261ac41d480c1137a50eca7743a986e2161c0c7802d068600a40c989f503be08641bf8979139609bc4ce83a908de27321d4c3150fd5064e0ef8029075250ec0c943c5898a00a20c9c19313790ea64bc83791369077e0ae8371005a008c2be801b07fe0ea40c980c1137a0a141e383c90266186c15d81df1dee270a1d4c0290996063c0ae8371005a006c1ff81f9137a0dfc1d486d30ef21e041e28deb026e246c4e18d9311d90f1648a8985131a26544c8831f26350ea60fc89bd0052132c26280290d62161c01683ff068625e44e589b7138a270c1a59045198e55a436d8961139233e48d741f98052161c01683432a25064e1ba89b4831f07e41ba89b5075207e41bf821907a60ffc1fe939906e234040c7891b139227144bc81450326552c23492b508e2119c4ce89cd0c26272c18a84fd26ca4c0c1e24193879626fc1ff83fd2732272410c899d09b2272c3bb8555113a21c4692418f83f20dfc0c789791bd600a20c7c401075207e4014899d031e1ddc23b418f87fe0ff49cc8d0114420c4c4e28145139211940c7819307e630d440988a529e6113e26c89ca87e70e9c01483f31146113a1f9c61f12160fcc3dd84d913964fdc94f87a1101a0184032879889b3132c014446584320f4c014879b113a113ea79847688030ea40fc8371080226744df847100521194100825f04ba113a238c7770eea2c5c4e5444f862611c4227881288ef132c4e5447185ee186423089cc88cb0c4caa289cd0eea119442390a088cb55144e68775089f2294a98845f13951006aa589be875307e41ba89b503f20dfc1d4837112f20f2e16593c8875327a44ce425f8d620db20fcc3bd1379069e3cd87d70361065625091c482731a9426c40298052065412f8195075200a409c80990b0e15d41fe83ff034e1a441e5852d0a6e4e6427789f113e61b743b7867f03f2474c8d891030946074c84343cb87fa0ffc8d591cf094247621d4c3a9032b11ac0ca43a980520ea412fc4f9080213fc12f43a9834e026409c83ff07fa0ea49cc89f10ede153444f88d7032a00a427789f30dba1d143a8867f0e1217c432943a9832a118422789be832b06544e6425f8b8a146c12f897084cf48147fe4195805204e40ca853504ce0f2c27f89ef0a0611c4396858284cf14d40ca8029027202642c385750d220ea413389f2879713e429a8195005204e404c83ff0e5e23b42da854f079614ac23b89bd13e211941bb933e8a9f00b400d854e8b6b045c04c876d02720ffc4a18cf90b6a27c44b1818703de07ec8fe8093013e03cc48f4535832a0f0c2e583ff07fa4e6401485870aea1a44296853511da074c68345cb87fe0ff49cc80290b0e15d41e186912a76160e1ff916322b212848a1454f8a5e1334099447780520ff41ff81d3139211dc8a09151086a))) (q (ReplayFast.packedGroup 6 0x43fa583c6f70b152be60f283c495eb29cc51d837514dd2bbe6348c6118be318c56f84fd1d3d076e10f81db0e721542569cbff18422a8c60d4ac381322f849e88c1a95230264573941d17d129b61db8a0294af086c51e4a43a6c21d247234a3580362412519c6c3126528be37d858a86770cec1dd86fd092128b609a822d12c128ae2d893cc9453128c2569026944f25a4512c10d2589288e7d78fbb09423eca510c7290ec1287ea999084943b3ebc7dc84331f6115660e78559046d286e50d84a90956460a50dd17d095a466250cc4a720c9285e35b86b50b1528562f48760942712ec33a4a0d8b021aea505c6cf0daa1d82504c4ad095646ea502d0190942404a455c8ab13cb043433a415b804a056a338c761077619c435d495992b207240df89e494071b4436c876094031d343ae865293ff00e42c9935493fb239436d49fb82f205fc10549f9a3ce12848f949f3920a30f2490c5bf124127c67b18f6508623d824f7c18f0a5d27b6583918a93d71d3c3a286da93d3002c09449e7a68e11ca4f2c15b0415278e256891893c3307c2b049df91ca21424eec59512a3254471e49db92ce162a4ecc2ef1b2d275e02985b31cc127364ab82849397041c01749c994ee28ec08f8a4c938b1de44e1c6ed0e6526fe2c0833e937b0ddc04c461f8c3e4fda4dbc1fd03ea07624dac30f06322eb24d6c59f1a7926ae338834089d713ac0ff49a7a4ca4dec72c49a58ec21ccc1ee83ce934706940d0802e9343290ca00499f96f22dcca818b6a933b07cc9c8499984560324105442388461be49d4845c932b017402d820a9327044c3398d1093230abc24c482f903a20ba4c7c59d262d236e15685b311b5226e256889b252e00b24c6c025026d25764ae898d211a129c838498d8936127483c495d92ba424a4c5c6b119e9262621584290bd213ca4c3c2fd18a5113e5b5809906ee2dba006c00d089d11de0068476930b00349504983801a39ba4bfc00d1fb925ee006947a92f30034a454977801a53024bac00d297925ce0068fc692e300346da496f801a35a2318c00d0c61257e006895e8d670034359494f801a253a4b5c00d2a3125a6006923692cf00348f44965801a47ea4b1c00d255925860068cca92b700345774671801a19c24acc00d28110436006810c8603003418048ff801a23fa4abc00d259506f600681bc90a300344284955801a496a437c00d10dd1d86006876084170034105495386e22e5c6748ad29297062c37293da9293084c9d792f2928b3e547c4843f1e49250e3348d5c928316ec3f6400d801a3bfc677493f8fe21e4c71e4895831a529a3adc59d1da11d2e2b8825a8a93167475645458af61a5a1f8d39307e1150e00993e08a730bac16983ce88ff228c3dd8922869f0c5461842f1828a39f2006c34f05e2150c2a4800d087210c44a18bd308e6036466c8e1d0a7232544a282e71b510d3e725893e801b0bc42a1854912823a2c770843f1a6e11cc06c8ce31c4e00341708e00801b32541568593165e25141a7800d1b660154772847f09563312178c75b0e96194c4a585490a8a25242138e8b129615242a28949084e10fc69b8c950b2615242a284271c4e0bc431b82e71b660a8402285cd11721fe444a4945806e225476a87ef128a0d3a4a5c94b086210dc7524951a5c622e24a5c43917a60b9c64a82f1086218dc70e8cd91b520a7c01b8595297125264a185790b02161445e4945a42a3b224a1c93f12823b842188ea4928310f421b8e8a927f15142a4927b127e3a942218d2a927f10f421f8d4e92731ab43558755117a30f249ac6a9289924cea3a82af26d924c60b38dd8925b49549cc45358a6a08cc4bb492b9ed20dba494c443228d249e3b385fd27f901bea0d80370fde1fdc3f892150f561e4c682834700dd249623d83a09247087c074464b8ee6192a39ac2110a421cd248fc51713fd246e452807280df173c6ad806e922f14549734915a73e1e6245dc3cd1175244e2d1931492231dcc9ae490f813e499a36fc19903b1034e069802e83b7087c0ed41dd816202a441641bb831a1b7c0dd81dc89b7063410a84da849b167c1528d9d1baa093240bc81719bd2436937939892171d9c2fe93fe920b1d543a486da91f3145498145d39d9a273a2e8c6690b4e48fc19f801704de096a2b0c5d30ac2174200dc01b28b123d600d90e491e3006ca8748e780364fa237ac01b0de909ae00d826a8347006c0d1419980360662472c01b2325233e00d939c8c5f006c31748bd80364aa2455c01b1521008600d8020814b006c0524897803636ea449c01b2889224600d8db8911f006c946462d803618b2443c01b272921ae00d8ac290c7006c97041bd803606f2428c01b251120f600d924e8ddb006c376483b803648320a4c01b029120b600d920e805f006c017458b8036162a3dcc5090c2e17f43b386e30f7223e438447eba43e497479b90208faf19646f347af8876110487b47a182760f3a0ffc1fd03fd0d163b583448f3f08544f347998a1227ea2bac57512e509a602282688f2b0344a6d43398b120ce23b8c66f17091c4e8218cbe8b6f16842db47118442350a373c21d12891a463bb8c788c7b006c176802725f118761eb8eee8c37085497445dd847e1e5219cc6b50671172e15394e08b8b1daca6345b58a2a32e22c3c6671b89160e28e8e908afb) (q (ReplayFast.packedGroup 6 0x408a897c6690d311dfe5ff8adf06fe2dca37fc77f0dfd44968818698a20f0ef4a585103a9e2259a50ac5e5142943a68749038914f311445350ff98364cfc5ff50f78bca17a450150e989ba23b2872c4dd0925409e8138043007e3eaa871cb7f0c9a2c3a86cd47118394336603830d17693b1e77493048c6318c47638300a17b2aec55b8b6f213f0e0c04c4bf397e60e72846c2cb079d421e3478850a10b42145bd8a59062e2d82842d085061e0c745da508594fe0c4453350718f061ac4498506d973e0d0a822cb9f247d0dee1bd8ad69f9748147fa4f759f963dd48744c958f5e3f3a4e3cef3138e12a48f74c718ef227f25f6cfeb170711048b24b2387be325258ecb1d26823fb2453c8a70ec12c762198b828df3311421584290df2282a586cb23163a0c6c58647bf8eda1efa5e1cc4509c61d825c1c43b1fc52d165e18bec96472c8c5a24aeb97062bac620837915bd25e636686d312f24c1234dcc710d36329a821d21d28d50c263168308a04f3f8c01d904c96472c341868b22963b2c341888b1ca047470425591b89d2f160474b50218eaa0dba7f7d14922ae10d47f7501b8b2a0a847324fc19f82406c86084391f7d406e21884351f853f067e090bd087e43227b4c6b50d6e22f4a284931871e54ba280c4a51261136e28084da87fb128c1fe4f0584323c120b7c20f02dd226e021889a9217142448548e7a8ba239a448c535112136be0258dae9ecb3da47b24d5b8eda356a211c62b084526661f0899895d31dbc5744795808a50aa0a5c14b0f29255e12e89569197083c46541df862a077a80cc76d28453c1630c8f0482df05140b75013863e436233ec76d0cf91fee14d87faa00b412c89890a51ea644ea18cc31907513f9e3058535117a218c2e04eef9dde146c5af4fe5a81a3bbc5a84fdf81ae082a7eec78725b13f1e5d7830f14ed2f1e5e38b8b14be0c4c5b2479f97362e843cf8b129f732b841bf8b7898eb31d428d8c6296130daca72883a95832c245604fb399860f3a6cecd9d04860d9a1a6c445069a4cda7d8c2eb173e0b526d7cdaf269d242602589089d9b39a47664b2f893e2cbc8db4c73884e10a42bc8ba5803a0a025cfc3b105d52af65cf8b8b07062af2584cb0906fe0e146394ac1971a2e941c18ac0919f539446748c3975a2fac6018c0511862ff27d7cbfd24b22eb217cd11322ee0be48754c6d85ae31b27cfc2d1077523c630688f09f3b3014570837517c53e5e1e182d49f2b10cc8c64f79821e082a7b4c32f052e0a446644f65865e38441498cce97072e0c55e4f639c6a110468b4f61970e2e645ca8b6511862e6a575c37f06e62baa79cd4111cd11ace35988bc9e6f1e0436d4f25889e2e5e5cb8b789e27014c2d994b29dff3dec2208f8499e343346784eef8a3a14846484ee5872e0f3a770cc0515c230dc585c2190d352ac61778816955f10e44a2469b8ed61a6a0ddcb0b15622c0c55781ba8f33302c3cc8c029da32b6c1df8bdc9d2314547484ecd95722c42764cead1e4a10cc7964ead888210d47cb4b17a1fe2c5c8d9895c9ccf04344434b49821a25d2593c5151692145c5938e6716313aae1568ea5853e434a5a4c5150a2e2d2274fc5eb05d53a463b4933d297d3a2e28a850f18d123c655a877b1402514447889f311fe006a17cc2ef05f139f63c088f0983f173460f88c09cdf45ac115899513320a02733c30d075139863148bd49cbf023c2144e59932a0a02725c3b5129d06760cf819c9c57137c29643818702026237fc6f10ec106760fe81ff033a1bfa713c6b909a13876a2384951985381612e827f12af0cbc4ab4c31a4f230c2700c59113ad098e13181609bcf2e6c7348b8a97072e2c1ba8b82957f147458a495392a6509255dc099070a0e0456d4aa587ba082a286caa5158a2aec2868abe92c3011c4b04981806e26026efc4fb16b5275e14d89d69bb315bc9894931806a24c26eacf911f5212847ce405987ee0162584cb0915ed37165d387fd172536ee04c8b6f16f2507c55b444f889e02641c0929a9b73164c2c791469b6b010c81a4db39fbe3dd48974da9842e29426ceca1706d5365e50b8be68fa3050c3e8941c9b2741b4252919e933f267c5bf4d398d2a1c8c69c4d8d844e342a6b4c181056507d60fa8203030935761498ef68d971db43654d5b8ede1d946534d4f975e350ea5a8ac6947316742d08a3921b934e64b38696945f0eec37b8a2e9a6f021c22e4b0785fa0aca4aac3dd0ec225545834d2b8dee0eea68fd2fd0db61ac41424cc38dfa490237fc9790dfd31763bd8652801b168c006869883430684105810b0775056e00e815a979325a49624afb97922bec6618c5c998f331c4d54d0783ea081c0794d05872e27f25ecc9672539262e3c1898a956750445594b21a8222c842908bd899eb259c34b856f0d7533be4ca827c99c7132c26683a2835732e44b581aa99b308940ec4ccb8e3a1bc4802819a998f0d8c1ad82ba998b26240cd4cbf8096484c4f74a218e3a288265cc0f101de082a64aca170ec131e63a783b506d530e61f08305240e016c5c24c3580b60a0a618c1c503352a3e547819a97e71de44b14bd38a323a7a5cbce7316dd2e3e31482ed004e0f843c088e50ec12e164ab828295872b0c56f4b699676430425590c6967712a425690d6941328248f84b2f8952257258bc95d095a) (ReplayFast.packedGroup 6 0x1a2e29a8f69270d0a5e14884cd05760a447ee8535052e1a2c302860b15a2113a345c29705760a447ee8a00852f0a5c15d82911fba2774237863708c21a2c3278a650a6e099c90f922320d62c9c50d468b93ba2c7214bc9dd05161a2c678829705ca110462b4b1d8a6e3ff24eec2e913b9286e5b38a1a93bb0b8c1488fdd05762774500d451270e113a4eec28b140218dc52d828b0c6e118485d89dd216e41aa540cfdd052128061488a81163a11bc9c18081010628044fd4a8185220ba415d8fdd28a24e1c227829105d2155ca2882dd03ea18dc5408dd7144214da58ec60d163927d611192d513ea07624d0cc0518162cb45fe89a1175937c604c8c0506ee2f8a362c76f1be21b1269bcebd22151b163b786c4971b02645ff837717c108be1179088963b133429b4ad1942e4e1a4fac0b1015227860a492c892ef4224083894e8a031b0c2c88500852311ac1484931897225da286c65702023afa17cc0e11f190a4629a82f90f020aec14889310c1618144fe850d06e60f7c4fa825f0cd207c41008863163a0ed44b1450d8a1a0a44498846f19e20aec4f082db250e51b24f0c2f90a1a24c430285350f02182c4fe8cf10c1a1af431b800d065e000c73a8da113c209a2498c2910a1a0aec17c878108de5144329930d0db628d4498837313ea19a48d7895328d924c628682bb05f21e04986846f052233c4a364291857611bc1e483bd078e3d0c28683c7077a0f2415d893105223d52498c2f90f02514436d86530c4e0aec93481ef078e0f2449882e30b4e096c8d780150cce14dc662493185f21e04329926903e648841e383c9220e375c8f2429185520a441558f5a8a1b0be43c08d3713ea1ac436d86691fce0be469b89f50f021ac436d866904be080477583df03e2161c49882bb08de14d431b865304d6188c3138a35163a169c4a98b9f14b6024c8e9955d1bae24345c685372822143456881671ed934de15d82f90f0214d469b860b0c1a18144fe8f5f06e638440064f5f9a6e11bc30682bb077a0f1c7a1c2e512a63d0a69bc2bb0c6e3d7c1b98d369ebf0be43c08653146a0aec31b83bd078e34dc7aa828b052e315c17184410d153d562378f4393b2296269bd131227233c452d82e32655342e00f80d7162d307e22c820a946b14d43118625146927563b48f4313a927665bf8b6d16f22edc58749d786261ff217cc2f9057642f429a8d0b03e20dec7b4836c8ff711047c64465810234da17cd0ef0c6e33c487a8a6521e211943fd8f7b05f23fd23fdc5930ff63d547be89d91ebd1fee2c989d701c23f343fd8fd693af00e42c989ff13ae43b2232cf8321e63ffc8c4911901c21192532ccf10c6e0b9452dd13121be44dc85284010b66307a525ca61149629943268a5aa1eb0ba487750f185be43be8ef82bb19e236ea85bc43d22fe43bc7bd506ba39e43c4177911695032a04835919b230243d47c2911b231a1fea835d06b216e45fc877d0eb2226163c3fd50b7a31a10cc8c790ef222a1fee17787fa93bb2efc31b921f21762774835cf7b1eff10cc7bf49dd93ba45fc85a895122ed2776219918f230a277485b4cdb94ba39cc5304a1b94ba2984a428a6485f3038466d82f89433286c82e8a1920d5441e175910724053bfe77f8f209563038455851df8f0e49a40f99221044e11bc15d8cf108c20f248f2841523bd479629b8f94a3c7022c10551cfa2fa46547c090f10b261fea7fed1cf1ffa10fc22091969ffb400421e8ffca32314dc2795179813230141c18ae09f2b46448bc843d1f2946468c091970862464285dd18b23363e144ee90ba948b08445224a37843e085451b51df81322dc45b08b7914b21dbc30f51d9a58217328e9c0b10152233a8bcd17d086e45e28e8c96b0165473e8c0917d08863fd2580c9f506e52af655e8b0115be0e1463351c592d212428dbcb7916fe2c3c7a88b6c852f0a5c14882a91ead0a5e7b5829721c146ce6618532a36318a44734cdba2623dec14990ea86e70dcc66d5155886245528d4c9571cb1467e58b83409fa73d146d58f6a98ef13ac105468b8d1631dc15782971fa5466650b83689caf113472b5193807201aa8c6c5930b32466a7dcc03900863cd2345cfff1e420a6c7e646858d1615943424b8d9f722e321b9d18d15b60dcc56b518d86fe0de45ee4ddf837e265240dc61910352c7658b834287a70f4c2888dde87ff1ac41ff4af1a88e2c721ffc62d07fd171628d85c495972bc45654c49828631222c1c58316a1460e0d18e5e963f186430b8b1e87ff0ffc428435986b20ecc105491797422e2c48b8b9aa2e71dcc3b38c90838b073c0e2820aa2a736ac85551518dea13ca871c1cb0386082a1bdc09906f602645b5837d156d3de66c184d0965f0d0ca78894e962f042c7bc486f90de04da4aecb1712ba12ac59750cd97fe2dcc18d8c1c9ff31d643a686da9f972db48718b78943f43344be4267a40a099c7e584311ff10dee1c2837a943b287450f843b088241ba1ffc27b07fd423684682eaa2770a8448c5053942a109a5a4cb6f07522de2552d04d0936414a275c4eb1691043e087810b154a0cfa7f6ca15085924a67f68fe31252450a7f6d13b087a10fc7f6513ba2c23fa62208fe8963b32a41e740c1963a0302899c9c9063a4c92866d0cd06360c445d650238ef21b6a779cb6f0ffa2de24e3cef3138e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44748d584852379379e8a09149093a450a233c06f08ce377e26583a488cf01bc3be86070c1e17c417287310e5a1c6c1e682b704ba0cbc12184cb1d6209bc1af8b2301a601f42338ea11eb5359e803849f206d01be16f806e9a4f359c8dc4d159f360384a184b59980a0c7c6194a85a14e45141538f6a8d2302a4058802e8b070d5ca65406f85d201ba26fd4d92aba040c0828cb88573440c34b41cf8c122bcc2e58aca8377528c5ac858282df2b1c1df8ba882430bc460040cb926a3002037c2e50572073c0b780cb02422a1402683d11cda378468384631d2e06ec1e083531b9e33640a788930a5a3f3426f81151a2a01ba0ddc4631cda378468380d90be20dc41e794871f9a25744e384751bbe053c0dd83b51326495450182b706b6349a0ddc44b19860eec36e81bb180a2214287869120763b5479d4ddf9bde4d844c98751077535d648c8d67a3423b547c64a85809a0f446f08d0706e2118c54283531b9e33640a788930a5a3ef447684df89be123450184d0950b521c7508fbc8243073c0b780cb02424e2c0638e6d1bc2341c02683d118a2266406c8371099e131c74b878b1ace0f0466c84f91aea499468a8acd056e2a146f34d75822a1dc46138a1e9acf0f3ca438e1d092204544ae83b5184e2d12090c04d07a2314407a938b018a39b46f08d07030625340ae8d8902420f0429b8c1282430dc41e781ad1f7a3fbc70184ad0242429a065c371039e05bc0c093d707820d4c6e780cb044a39b46f08d0712b617c47288e97029e4d3c6b382b70d3625943c5835f0ec21b747de80991aea30dc28d8ee09aeb39cc6058d7515b5359e0c083a5073a0a04368836e82df0dc439883c3079a4f5c0b792650aeb25747de416f839e183c303873107861c6c39383cd27ae0dc44f3857508c6341c6b3816f056e034c36886ed86be0e820b7c60f06e214d46f7936112ae1d54376847504de0e842628fbd1b4a05bc73988851da1359e1b88fbd172e116c4e345759cda378468384cf03064e2c4cc80c7184e2d142ba926512b9309e15b8391139915d62ba839f23522c9e50b892a93cf40e459347139232450a0e7c2b9039d116e15082ad184d073e0e789e72a79073e6ef82e50e260adc12e832f1f9a23b481c87310a6e359c29684731ca2073c26f93470d3625943c5956906be1d8422d81c48e270b941b88fcd20721cc429b8d6708e639440e79347172e2b343898e589f9b0dc47decbff1ce6306a6efcddf27ae0f340e481bf03aa0b9415b825d065e26542398e51153e0a14ab4820b08b2304a6efd3d7079a07246598dde9ecf26541ae8fde9bbf0b942f88e51153e377c56687e091eb0e441c989248ddb23d43768674924b24942684f398db21e2a782cfbd12323f8a4b6c09f12d9352e1d28b2184de0ada585c45d08e52bee142839305012ace7998f6b1ece226c7b9469b856e0e4c4b246918d2250449c28afa8377112c79c81bb294a2acc58594ed0d352ace5908d4b15652e865d08b9b173a297c5c592db1625377e1408ddf24993276855915f054e3db2628c893271531360458d88983f263409b883b020e0dba54fcae513cd29ae13e8bd500b61172069ca6b0ec1033e06780d2925724ac1cf46a9989a31443548c9c95331d5c60f4681805a1674340428f8982130c1d2406f851e01ba4c6c015131901be77b860915e62b2c2d9805316a601ba542cef70c122bcc54f8aca94d7255c31a47198e3219bca494a41813e29045448a99150a3c145354f5b81322cc453b8baf0f7e30727aacc0517c62ecc5708f0518652dde41d836e96e31bc4a7e4b538b6e167c2ca91c0963f2d4c5568b3f163e293c46947b981322dfc5bd8b7116ee52b43dc4ad19eaa2b447ad4f8b867a261419f8b1708b653c27c1c01f1a7d3df64b492c69ed353fca274f5f897e117c74b92c528de289258cc51d0a362c627add0bf218d2d6e28d851d0a062d6a7aad0d7219e43027a1d1ef237212848f04c2998523e2c24e8f929d7f48c465444fd89fa30626ffcc1b0a2e2cc22c1d4a30b053696287851d166d191e2e4864699ff46e4814843523a933c62e4926296b3140c28e8b588a0b2d7c2828b5898af172480c4b67a37236ac8694b2797fe0ea460d4b1d97360ea45c54b118a1e140c61543f1986629fc59c8c3b07e22fda3f0cb7b16f229645b086190fc12b46253849b21a1039e04f80e6959f1244a7891c4939f0cfca788984918f231c4e74a8196f62de452c8b61123e2c3a532c5e32711043e087834094b730845d78b31183a33fc53b416f97c630945708b370d5205ba1dcc09107720b52514c4350882476a511c1590d7231dc68045e98bd249ba500c09915ba0e0c5fe49f5838a14da345d2951f22110c7914609959e4bbc84584a120e90a5e2378b1314be2e6c5d08bb7170d0a4614884cf05220aec7ee868b08de0a4414b8fdd057618dc304812d025e27d4305825b051646c4a368a5a93eb27d414b860903aa3ff24fac29703a218224eecda5013118266788297052214d44fa84f91fba0aec5b78e69099a2de2301ca23145237fc80742979502277414b82910a6a2804304860315a20aec2274a0185762802345c68b089d280654089dd14020a424eec2bb13b9298602985b323b1277614b860d13ba0a5c6788a810ef611bc986946d2659297658a809f14c1286e588809f14b9) (ReplayFast.packedGroup 6 0x13e47428537078e0f041ce864f101e258c36e85e114e91efe037846b00de0e943c383a30c9e11842f882e505d218341ef83c7077a0fb479884d1144631343df4f3188d614da3dfcfcb0f7e391248bcfe5178e327448b4f1392ae0a12777c4cf0d2934b685f8c04860f34b418343c5878a0794a7c4ee192ae22f2525cc9d293a0a7c15680e11f890a5e29b8a4b052e39f658c90390372290425682f89c973f94a068eee9c8b304c7e082a119fd35b63b085c10de926d64da946c861b2964539830d14cd345609681bc89fb2da427e8c12868b0d1453e46b384ba0cbc13b835d0d6534167f7809899eb4564250916299b7296404f8b1299970a841568f3099471824476819d15e60ab466d4b998c1223b40ce8af3055a29625b4cc29194519be61486dd0be23b845b48b990b56257433788bc985330a460d851b186d30a6287851518412da67708b99138e30a45b4903a94eb3b845cc8945068913f629684fd1a2a29d2651cb9918352396305860511ca3cda53aca6714f629c4a5d8a7497a7140c0ca4b75956e2f4c5ba4c298b2a35b24bcc9791c892b4609a924d17ce20aa0cac19515a1140e28785030a36328a0cacc291e8650b48d0819523950d165398a83068a29c25cccc2117de0d145ff471985262e62184c535061114163a285048677125419d45e18bc21c621dcc5ed07711bfe1ed86fe8aff15fc73e4cc789f2066a4e5c247139519c61ee867098cf1d1c6634c318e8e33d20d5c0f103552e663208f12972b070c618471b8e36332a516c7831a0914163a88e4a87a70f6c516433b82220cea183c30707a614125b2d14320aa226c89542f985f24022248c52f0921077e5b28b99173a2e540ef8b8a97af319c1d48c8e9623182456582a715e528de10d8a3694cb29948f18bd689fb2c4427e8c1aa1db0e448444973a69e48240a68972a1bf09bc77550d38af61ad4a7750d18c5a481a0dec25d065e06f2867c25d056542968528098a18f486c4264fe1a26a3f8421f9130a17f087c53950bb96323f9285bd40316913e6e5bc92e716dd30a66148f9a9e4f3c8c79384a11e5d3f0e80a90291f8650b479450ad84ee0db2852cbad07062b1a845cc0707062b8a835cb17067940de03389d2a0330e4c15b82fd105529ae8fc8a6a9ebf3d7c8af4fe784e2225a7afcf6d215650b48a54b27964e0e7a69fc01718ef34442bd8d3e96a715743c545b796a616dc8638591218526be25d84b918ed05d604f817491eb0e8447a89af09a1338e8a289192159315e1ee833c97770b348074aafa28a415c8b3854922592a061f7878a94b70c545d74069806e01a24cfcae32a8628ea4bfcfa1052644124a2c19d11d91c4e38990aa8c9b29f45418a4d0c9a29c2496c92d067d1efe3df8945155e10c479147bf98260a7c7e0449189221efc34b895c8f7f2d1460944678006246400841b587423de4492416fa77252c2037c16f08da01bc0b783c705ca0ba416f83c9077a119c671838d071e119c2f887bf036a2b323dfcb7f161e2dcc28f87be836b0e3c1c6846706ae02642f881350d2a155c0da897f133e148434a81b90f7e492c86c8c9c836b2a0c53b851b03691efe55b94fb0f7d267e5738c3b16fe3084033831d023e3cca4bfcaa9161e2ce4033831d156506d651d8a4d150629c44e4820f0eca06d23dfc09914b22c3c5bf8b6d0eca08440da44679d8e119a3c4c4a709523eea233c38b0f122df4a6e823507b6026422f8557097e04d41f884671ebe257452d446785da25fc7e08467090a2cc42908c20890b146c28e8b3c88cf29040dc8f5309090fc651d8a6f149a2a0ca838a7682df01bc1ed85f105ca0ba41e483bd07da0f1c0b7838d072a0fc49298de119de1efa1f8c06f02de0e541cc83c7077a0f24172837108ce521c2f880991b4a356c62b83f1063a3272233c06f02de0e541c6839907920f1c1de85f106e2267c525416f80de05bc1749251018e378492983c707da0ef41e482e50be2394423382810f7f2b347e5446787b60e2c4b282b682df01bc233838f02de0f241e383ed05be0ba41728e51153e09fc5668a8088cf05bc03783c9078e0fb416f82e90be22a7c1b880990f7e119c6ad8bbb18ad05be172806f07920f1c1f683bd05be0ba4763838b1ca20adc1cb85f106e22a7c142854302dd35764768d5d15e5267e4cf809898af296453f8c571fcd3fbe7f78b789fcf29347f38a7c9bff2ca455493d1166d36966d28dfea01f18f41814fef96e629645bf94ad0a2206e27f3c2150aa9290652090549fbf0ab41508f4a9fbb2f6c56c93d117e93d6e7ad8fcc88ff11fc2a64f5b81c23d6a7e6cf8d1b563d2a7adcfc3205244ec804416f8a6e296c04c87bf07e225b42879039062e350c0b7496d813229dc5418a6f147604e453e4467813242142338c5716722b8c4b68a7e9e0b005412d47bf81322ecc59b8c330f7e29f2233d0850fc1053e3b786c880df01bc26684671d8e01bc23682e500de053c15b8dde829f053c6ef806e963f0ab41508f4894833cec0708fb4833b2bcc0708602829f097419784671d2e0b7c17482e500de17c47ad8fcd097e117c0a785570aba157c5208eb106be06740ec898d1ecd29061438371026a40e47828b1f14820d5c1e78135198612444768a5a9f9b54f47adc06f04de3ac24bfcd8902b625fa768c3d52571380e1ef839c890b)) (q (ReplayFast.packedGroup 6 0x46ea5e9c391056e0bac4df8965243e17ac08a857b184e48b46378a80973303cc4948c4d18252c4e0fa8a2512b907fe22b808f17a607fa588c6d90da21174501808f173113fe1e484fe959712b45a2498183fa07ec58945b78b6e2c444c08aca9a0b10ec8b64a5b97fe296c60e4cffa4521f363e68c629947328c3894cdb9b0648ca2dac67f0b69328e81c8587200d2afe2878abe98632f5c58e4ba18e4630c24c0c98115e528e651c9280970f46ec5698fa2962704345d0479f8f3e2e1c0c58b1294af31fc52b91f30956425252bca57194612ac79f952b207d328e86e8fa91daa473263fcfa321aa472476a91ec97af48a42e48bd6986330c43b04c759cd639fa637c72926c52da62d38b6898af023c2154bd389da10b25d0ca2529e22f222a2c56f0a892e662768fec971f1bc49ef4a09941242425c4cacb15a52d0e6378b4296d31c8c15c46b3962e1aca3d9c7b302452d968ba8a291fe50a367e98ad305192c365538ac916190a367e9828d214d2c7e2dc8b1995f247042cb91be95f3163c2c891c295ef45947d3829322112bbe5bd8b7f0bfa3f2a4dec9bd17c92b4e8c980391be52b0e48c8d752371156e2ad8a808d67467ca7886b29557139472f4a29945210ec8d64a9f80de0baa54bd0c712012a368058fb7206215247f947978b3a1e5a544ca75201640bc21e902894eb29d48df843f23d929d6221844123711e86a2387a092c73f7c4b14a65977230ec18a8c0a94af16542c8858f21b92956603933f186529465d98f5d181d292e4a48b88948b0f6c6f0925319dd28b65bc8ac9161d26fe5cf89bf1f61285e4438e6c8e2318e496b46df8e221b7a4aac71112aa085c54649fda28e246485749b5841e29124d5c77b1fa21cca4bfd1611fd2450a186c9b5061925b6024825a92ab1c4436f8af68f87207c3e14945a24201dc8064939963e4fca497c97f055a0a547ac454f9f22153c7c44913887a10cc84048e59d5a3c7a456cf911f1210ec79144018802429c2ca91448fc309bc9f246f79d1631d236fc21f14ad1ace62b89aa8ce3129c24d915c8cdf0f6c701460da4aa23b206bc08101ad182e54483a9152d0d161a291488c0b2d948b145e19d563f32281cf1d05363f221a2d04d225224bc853433b9852391217cc0570c1a19c20cac3f507ee467207fc8ad1555015e07f82e5057a0be436b80ff05ca178407f82f90a6a23941b8878108c2132c302860b145a133c26289390c6e0b942db86bd050e0ba416f864f056e09741978761068a065409a8f7d131a06fc6c484f11f821ffc12787f10f26158402b8cff0a0624620cacc291f7a19bc0ca86f706764b121a2ce8506890be617c867181fe0b942f0c06f057913f68d983ce85f303fc17282bd05f2131c23080ff05ca0be415b864f0ca2097419784cd07220e5434a837105d20b7c2f885350302060c0bd804d068a17841e094cd0dbe4714532827109f9178612e832f0d2a0f3c33891c512ba2b4a1a2c64f0ca2097419782e90be214d427c948707820d142f089691dc10d165b4894506890be607f82e5056e0974327865108d61a54174853509a21acc1d083c7026a521c561896d1b4a40e40dc82f9148119c637e81a912ae19c2393c53b0a7e150463f42f985f212b47ad429795f2083207fc9130e4e03fc172829712a613345bc94030fc1244e07f82e512a617c41e383c912a91f863fe8b6e8e4f244c39383c701fe0b9414b82df0be2254c26587e0922717c407f82e512a61c9c1e3829705be1f8485e80ff05d2155ca018fe08fc311cc9a382050fc11c9e07f82970a6a244c39686070c1e1c9c4fe83c9217a1cb407f82e5026a500c802491381fe0a5c17289531496285c35e82e905be244a525c29701fe0b944a98a4b217a0f3c07f82e905be29442ab845f097e387471c826694a342f485b4a4b81fe0b944a98a178be22552489c4cb1742521c11b8a9f163208147af4297852e03fc302860d0c16285c4898e190cca19a45c790d312ef09fc14842978a6a03fc3058605052e0f1c1e082e512a6239452584cd044619443278f2507be25dc6cb4a4b88d60a5c1e3853501fe2394172895307823c94511cf0309a10a5e07f8297099e183426682e905ca254c34a85371a09285e306869492ab0ef49588fca852f183407f829712aa09741484955865e003214bc53501fe239423582e512a636ec30683bd08d617c47e540ff80de0a5c48b8eef01fd0a5e07f81810a6a182c3028917052e0f1c07f84cf073e285c32883df0c9e1d8426683c106e20ba42638955299a3ef48e28b9892ab17846518fbc922f1834037429780de03fc7778296876b4a8c1e7429781fe133c327865101fe1334302860b05be0b9429a8297079e0e7c50b8b2312aa495c37b83b52522060448b49639d4a3e8248bc533122e48b44ae429781fe060407f83bd099a0ba417285f1290e0a5c6148a4b0c991efea078ae08dbb294428a8a5488b70f1c1d240ff94460f1c1ce83df07821b7403787bf099618143c086bd0c1a0dc417482e50be2193c230800d12c6131422d8117131a06fc7be842b09e22f4c5778e7318b6321c63d80ff1921116e30685351f7a271c81c845b0cdd288e36e806f0f7e132c30682e905ca203c09a8a231d42271c22d8e7d14b1288e35e8fe51f86336c5258a768dbb01bc3df84cb0f0218341b882e90be2) (q (ReplayFast.packedGroup 6 0x6ec1468c9d1fbe551c2f0428d851a328a15cc39f0b0e024c1b882b90ae2531493787611b1e0d7c0dd8acd0676328a247c17b066e32e40c382dd01de024c12c80cb08de01bc00084cf099a08ac06c85a9091e14d418192070eaa1d446eb862d0a1a0e7c1e484910a6e30a463f8c9d08663f7c8ea450d8a6a0d5c13c8e670ce9123e0c384630302131c26784cd04560574237848f07920fbc24885371302257461485e122a5123e1b8839f091e2b341ab8099143e3ef45578de50b92295219bc2590196118c237806f030200041158ae523ee01341758c51243e0cdc1f98cb503350cde1158ae501e6031417585eb1bc205ec0c084c7099a0e341e483bd07de26fc19b8089238a045212cc0cb02f6000412c80931972061c1618491899a28b2247cb0d16910cee7668aa6858724e4542425988c611bc037818106e2133c266822b15ca03cc8fb804d05d60314628921f0bd611bc0d583c90a6e0cdc19d87b88357287c5428b968197131c065849504560b8c07980c508de118c5728de100de13341618017198a052e29b872907862cba065c22b05c603cc062846f08c62b940658de100de131c26682590356005c018848f08de01bc1158ae503020dc400084c7099e13341cf834701db08ac0798de102ba11bc1f993190af2160473792c501da23b46188aae81db11bc06c8b4515e63bdc076814a835711bc231822b05c62b94065806f04b203cc0c08001099a096c2b8931909220f240d5449188de0fce20180c11596287212cc22b05c603cc062846f08c62b940658de100de131c26682c3002e09641f9848f87920fbc29b8cc5033631145e443f3845603cc6f08ae50482060400084c7099e133423783f31cb215e42bd9319258a063c24843f388de06041b884c7099e13345938581258a0b665cb8d5d168a2f5c8a242c388de08ac1718ae501e60004266825b0ae24c640d583c90467287c06041ab8a6e066a02fcb810d950006115823300be023400080a701de258426c40cb899e2da4777400180be02349c580c52746484c6f082bd08c613340008cbf05ca3312000c05f011a08cc62880f52716031405a93a32622484c6f0822b15ca0aec2318287099e13340ae80d9082a313490f9319131217542bc84f90a6e4a644b28701068e032c2dc81ab1b6608fc5f680011e3a11047b8400187ea00e400087ad0f4a2154202814b28924b0c2d8856d0cf211e48ae41ab82ba11bc06c81ab07e60b0c79584411f4d0b0e16184410c823c847978f270d86324a161cf851e5a37547d4803f0d861a020d5c5b9007200043d187ad10aa10140a581ab13f2110465741ab80aa20743c7803907ea27fc64f8d5725da21cc43684491d7a444466a91228297281422091c709424732065cb190296000406587a31b664504286914882973dec7c98e531f1d032e00087a30f4e22fc06583f700aa06ac30086412016052c88f41ab80aa0fdc8069121029700cc75e40cba34652348d2405f846608ac2318287098e13340ae846f01b206040bd806f00be0bb406487cb02962b944cc88870346460c086852f037606ac65180cb051b37e44608ac30fee1fccaa387ab1032000419286411f4506ae15882d90605032e69390c080bf05ec11980cb091e221c02f82b101de11bc03781810456118c14384c7099e133406c828d0356257c29781bb24f60f0c6fc869512ba2b0a146c17b019632e41c8846f00de08cc247888700be0ac45df804f01de02b4053839503020a1c26384cf0456057406c81a9079e16dc161828d194610f47b892e5215d0a362708cb511da0a32161c4cf098e06041ca839108de01bc065817b197208cc2478887009e017c15881a9079e16dc378870105ba2efc05680a7050e036403e8ba10cbe13a42708df9118254ac48c87f313e2271c52b88bf0585197e0ae846f01b2197c5798a5a8cbf4b945c445b7850e03642db8f6b248a429a2dbc6f1050e057423780d900fa2e8452d85b709d213842a792451bf1123e0bd80cb197203bc056846f00de0e440c082330456118c26784cd003e197c08691830a5e06ec14380d905c60adc6fc8285158615144ae40cb830208cc0658c5104cb095402640cb9bc24e2c237806f072205ec0c0822b08c6133406580c11732491c29b84dd0e520f0c7c581148197032c237822b099a133c231818102f601bc6f0938b018a031c5e982b104ae0e44119807d08de01bc0c084c7099e13340ae80d904ca4c6492385790b0234e435d85b91ada2a0439483c327f6123c5468719252a3ca238cc03915162b4c3c49015193e40aa247c43f08823e8c5048a87170d099650e819b008614bc65a818f091e24b42dc8403095a15244c788e516ca236c7ba40cb899e03640ae82870456118c0c0846f00de03d4266817b1bc24e2c06280c717a60ac4529807d04ae0e4411984c705ae032c98c92470baa15e42c08d390d7635b454087290786309c9fd868b00021e8c1328fd9151a3f3c38c900c84cb00cc53a844315f246944a290fd20ee45c48e183f704c9032e6f0846f00de0e441ca818106e20a1c26384cd02ba03644568a1d0336331c000852f196a1e8c3d3818f091e24b4201881d103211d43ec8e73064e4e6c450888901963fc468291708197032c6e54a539ed6409c7f180c1227a0004529921f07ee34dc3d14c279f1a468480491b91c5e) (ReplayFast.packedGroup 6 0x2284444944f11c6107c3518dd31dfa0bc42a3855100ca164471e80fd0f9115f60338385293d0c661bf83188aeb0c6c1bf83ea89ab0864351838309a915b60888a448ab7234c42387bd10ee3adc074450d878e0cda115c3db28761a54115402b803200ac09b4509960242f227fcedd11b234ca168c2eb05a20f3a125c03d0496028a26cc46f14b112ee3b0835b1309124601b944a891f11bc17c41b38422027c0d94467932a24821f9c9fd1746451a052ce2315ed0166052805887a701b495f8d2080b30f4c057805904564e940ea86d90da204540cd43d380b20cde00081348187030c5708219180908ae237806f066e0164000846f026a263466683cd078e4e941a983c108da2a0411582b112122492115c2b705d608ac4c3876106be273219bc05905b300046bc42718ece50d2104c50919162d3a0e7cb411685030e10d822115b5016602c80a588de01ba02cc0a5071608c402c82b70186378492980f3132a08ac1f789cc818702bc0778093014a0f241c58231284e016415b825d077a41ac2d481cf08da000404c8dff1fba062c231800108de02647258dff1fba356c55c8c0f17662b846198c3717c6150430b80c3041e3b420e7c2dd048609c408893611122221c3aa89e4814b11b405241118ea227da052c0a505ba029c05680af08c603c40778059056e090c1b885a902220e4c36886d9098a073c13893611122221c3a888aa839f11bc35981cf079e13f47258cc304122b3c4ae8336839f073c03886f129fa15d20e7c46f01b228847de857d1056260402781ce8223016415b824300020e84ab482751972221c0888ddc85732cdc08f8ae0814b016405282eb1cda378415b846f044a373c66c83cd06a60f04062822b011253ac2bc89650d360d7c2ad8760814b01642d482eb056e090c05282b904e60b3c16582fd13be0f3a15cc2eb08de0ae416c433788de296a16cc2eb14da0bac1e794b114621c6c50140a580b20bac15b846f014a0ae623185e6814b016415b800107420d7c59082eb057216a412183c305a60edc05242b9879e52c4510819a84cb155c81c42598c823e8202cc2e300b106ae25d8a24814b00042378a0307422d4c591405988de01bc05283c71bc202941128ae519b2373c15882410782095c12a82d7079a224c0d5839300b107d63e68c8c80b303d41b886d10db237847368225129a33642ab8dcf098a14b408a87271ada184c0608de119b213e4237805917a2485c67f91731ce6153462f8c4118aa534c44e40599bc2336427c800108de287420180cb095a00d45328b190cf606d42fe8f551d22251487e91a50dc201620dad4c3186506ae15880010aae23d208aca1526310296237806f04ae118c6f082b104820a1c1b882d71bde029435e943b098a1b4436c811503561e84829819a83570ac41208495159e330c6b686e91dc90456231846d1bde13e42978d6d1f7a06ac2dc8114835711b429784f91bde118c58c8115822a11bc06c84dd24e216ac3018ef715e6182401993f08297396c2e74115800211bc50e80c1110a39a43ec40a585620b5c6f7846f00de0954231846d1cda3784120800109a2029411883c9071649441f783bd0a6e3e2c4498115091a491c0cd40a58002134415882d71bde11bc0378925074206d447a835b1a0212341e186fd02962a043b0807d1251000600080af1a0e0292076cc1d0bfa3082052c4cf0572029400080af274502960c080a501de00040bd90e2814b03b423680a508de00046e7826501920dc41e0806f078e0baca5883f3035503b6237800108da378466c82591b9e029417280c9018e031423183c701da24840fa40ed814a00041e3839f08de11b46f08cd904b2373c17280c9018a118c076835b03eb2f0c11940ed814a00041e3839f068e11bc2368de119b209646e7826505ca0324263837112561d540fa801700622f24076846f05b107d600083c71b9e0324237825b0ae24c6411940a583ea000455a80a505730004096812f000211bc05788bb18a107d6236846303e909966f08cb519b107d60bd818107220e54000846f015e0f0403783531b9e22ec6f08cd9196a0f342ad89cf03ea0454132889283eb14b423784dd03ea0262115c0c51d3d07d6060840314b619fc532400180020cbc12e84cd01b207d411582bb1a0e024c7b282e3065e3acc00884671c862afc675428d85c605820fac00100060cbc12e84cf045607d415d828d015a3d941ef83db04c2113c5b9921318e90a366838000845700041ef83db099e0e7c197825d040e55b49c540cb9d9222b2000c463099a0a341e483bd0a6e0ae417180ad014e024c06584cf07921a5400084c7099a08ac077895307a61e7c26c858916250ae60658463051a0f2426683bd000211bc9288de1018a267415c895315dd0ae629b82e50096484c662428d851a032c07780ad014e08ac4b0853509b10a36146822b15ca00042378a1f17310a3614684cd0a5e14dc39883c30e5208ac57280cb098e13341758de101e639b490f8089133a3df40c7428d81960004266822b05ca378407980c5133a4a142b8842b197e066a12cc7291501082664e8ca2834718241568af28197032c231846f00de05ec0c08001098e133c266822b02ba036412c8337015a03bc65c82dd030e123c1048eef09fe32d42c387230e2e0e7c15c82ed0606481c13c8dd70346)))) (q (q (ReplayFast.packedGroup 6 0x196407d823f095a010c1fa80bd075e176c3f68051058216b430e405180a201e43c640bd8d4a0f5c0a180fb047e010c1fa8837107220d441488e303da22c48fa9329017a16b431c85d705e618821abc03b006a010c7914355828a3122160cd9911d24ca2014c02923622f1a136c7970059094e6838058847301541e941fd89ba1024394413387ee2502094d2030196059c50e412588de0cf4a8a89cf0216253208dc18b1292110c9f141058582002c136410386ae54da07cc6690e5e1a6207bc59b1b3e220203fc105086610ec018900a80d31b543c5403180d202b40828433136a075c16e911f00fe01a401887590b36094c3f988bf0fde215c4ed406980d21d642cd810508663e3c01b82530fe622fc3fb87ab0fde215c4da855701ee3e3c01b824901b20b0c0368055234503de059807506a901a63ac859b020a10cc7c7803704a6040c4da843703a641d48a291c11f1e00dc3fb87c7024a06b414f87f70f561fbc01b91c11d3a3a6411c85570236418c3ee800b01ee03e425780691106038c06f879a82371e3c1fc815d02ce046c8bf86d709a212c48d180550f1a106c2064125835a04a409280fd01f6059c8da916f22fe07f44074103936a075c08284330eb226d40819075026619dc001824913ca22ec1618b7293cb0414219810320ea1d644da8d7f0fde02cc03a87f3117e215c2cd89db8aae0d562ec85370a5e1c042698601084218dc1aa41338b361764977855703ae14dc297870109a635fc3f787f310ae22fc3008637026611cc059844d00ea1082099cf8f0006092407880ef0586043429a804e820704142198003136a074c08181d3000605e409949b5820a10cc21b91b88eb3041421990c3020a10cc21d82e3201507f62948a48820b041480e85f1145104168d6843d23aa07f42ab810521060b8c86585751ea647722bac72f0a6d07f68d6843d03ae4752082ced7008e074c0fe813302070414081927c83fb074c0238ed702f107be0fe81ee88cf08642ba41a187ba0682103c75908cd0456103811493331df44cc49558b262be20d2c1a51f3d1b7e4aa854b0dbd1d4e10a89b48a0b1d4c282419587f206524ecc2830af6090c2b790d104f91a6e34d82bc939b406415e49bf87be3d9a1ffc3df07fd24c63aa8c66805700ac60f44eb92622f220f7c1ef09d51f461be87d089bf080c26f405788da015a463c8c72601269600d8070912b1dcc44a49998de25552017cc23005d263e0f2820c930b0be4329492f878e0f24a2d848f29ee50847308985159a0b8c23585371252392c4974985899a516c26c83c9077a0f1c4ec498183aa14da109c20f0422084c51e497d9a960e824b9c00100b20e72184c0c9061118d615b83a48bbf177c31a49618192224233ccf17139502fe10f80bf0cf125467cb82ea892f523c26e8581248e125c655810c927f41e44a89099087a424c2ab8f4120fe425c4a8909920f224fc82d895f8072190464f8e571289254684b82e520820be406c8f411daa41fa49fcf41091e426482d893f1f76425c717907e927f24fc1719040927f425c49f8f40928b164c15692271aad24fe31b87cb20fd24e61538055006e1244127952b285a1f2c10b87ef0eda35bc98f47258bc613746698409004a125c4ba85730e4a19446f4479180aa1e44a3a492da96e357c22e874f275524963c29322832f065c541492197560c4c53849138cce06aa217c751195210ba33ac43d22a912f63a3874f0eaa1b82101c1d10406133409a42038406000c48982e9097a00042388e350866389225ece851225080e101891307b60f84197825d12120b8c4908ad50eb219d40e993d7097a3fe42684921800235a4102491383a219d43a9875d0e9a1d641ed82e9134924263ae874d11ff123c32947db83a211a233ac2e307c20f6c47f82d90fb619d410294811c2119d647f87530e9a0f8433a47db8fb623fc1ef83db099e113a3edc8ff07be0f6c1b988ff0cde39d46d0832f199e38443ed800291ff5204867832e919f302c1e68b2c85fb0b3417e8755160e095446748f596ee0dbc0568e6c91cb0c34237897c91b730cc2378a7c86ef02645f48377181523668738fc90882438217fc2ff05d5190e3218f47217242d4724909c8c87190c48c8f7b1c8643aa469c00100b20e9245dc059057922b6a7d8b0e91571cbc81147d3878e2c3a0c6c30d169105fe0a2820f0a0e063408f87d282f300040bf817923a12156256898e809f0364443804f2a5520f62cf80370546093a3edc5b304d21fc43c987ef242a168414494af1b92390a3ecc05525d51f3616e92068f97165415389508f93165449f8d3c8f731654153805509211e9635890228f47000417c479f891e01ba3c4c00108de2f12394cfed004a25d238cd1651ee22a5c8a646e18ec211dc9de883c8d9711cc47f842a8d672b7c04c838317fd1a061b982668cf719a44b993568cf303a449189548cbb30145f58d2d18061974600467587be520470282908ce315142d389da8cbf49ac4899073086e41ba010c3a100420e92309c1ab041517866f3867119e9040e0818cb88bab27ac39945b98b3e522412745b78f0e4c321b0c1a919860d8410545918ae615bc7c18d108b13005405891910859161e92a944727f506360c693528a8f09741978243210d105e20b936a85e307a43ed421b828a15f43b4821b0aaa) (q (ReplayFast.packedGroup 6 0x135e23680c9274a252460d8fe504e2013c000831b09ae14ac55644d784e2013c1bf84d684e309c45b9494988de30721a4c34915bd09667d182591ed921be1d086d709b109c65d7835304e10d261ba8be084e309c45d78349117613fc40782bc869309c45d78349056221bc48282d726c121be1388baf009e0f8c27f82e30192095c44886690cca15de6f08c6c86930d24138c001009e0f8c3598baf08da15dc12e826f1ce609c457f4577804e013c5d783e300024b44257875510de0e842bb8b2090df2ebc064830305ae03249688b07060515de12b825500b2501c5bb4271989615dc647410d8c261bc441a404f975e2ffc118800115be11bc01380c907f20434a1d926d01e60b8c04983bd07920f1c17482dd1bde276400f804f264a2cc46108bef01da09c22dcc7672865013e2658fe50a6e41548488f3b2076166c14f804e87f30004437804701e504365ff80c90462009c079810d05ba290a086c231019203cc1e4800104560e8c1fc8887021a11b46ee41fd8d8616e20d3c93f0d86415a0b1c16302ce069a001c00303f9125e0018496824b000c09249138006244a25ec00309791c9600187249283000ca14486f800621ba45dc0031175234e00188d282f3000c0bc4671800619c2370c0030dc11b2e00186ca86c3000c1b040598006016225dc00309750d6600183589273000c58841ab800606aa498c00320d5245e0018e589213000c4d740d38006034a483c00313e913ae00184ea91cf000c54c469b80061a6a460c003235122c60018bc8914f000c7f6489b80062c5a0e2c0030389220e00190f69103000c512487f80062cba42fc00321c5214600188a69073000c50a483780062f0a41ac00320a51be600186f8801b000c00648278006288240ec00317b11fde00189308fdb000c4ac47e9800632e23eec00313f51f660018b848f8b000c50547b3800633ba3d8c00313bd1ea6001899488ef000c23b47a78006260a3cbc00312f51e3600189748ec3000c4b8475d800625ba3a6c003129d1ca6001896a8e0b000c4b447038006259a36ac00312c91a4e001894c8cdf000c4ad410d8006043231cc003120d1886001922a8c3b000c428461380061d82105c0030415175e0018a268b770c7c3fe45958006184a2c8c519042a500493a936884d312a4134456380062cbc0128d0a829740d482790571e66052c49c455b843a0c7c30b80bb0ab61b9a2a7c62d26c115265e588da882300540128410895f0054257450388de0be401145018006280a27fc68f0d1a258226cc00312e50bf69e4826f05fa4b42257c0251775106e16b934688233f9c47343f984f20b746f743e1899602621efc2d712a50f7623782f928a10f6e001912487a7255c15d43af8fd2217c208434985761b5c0b0429ba8be3cf214ac4c709290a4e000830d125e4212052cacd05360b6c14982e508820292149c29b052a0ab414990fa852b0a6c7c782951ead0b6e16d829b159a0d2414a82e31e350d2656682e31e550b6e14d8acd05c64aaa14dcacd05360b6c1718fea85b70a6c16d8acd254a0b945c1429b85b62b3414d834905c63f221a4c2db159a4a9414d82e50882439a197c66719610b6e19782db1ee10cbe1728acc85b73dbc566832f00920b6c281432f959a0cbc1718f1c865f2b34143825b0b4a3dc416dc4411ed50ad60c08dec853319a4349828d90c630f2144c2b10b22096a028c96d0ade15c40288280814302840744269894e24fa131cc690bfa3192129d03f206a190481e42139ee245948b4915b0a0241620b0c00300b20aea0a5c59b0b2a4592082c3170172248a07fc6291c6d028e2b088b90ff22304a0d854e80a7000c39589788023084c52780fe80070cbc082814b0006384414c80531a2e0b8c008405382960584129400382960414001832f07be0f6c05180d900020e843378cc90d7a0a1c02940a381460be40a58f630005052e0a580a38126028a0a5cd0707c20f740a594b1065e000c12e8263056e0b6c27f42638eba1d341f083db130a0812130c2f905d5052e130814b12122a7a130c32f04ba0f841ed82bb0522341c102414b85ca1d743a686530295094e0498d0705f2000c1ee83e1104e13fa0b0c00305c60b947b1414b9a0e0f841ed953c820b000c082814b02c2098421f8ef882c3052c08280931c621d743a683e107b605846e082e50ca6098c65982532a79098e1ef83e107b639d47fc8203aa7a000495741618006052c0828e31065e09741f083db04920a2421f8ef9194a0ad4472414b865e000c7188e9b1b820a24082809304ba0f741f083db02963c3c47282b502c20f3c48b8f0882c3024c65a89b682970cbc0018e311d36370413487f70f8e0a246c28105007e024c12e83dd07c20f6c25688e51e120ad416f89171c0e0f3c17781ad13d2158a082cd450147080c1464011865e16cc001887f014600440b0804504a2080c3f78d511a3648541a4810482474abc000954e80a7014c01c85930b66052a051c26304060582035d463002e48fa007ceef0749002e007806b0012002c3d980a2801f1ea43d387c50f62003c09142f39aaa1f62160c0e1014509b626c8a6280a34d1c93740358b2e196401a826d10aa29a43828703109a014442741ed9f2611047978af319f610cc24b8f98817b01542dd82931d19014644d8549041e20746e8818b1b96) (ReplayFast.packedGroup 6 0x340de8e828497256466b41bd9d3a4ce442d8867037a3a243c788b30b62335c0fe93731d4507f601685e3091e3b1c4a782f9085600041e68f16837b4d6421d8df705be3a8a021d33912b233ca006cd290086340c0168d2f196e00e44ac88610f5a00340ae81811d72348c14382a3263a3422006cd47005a00346a6843d1a8234bc65b895910ba21f42ab85990086340c0de8d3b03fa134468088051a3a04063308101091107f6016853f0d7a1b5c4998d22801b00b40fe800d1d8d07f6396802c8087351c0218d411a5e34a42548176808734a402184a31a7606f62ab802d0cce05f46a684331a6a486426e8683004a14b425c8721114d05f62ab86670e563b1c65d8e2b0c9e11da021c043196d05de4b38d30808734bc69489590f1e21346988d46807b02cc0bb817d0e5100b6125803d0b36010c01682f303fa0a7c6948ea31d2a12ac24e8d6b1d1e0b8c6d381bd0fde20f44128e5c837b1e3c0de84371d1106f60848469037a3a0c1548dda853f07f417980430496166c253895b1a820b8c6de829f0fde1e3c4ac8eba853f20f44128e7083fb00b4021803d055607f416c829f087a1f6c2188ede853f010c15581fd005a0b6401e829f1e010b6602182ab05e6166c1d3803d1b0210f46c542ab805a010c125803d0b3614f429d8d291d463a5438384371d12021c16c87ef1132148c0d68469016635ac02482aa85b31e3c17989591d050a7e21987db1da500b6021829f0086104c016824b1a520b646b5402d8002092c2cd8421005a129c250895b1a823b9c098c04703a204c2016c0390b3610f475d8959247200b2210c03d1b1600f41258d4d008e03bc00084211de24e940984421a72e166a209c0430b360bcc1d382f30826059c000846f007a3a8c70d8e9d0c822b8a209c2f308de010c01e859b08263a8c74a8e5d0956016470d8e9d0c820ab45ce44138b360e9e1d38413087a3aea209c03d1d890e9e4ac923910a90bce021829f807a03dc66b41fd849600f46a6843d1a8103de676843d19ed010e07b81d7008603dc0e98d6b0aae166c01e8ea30b2e14f40fe804919ae369c29b8701053e1fbc3f98879117e121c74784971d12176470d86010c823a7214fc0430b3626b414f8e1a855735fc6d341fd808603dc0e98d6b0b3600f475185410a7a07f474485d9055601d421088690ff235fc1718da68557155c29b852f008603dc0e98d6b0b3614ec05980f101de0f2470d81f5094a3a3c27085950916118c39341f588de09c417681f483fb010c07b81d31ad6155c2cd85410a76021c24b80b31d1e118c2528c7a808703dc02181d3808e074c0bc84de808703dc2cd804325060bcc2cd80432506155c1d381fd092e35f20fec4ad10aa0aac0fe884c874f166c021803d075a12b41d341fd8f1e07f21d6cd8b086635da1d3c03d0b3625a40188f0a85e7155c01e859b1ae23ad476284ad055610cc75740438072010c65e40f7849634a407b8d030496010c2cd84ad1a5e25a46a342ab8a7a14ec26e8c8681ef092c01e8d4d0556342407b8d3b0aae0bcc2198d3485e7137477140f7808a092c01e8d4d0b36128407b42ab8496166c1558d3b09424d0c4b5887a81ef03dc9a142ab8212196a154c5410a7e104a14ec43b08823a22126c6c12835092e01e824b1d463a0c74e8cd71c5e386a125c24b0b36167401f803d0a7e11047628cf712d228cc25684a71cf6362c6528f00849700f42208f0a83fb256467341e78b3a00b495e884f0ad2216201ec2e5007a1e7c0fe896503ce368c89d8e7683cf00f414e8965086a10fc17281fd0b36079c77d8ed91b86167c3f7887926861c9477641e7807a0a744b282df05ca07f42f8859b05561b0c1258dad05561b0c125843f007e1cf40f387370b3e09343eb87ef0fea15ac00388c50d0a1c3c4778833075a4adc6fe403d853a1e7c0fe89650b363a7472e86c305ca0b7c6d38df7007a167c12687d70fde15ac32b8e41000e4adc74783a724c90a76174879f1a4634a44b2859b1a8e0aac3618d2f0497410c99c41fd8f3e25942cd82e90552092c6948e5d09f217c439e873705ca0b7c6d38df7007a0a742cf87ef10ae4d6474484450e4a201c74788f71d3a195c38781fc84970ba42cd8965055234a474a84ab093a35ac74781090a3a10e474482f300de39741728da7053a0b7c6fb80770496038466b459f8b3e0a746a442a9894e1cc46a084a709423b9c4ad8109086a3b4c15482f38c9e194427542a99d7601bc7388ced0552038417989588e6312843988d3b0e4a34d416f8d1326b221944b5c81f1a5e256465b4731894212b4398843512de1c944b58d7c92df1cc46bb896b83aa521a4b2c96505f125a60168967a4724ce24b2c9650b350a961528cc1055e370a152c2a5054633ca4b2c46f05ca366c0378e1b1c26254c71986c31b2238824adc4a7095a36022cdccfd1d963c442cd93511b99166e2cd82e51e29166e2cd8dcd12b60b8c6a9495b88823aa22cdc59b1c7525662a0853f2615166e7548cfd0b36103476546bf853e093a206c0450a8214fc14f8055049e1afc206494f88c60be24a6c373069642f23acc759259d18f67d290d70f72472a295c21d21350b3629a863d059a14aa4a4c1d705d51e163c286528a570524105437f85da09c20a9c153110d09c6236846f18363074138804f00022b7c1bf831b0751))) (q (ReplayFast.packedGroup 6 0x149e74227800a1f920fec0050f35078600287e2839b00143a141c7800a22ba0d7c7230e2e184a0bed059095245820bbc2bd056e1f143764041808236d48534041808a01048264147a09a414421990588263272c584410984464b540ec41078ef21752080c52b18c503e618088c081ef0dc42279089157503d693288ec819f359c552900680a70f3409a4043872e0af2016c64121210036002814707ae228444e88890f3624dc49a4005800a3a0c07b80051b5a3b04067800d01f200b46b8804703a6060475d82b50086126c75a402d81f2001476080cf005a014c75a80f51d76203c396843d1d8903d6002802d0cce03e436b800d197603d207cc0051d82033c006802d01f23aec0e98d7100a63ad40be80f5892e03d207cc0051cc63b0406780f71b5a03e46b884a91ae503e607c81091c5a003207cc0051d82033c07b8dad054e3ad424d891881eb3abc2198ec4819f001466e405389464cd448040438b2600e4202884d10f2003429e853f227638a424180f51de9001600280431d1e38a40298db70b4210346734053800a010c71480531de2339c4ac878f116654b4776405385ce0032021c04319ae2564430879d10b6219c0298ea30f1e22cc70d952d1d39014e0168667001a386c1708df7017a4d646ed8e890486525c2f1936f09ce07f44ab4043819e014c0168667001a1a5c36b8e77008633cc43080390f5a03e475c849902ba04c46c340f9801a0a1c4b682a4819f014c01686670b2616c499c878f11661a5c06786bd0dae173c1528da328fa334207bc2e30019033e006802d0d2e25b435e82870b9d014e029802d0b4600347858031087a125c77d4053805a169c2d185710cce003499c878f109a033c6e3879501ee3b7c043926124de014c2748459095216546c580f1038e4e0a07bc00d005a10c46568f00819f00b40068433087a014c6568ed280a74ce443087f9005a169c2d1800d092e36f4a0d80f6800b001406780531ad5033e067933110f6207c002824a819f0014006802d00a635ac24f8cad1d29014e0028475001a074c029810110f6207c1254053822e00b429e853f0a7639044028107275a34040299447099a325a029c00d1dea35aa002c0050936128c23a805301f20402029c00d02ee256443087f9035e033c6b28d81048e014c024941b1ab1014e2ab800d0a8214ec0298d01044e07840e682c1188d078601686770a7a078439b853b189e131c2628b03147e3282113c55712b21e3c2d888b3005a14dc3958d8b1b2a35820e6c423039a24b447380871059014e2ab800d005a14f429f853b0e4e325c230846300a632646c583ad0bfa021c64d8cf90165033e006802d0a8214f429f804703a639341238805020e4eb41138d01288e033c63e41af801a361c0e98efa82ef003465e81d319d90016002884d0f1e010a002c53d0a7e03e42418481000a159420240f990f6207c021400d8556155c00681af087e03e46c0829d035e3bec0bb8eba853b06bc01682d90952128c77386671d763bec14e93390b4621843d68ced1322235473842d981f206bc006843f1b010aae16c82ab0aea00b2179c4b90c250b6616c800108c60aac07c81af001a150429d8b4d15fa4dd421f811f1b010b6617c829c85570b6414e894f05550b66155894f055603e40d7800d005a14f429f853b08c60bcc64b844105b2362c22b852d0e2a1c84643861309724eea179c2ab08c60b6429482ab08c213e400681af09ba110407c81af005a19dc3a0873d0e6e14ec6c58ec5277605dc6468c910c8a232438442ab81f206bc00685410a7a14ec64082f308820e9c26e852918f60aac9dd8d8a85570aac01643a78a8214ec29e8c81033e03e414e8cd9091e11ca179c1af001a00b421a8441074e3b7c247805281f306bc006802d01f20bcc21a8441074e3b7c3958980874f06bc0068435087e3b4a179c0f908da0b660d7800d086a110417c8ede854737ec21540f981f20a8a160c02d0cee15040f087370a76131c2628afd147e320a0fec5a30e3e194430840f983fa00b423e80f9035e00342208ec51de23954080887b103e256467b42ab8bc6123c98240f9801a00b429e853f0a762014151847d1912005427180f908ae117c2318d01192e2a6c04f8b570a520aa623b869481f310ac2b880f8854707f414ec1af001a110421f8f00844f19ec98841bd80660b020d7c02d037a35ac74181af19ae010c74e88610f5a264415441af835e118c0068e9505f2110c75141af854600340de8d6b035e14ec2a08a950a7a32045078a11007614fc2398097091e3a8c221829d1d2a137474780fd1d3a335c3c88e82835f00340de8227035e14f429d82a30a8232040cf8d6b005a000466c8afd19ae059c154ccb51cb90a8e25f8226835f35ac25f802d0a8214ec1518b4d035e15d474a42a388c200b429d82a316ba253c75184430bfa3a543978b5e85471184231802d0a7606bc04f8e95153a1cbc4a793791541089e006853f0a76089c1518b570e4e118c04f8a9a8547150429f846d08be2d2c04f8a92844f150429e853f044e0a8c22f852718f90a8e29e853f0a76325c393852908c6118464d82f926f23262113c1bd1d2a089c236845f04520be45ca81d8853f149c0cf822903b1089e27c800d0e8214f429f853b192e1c9c0cf844308c2118c0ec8c991536089c8098c6a837b) (q (ReplayFast.packedGroup 6 0x120e12f8372890304d4442806a88fb04d403544698d2a492c49f43f9879a11bc74b8371078e08941fc820105ca0f049a782bd1299111660d8adf183a2dcc53b8773206d110e93487490f9910fe4e48885063e4c9221dc027240d083e1078211147510e67fe927b1f2910de13782ba886b08b4a13443186264282217ca73180e2eb46fa8c0488470ad40524421a17a1e941b9441b92c63272209c7292ad2056a206c6d915010f7e03f91ec870f2cf408f8ae6869352445d3851b1735071e44581c686732fcc1d24311aa4205460a88a1685470ba46f0429b95c617f4573429989924b12035d05d20ce412c151806b20d23cd414d8fad05320384156843520c2178c96983111c7e015482f4311853201ac834872516490a8e14d8fad1e6a18dc82580e1055a27fc82f429b80d60ba4834406b9f723cd4833806b109e1e4c825952d20bd0a6614c8fad20ca10fc82e4299a0ca417414c905d20ca253c670843120c10a6621e9068822312bc862406b8b321014035893f20ba1104219843d1f5a4184832808709c6375c23b855720be3cd483385f1209619044af894518ba1134151406b8cee41745928a19088210cc7d6849720c1017626287ec809f0a1c027898b071e544c67483bd00d5013e052804f050e1e0c535811112ae0f241de929309da0a644a983ed0f6615b402e42998836343a02ec0ab12a60f1c02e833882230a1c02780a504fe4d1c1ef8633050630d41f689390f510176230804f8f06104c118828701560e1c1c780a5148a044402d805d10be0f241a4801f1dea0a6c14c840d09960f8c36b8537264a0c44725804f1fbe271a209c78305320e1c1c7840d069202ac1e38339a7ae0ce2206c2870afe4c3413f80a487b700fc01c80451e310e1e6748349850e0a6405580a506920e1c17683db13160f1c2628135081a15bc2b98283003e4b140d1827121b11036052828713160f1c055813512da096c9298013002e0a0c2bd92c5034643621edc5a704b60ef400985d12a260a0c1e48e18870f1e0c687898b2a26169c08583da86931e0c2bf8653261a0a045ea801328c6262a19cd1330537332c14d41118fb2044413e42998f061e7c72382f882630a641b883c11e0604c423584d0866312b48a2429986e236349578131891e04c20e2c5571ac504c63c0834906e2514498686530052188c0e28c2305322634a75825502610a661b88349038a0d1c4f9846f0a6a1e0432986270cee00a49868fd10d7a0a1c6c683cd08d60aec15e86df04ba095c8d782550532195433383390696069461684f91ac61054198846f0c6e15240cb93eb0dca24845f543319b66103407d8a51066220bc1c3440d9f564164220904c870f4b9c1c341c586e20d2415d837113e60f343c0865306924c3415e91af0cce189c014882b2a52007402d81c5085e066a1a4c3711b1a0f341a48781091e51447e8857f13e64c34329802906e6188ca778669235e0a4415a801d29d50d261b88d8d21790cd6a748ac507062e4a170c7150e42184a113d3bf044d0b6e2fc85f3295106368a38e4f227d055e02682e10269054e16f9360814722141a483151a8500c6736815702a500a6051802905c600c41c982bc8147123c014846f292a30f4312802305c6072c0e1869a8063123c011951d187900a624780230f0211bc329862700520a445d882db292a017442f402b915a2ada014c2e308de123c3c0865308d6008c2bf8029292a2bec05283710c4e542c35e8637031a0f2429b90bb1bf2028c01891ec8053123c3c086530c4e542c7e8802903ae4dfa014c3c70dae123c26283cd016202a41b887810ca6189ca8594510afe008c2378535012611ac267852d073a20ec015801f199a124c4ae885f05b600a2015c3cd0a5a02c40548afb0d2202945bb802b066a3d844d3895c85b7016c06b402985b600a458e43ad85d60f040ea83a7a962066a1c2cb9f079d00f6023803d2ab90d6e01b8a4686031b7428b8521154106660cc879685e30c743b78067070a0bc4a0542ff96f20c041e68b7f0a2a0bfa180cb79161e145c1ad830116fd0d6e5bd8b7916c2186458782150e0217f447c8fcb077a287a180c3c911ca3e6a17fcb7b16c218642fe8bf1078e287a16cc2cb2a7909ae9008634848f0a2c321410b84d60b643348f0d048e0bfc3f4810b02aa221a17fc72f0e5a066c1e1826b0cd23c34397926506860094231898884d70b6439787230e5a19a416083c30686546c012826b06b60eb2135c72d07861cbca8d82c104d60bac6bd819a84d719a41e18343002e042c16c82470b4e0b5c12d93c9074e091c334872d0e46169c1e1826b05fe0f241e682d90e2e255c1b1858b035e18ac173856285ff1cb433483c30686042c012872f2a360b0416c8f0d0e461c5c12382ff0602169c1d38363075b229c0cd43a7897a0db2180c2d90e5a0b0438b87230cd23c341e182ff06860c0444d83a7004a091c175895118a615c437043a78cd20f0c1a180250e5a23742e8836305d6261c0d743018e2e1cb439186691e1a0b6416083c305fe4eb44ce42ff8cd20d0c01284bb0eba0e4403582eb05fe314a173c55f046d0b863ee804c85b30f0c68642c1878619a41e69522856b255c14041638a6a218a013c2ed004e18b2002c00502c500d600280348557001438842a5800a518214ec0050fcd05ae002816a8497) (ReplayFast.packedGroup 6 0x228444f88a30f9e49cc3dd816d09560b240f280db81b606c2255c0e10362062c1de8bee8593027c4914189850e1dcc56f86bd07b2186418b80b91236204c46888fd251e192432585db0b1e16cc60b87d50312062c16485cf0f2620220a7c6a506fa053a08bc11721d911f609a932500d511a609692c88897432421990d4883b06bc1e743d1966e2cc427d8b34875b04b4988437fa3fe34aa1a4c9dd005624fa19ad2fb08550be6380846885e71d4c51b8da8846b08d493442e9831a49bc49442e58a0e30aa151c5a7225d063620e867503190a2e14583c700550a2e26583c721762dec1c7837108de2dac26280290a6e0a2c52e8fb485170a2c5ba8b0e85172b1424c83be843311d49e9419184323da40c8427fa5e649d487c42478c2e1dcc9fb41ef88de0dfc52d41df80ae0be20c7d54114f9054e8188441238104962378a1e80af015c237872d1d8d015e17284d708de015c092947302a61e7c15e895305fd049626b879f05be000406c85f10b4a0af42368125096213140c782ed14860d4c1d68953089614dc725809909560cd4560867f0acd063e3cf8125098a11b42d282bd08c611bc26b8e510bbe063c13f81591a02336c35c81df0f1607bc92b83d083bf0ef4781418f8f3e049426285a5057a00041458eeb031e0f1c015837b08f9063e23684d70f3e04942d282bd05160d24775846f08c639442ef84c50962000406c88f303be1e2c2559487031e0754592418f9c560bca092c79f08da169415e846f09ae3944092818f04fe0a2c17f41df800203645758246831f1e7c0008153120a1342092c1250f3e11b42d282bd08c611bc26b8e5105be00042f882e90546254c73684db09a224141a58153092a0a0400e80c70cde36244838543031e25740ef44db8462290c48b43d1850219bc1e741258f3e11b423784d707a2000409284d089af1e7c303860f09ae1de436d89050d5a14d43d844d78f3e11b41e4800105ca12f615e84af92a636ea255d1951f02461ca6b917c82df322c0b7434f8c320d3a144c289002634fa254cc191662306c61086e30ed2136a253c93f02ce3ea224fc211013e055a24ec0ff00f9126e98393768933120c1e68b7f0a362dca241cb0f0a3a2dca1fcc3830ab50e9e3b4898f28090cc638a8530859b100c9018e530eb10a868b3833120ad066629a8198853330fc15682a11e9d06fe24190bc825f1a2c79487fb1f4504b6096829900020be40e882ea825b04b40978223074e06fc16643a783aa074416f83c1074d0a660ea812d07f23a0498e812f04b615cc0c083c7078236bc24c92df05ae403c14c80a5079a13340008291040a2d8c6e242998002113c47589f3053208142f04499825e0fe412d856f025a088c8b5886b037e082a1fcc18107f1125e638860f2415119e92585110aa21ce44ea43f980020be415d8d15025e088c29a81d5037e1d843d4888f0116066a1e2d24b03710a0e4c892bf1c79081e1038282876f0e4c3d2435b8eda33c211dc5350a9d04ce11d813283df07ec0f74037806e1afa022c04506b50eb626b8bae873308648eb43698eea119a0d5c20103550d16020834486cf1d54568435d848219c2155c63f05550cde1188a4485f7027c1e242838c622302133c3710a1107fe41c81fe84c324242eb41798402244a023c04702f106ae0f881aa84131454a8641c98a86006433c416f96b608245aa41578bfa16e2037c9bd180d006600c8047002a01bc0ea8157129e3624609415780de075400c8047125101be023804b026a000417c82eb003224a406085ed0eae487c22c815680bb0984175401980321e7c00c805d0096011c175806f075a0f040df81d50392066c0b7835d05f6082a130d21f033501be9eb8019808e005400c82f9129e00046c48e8504ce0fe409a40198032011c025828300ba005c00a85790af61adc836836904f6254c50388e48033011c02582eb057e0a0c6748261076200641e383c9256246da00cc013002a011c025805d0506005c130906d0b0201bc00c8001025e0e14945940280330a0c1308013002a011c025805d002e41b42c0806f003242f47428ffc8033011c025801720da160417589430b5219cc00c801518e2133c742908d03363afc2164261809633a4023828300ba098419b86b1069653bc736802328050cde0258ce904c201741418337217a00045f3945128050cde0258ce904c20a0c19b84cd172d0cde0258ce904c20a0c6dd846b08da500a130c04700960bac15f8283078e0f2495883bd236d01be1408a071f620a441b38e6d0409017602e833700de4ccc1d0406f83020cda02ec3370732012c023826100de012c19b80150026273402e85eb0a0101760378337073604d4037804b056e0bec19b806f0736004c02e439980de012c0238015002611bc00080590a1a2a7c1d086cf139a1f140d785eb076e0d4c772433780de0a0e02582bc80df011c037804b05060cdc1de82eb057e0f2467492b1078e46da19bc7a3266601ba141c06f078e0a0c1cc8134850706041d1406f850601bca01804b008e0cdc247c35307590a0e025806f0026519c1488e6105061e14674857f1e4901be2478047002a01bc17c846300023a146c4868087b70f6c3ff8f4900663efa244c6290c4a189c5d28c448623056c105425fa0721dc447641258622097a064c125019224c2243c7eb2931))))) (q (q (q (ReplayFast.packedGroup 6 0x1fa45bb8187134609e413a80210d7a0dc420d833b1ebd01f60d483cb19861fa40a885868063498400f80af08da0c1c17180ef000203c40c4805708de03645df82bd12a62dec25882590cbe37e40b38e92803f03d400f8241000201341d2803100f903d60da824100fa11bc07a41b5803e0904000804d074a0e8403e810b0369090603e86d7003d0726115933f110906d629a891d04de05448104031835e4ef43a3874f06ba05da00fc1c900020f3400f804d006242f40da41c980020f34018801f009a42f40d5c04d08da00041188481267e13e40d541b5809a0004237813508fa1204035831b005506ae02b8f7681eb118cab04031803e0134000846d079a01f4347868d0062009c0d5812501e906ae03e868d0d1e00c4013801f009a000408581a386e61d54a7785bd04cd03d60e480a3875208c2018c07d0d9a06bc03e401f80020f3403e804d00ae11b455a80f500621de434784ff026a0aec231801f0dc2151c08686ef0de20cc413b82430f120ba4051865e803f01f40188ab5057613fc085801f02a254a200fc07d006213fca88846f034603d423192710d1a0aec15e801f079a188400e82e300ae11b46f089ef1989007e0d58e1f092a007c31041a3898a00c607a8ab5000201f423682bd0b4e046c01886970cce54d208dc00108da134207ac07d01ea198c15e85a70d2d03d6366807d8002046c1e6813506e2013402b83c3034642f495786b3156a054403e90472a0a257203ec11b000201340d192af06e242f417e8ab502a21acc1e183cd026a11b4713882706d601f407a41a382360dc43d2846303461c7427c83c30002046c1e68371009a015c236846f05e62f147ce8373156a0af4455920b092e241416b86ab12c217bc20a81b525ce028c18a827f175506d61798911113a21c43b9888517fa4d7c30d41a382360dc402b81068237118c08d4155884e10a42b88f04823706d490f81550236013402b800108de0f3412082b9066e1de417f84d90d62043441a86e91bae311426e80151e2e2a7c12d94c505da09c40d190e8866f046c120804d11a60bfe0008e69009a0722120c3cd036a055408d804d00ae000427c86e9208e04343a2833905723ff41718952836b015c026811b00020f340da84e701824cfc26f8885048106d60268155023611bc0da850f219906d61e683c302360134236800108de39a40da8b2d17d61dcc0c588850c350ae602684831cd22dba0aac15500b2090e02b951e82ab487c0008057009a046c02c83cd04864d840aa42438dd213e4734848082ab000402c83cd02360134237815509f20f0c12184dd08fa04d42408b25267e0c541384243809a11b473488c282ab016402b8b051ff905460aa81508483015c0a3411b879a0134236800108de08c411580590786046c6028c330eea0c6c58a84831495046e02b83cd08da013400083c3045604d4237824120b2318c60e8c5b16a21dd408d41ff83fe315a120c3cd1d4208ac29790e9028d08c609a806b04570ae460d41c9879a1202026c4ab08da000411583bd14460132079cbcd265a3bfc32089ec809b0724115804d05c6494c11880f31bc209047238745078e0f2402b846d066e1b5412a857911264c6454741c9845601341719253074611b423782bb05fd01361158e470e920e8c236846f057a013496882fe809b08ac15e804d074611b40008ab70956026412e81c916f24f445b5404d803201320e4c243074608ac1e3800107920af455b805705a2391c3a38231161220ec0e484431bc20bac0948693243d110e115846d07460af4118846f01de110c17f422b879208ac1e484ab0d2a0f241d183c7000212ac19443a3814a0a1c255823108da00041d18e471e0e254c3a3874505c639b46f080f324a60cdc1b589170af20f1c98c938f1ef10e8e23683a309d213d61e48c2887470294000828709560e8c1af823100ae11b46f080f324a61ea45d889170af24c641e3819b09db14bc37f853689d302bc23683c90a6e0b8c20d44ab846211b4936943b0956029419b83c705c60f247258537083512ae86d943b0a1a1e0c231823124da1b4426284ab00ae11b400083c70056197c1e4853689cf13e40c6404d815a0132271d4ab15c1114e40d84531781136e6fd8dd9084e315c8a842d1814e031492882d089af08949d280af03f60762258d195226a19048cb4299853250ba255c001106a20e4215815b0c71111603f92ce87cb233c04f8a72875b0eb49ab407780ee4f1466f41698032272a023c12d008d00160b48004869f301446d834f17650eae00c8dec821304b40844379a2263f5c220911a86ab077c7fe43498596330a186ca1f08de0c32194c13506910c1627a830485e72cb4554837516510b2634680270c390a5e82c9055087a41320d8c90f07c9062600c87a682db18bc0d740db878e2cc405584cb078e2b7c1798a77098a306c60e80db182e01cc450889d105220440b683970312514c0d88167278650f20d8c4cb14ee306c60e8773052d06269ee9071175e097430c831711f905b605584cb078e2b7c1798a77098a306c60e80db182e01cc44e8833028a1dcc45690d9088a019c1bc89d128ee514c5d78c0d2a260ef49a3832917de0afc1d540db983a062456f80731142227c45187cf24e61eec06d81f716e5036e0f281e901b605b20c4cadf03122ebc9ee835500e6) (ReplayFast.packedGroup 6 0x5e0058755003e013400b8353021d0086026801f079d005e00584b90236004c6f08e6d00161d3c3a3801f009a1ac426c9255002e0aec45d8d1f0cde31b200bc013009a002c35884d90d5e19ac02b800106e6005c3419202802f01340928fe08027007c00587550e9e0aa2005c01f00ae008401793a506a60314005803128f20084009800b1bc2015c8fb802f274a03141a98031003e11b42968e191dd21bd406984f68017005c01793a5018a00846f08e6d0cde0d4c1128013003e013402b846d000211bc06c80690e8a1e2c03e8089050e2c7c296809109ba3a140058b2501e63072005c01f08da11bc009800100ae0244742852d09ba002c87480ed0425002e00f846d0042004c017800100ae0244742852d09ba2c7c0d6800b127e00fc8e191eb094e0ff201fc03f02a607b43018e2f0882469a005c01f08da0084009800101223a1429684dd001600fc57986090c0638bc2208d92807f007c026846f04e2307418a82628017007c2368021002600bc000805701223a1429684dd035a036401f9095205e18247d3835702ce002a01fc017003e11b4237804d00d21e2c0108e6d1bc2004c017822506a619bc9d280c50e8a01f4044800100ae0244742852d09ba105458f82870d7a1d8c27c804d08da000406c80c3069e07bc1a68af30c06128401f84ad047241ea048c0211cda3784009802f044a0d4c33793a5018a005c0348745003e11b4237804d0f1601f404488bb04aa13143b184f900ae00049018d631bda12541e0836b178a3e742a680c1088a04a444f864115ce205456c4089803e11b448b827d098a15e41a5849501a6358a03ec46f009a005c01793a500260084736805700020db415d83732406491c26e8e85164a43349964069802e00bc9d280211cda013402b8001022a01a403e8089129a480a044c017057501f60108e6d002e01a41b5802f274a04541a982251bc2013402b80010daa4bf4957920280d300bc00b8225078203249328d010db6046a00bc069005e4e9408a8057009a005c02c8353004211bc1194069809a005c36c88d2802f005c01793a5018a00841a98057003e0134236846f006201a4381807c806315c42d394ea802f00846f08e6d005e25041a9801f08de53c4a6286990ea21d2401780211bc239b44a08353044a013402b846f09b2016407c836f078253143a4808905d6096c00b887e805f004c00f846d0a6d004e01080570336004c0179319274900be010802f0062029c056809101ea013400f83cf08c605542628e1c81eb015c026800111a642f47fe40918026024406940ad805e00c402b85a8814f015c9054031805e004c010801f009a015c236846f0b4e0bac84682d1079e17ac6bd8031057a0adc03480a724ad00c60108057005e169c175804d003e0e14168908d0bd647dc000846f00620e941ce87c511ea115c2f3403180ae007c02683851cda11b4000846f12a625345bd90bb096100be01780310af601f600f8698806300c46bd8091005e15ec00980211bc239b400f804d015a258402c807d05aa161c37e8c6d057902b60188d7b012200bc009801f009a11b423780f509b2234c089827b05aa1bf40564113809a00bc018809101ea234c26c857b004239b4184836f0772383c28040f58042013402b800101ea0dcc7fe410fa69a0f3a07ac013004239b46ce836d04f60ec416a4031805e15ec010805705d6013400f83cf0062330c2c380131cda1a6403e825b002a034e231842a80fb01648564031805e15ec11d802100ae0bac0098001085a005478b825b0062016406980591bc2007c026807d13d631b2069c04d003e0f3c736805708da11bc3c583d312523ff463c82028063007c706802f8026015c01091f71bc2007c026858b005e199c8a88d7b076900be00980211cda007c026805708da00042378135005e0bac1c2908d05a217ac01884d911a60dbc056c40d0a02029e22b80d280630084736804d00020dac0188a1911760dca018c04d000211bc52d8bff15be2f841ba8fe0805f000409a805723ee10546f0801f009a11b416b83cf145e53549e9895d0951004e010801f009a11b42378013005e3ce441c402f80ae066a009c02100ae066c009802100ae00c416982eb04aa37841fd91f7014e1094a238587022600ba053c0210b0200c416986fb1bc20fec1e0800100ae0bac73c801f08da11bc02688390f16179423b807d80ae24a4026846d000211bc524895d04e230740fa8315110a2cfc44a8c608063015c0108de11cda007c0268001079e08949d2894103b203141d58cc4802715c402b8021003e01340099285091e14e2009c5710042007c026805709ae14e412d83cf002e004c2c085710af200846f08e6d05a60fec11d93d50681008600f804d08da000407780f1015e0f3c16e80310ae216042c286fb08760684443810f00fa0c1c01080a7015a0dcc0929134815b2c14053c0f50043007c057804d079e0b7407780f1006216042b8843b0b0a1bec0d08887021e029c056883b0fd20ecc0108b08821f013400f83cf08da14cc27e83612a42043a018c2dd009a007c05783cf08da00c429984fd03520f2c3f4815124aa118c486403185ba013400f80af079e01f401880f50a6a008207ac04d000221ba010c01f015e11b402683cf05ba01f418382e301de000407880a7015a024c237883b06b2)) (q (ReplayFast.packedGroup 6 0x20641e783e307da0e541c58729126204f49d38227047610440d287550ea2284a11dc28f041e08ea147c0cf062e2c6a11dc23b0252055c092423b862e2eac0ab8bb8844f28e4022828701260c9c73283d901722ce411d820f044d08ee2908517097e329a113c22703162fda0d2c1df0b522242095c00b1dca02cc04382e303be37e409589250a6d04ae059808703be0b8c6fc800b1dca155c07782b508c903261e781a506fe3442005c0c90016155c09585368307155c077416f879206d2095c2dd01860f2450f80d9a68e03ba064c00b019213e42ab8f9b01f22c3c5bc83c9074e2dfa064c00b05c6032406c8cb52161036601e82e3019240d47a281df215e05dc0c480a5214e12b401a8c7721450326171803d001632d4064933b054e0a82064cdab058500b64e38b6680170b8c0ef803d001600b40648ec30db200a409583c901b104ae0bb83cf0dd208ec03885790de249843c6895d219a0632064c02d00160b8c16e817703be16a406483cf073e0e94061818302f61ca409581df06e205bc3be8b9682df1ba4823873304821d343789291114e287c0c640c9805a002c17181df07de0f2406480d981b204ae14c82c3087a106a064c1df031224bc98680c9065100b6005803d05c60b740bb83c3077a00b40ae84cf02560a3c70e849312ba05bc20d8b7282570dc4725841b0256277431e89c6805b0ef41e1800b007a0b8c1d280291bbe077c1b88e4b083604ac5bd802b207200b44e3428d8a6a0a320b6c53502d9007e29a801e859314d416442c18a6a136a000c00107c90ae6000860a81b7000406d42b5800212720c7c001031d0666000819885530004a37428b800210ba107c001041d0a26000843e807b000401e427f80020b6213dc00105cd09e6000856284eb14d44f040118002004207fc00101fd09c629a89a4817f000405f41978002065a136c0010cb9099e29a8b7684b30004585424380021b2a120c535138508ee29a89c4847300041804237800234b2119c535233108c600083f0844b00044cf421380021932102c001137d080e0008a1a83eb14d41ff41ef800243620f6c001210907a60008bc683cb00047e341dd800215620ecc00115e9073e00089c8839314d40ee41c5800211c20dfc0012705006e29a801a836b0004a0141b38a6a18ba0d5c0012a7906a6000955283430004a8b4189800252520bbc00124f9058629a883a829314d40a440b3800202ca0a9c001046d05460008a7682530004538412580022a0a08dc00114e504560008a6e8227000453c410f800229f207ec001147503e60008a5881eb000453340f3800229fa067c0011499003e0008a7a80171b5c00583c3077a003a005c0010dae19dc01e82dd24fa52541b8923f0d2a030c1e487170e4648d40799347040a0ad4052892b01322dec34e875500161db436480cf11d22ebc52f8b8b109210c2079c0c301e31334077c00108e5036600080d881d319fc46540e789024cfc11840d996f62dfc52c8b0f093e2db206bc8f10935034e0ef8c3c8097012c1d640c78c6e0f241e381350515030e1e480c703be31746eb8029260e11ac3bd930d079a030c27c82e3056e11bca4a81df1fa23c4c06983910579034e237927d03be53640a382bd06e20722063c1df0ef64c341e6846f292a031c064c1df1fa2108a063c3c903be030c237809309f21dec986846108d600a41e6949501ae2de47e882b505220e941b8875d030e3b32061c0c3005203163bd81df18ba2114313930703be0ba2061c1df135611bc1e69495018a0f2406381df058200a406140c788de0f34a4a8291018b1dec0ef80c50e2e4c3415a40c583be26aa061d451125502be0a68468815b077c4f940a78a3e520a048c1cf1d4d02264768b8c80fb2f14912406983be112c860405983be0baa02bd415277a0d72028c2b10511013604f93b0807f18545c840378d46087c04f851701ce03a415780b503ca07a4362845d036612d420a80fd094a1d6c2234031825a5332017c40119c6173445b88b910a61fe42028251214d00860848130803f18a438188bd2619005e5fc80368027077c986846103be25742ab86290e8a1dec0e28537248617b49a4805b00260ac44a440138c122bcc47682ad12ba11bc31b81df04da2524028819c80171d1c25c88b08003005c009802f00161d543a78747003e01343588001014a043c7024001809a002c358802f00020dcc2368b96802f004c017800b0eaa013400083a5217a00849a681250355004e017801700161d543a78747009a015c000846f01b2089405793a506a639b46f080c5018e23040528b7b00262c7c0188169078212ec0df8b2501e500c6017800b009a000401884ef11a500c60008225005e0d4c00587470e9e02bc6f088c1009a099c02b830d265900be005874f0e8e11b4000801300b205841e9802f044a02bc9d283531bc2031c36a8d1f1c4d00be018800b0e9e1d1c009805907a600bc0b082570cda0d8c3fb8961299100c601782e3005e002c3a7801f009a15da017c00b0eaa1d3c0268001005e05dc45d402f80161d543a7803108ee00ba018c00b009a11b4000802f0d6213641b98953172d00be026800108da0e942574017809a11b4000802f006212f41718016806300bc00587550e9e1d1c00f804d0002234c1d2881d02ed00be005801701de03c4357866b1101) (q (ReplayFast.packedGroup 6 0x3ed4672801a807b04d434c80410cce1c0c1e793d303be102432f4035899e04d426586bd0b4e1a3c01e8041006a1a3c2658e4a8083073c115888513ae353a01ec4cf0996131435e803d0456140c44282890ff900f61e782cb1c3a0c1c01ad07d1e76423ca16903a805b0f241944023805a2d8401e8035005a008c18683c916fd00f601687d311c900d6016830d077a2db2011c02d006a0c5c5bd8023125e08440d6801701321d9418984990406252c33f81e88047062c372802d002e026455b802316e500d607c802d802e0c341e383c9077a02641498035061e04a409280cf005a03f201ac30d0526005c04c83bd07920f1c58d8bab17722b1c016c6e503160794011c76501d1005e00b81ed008200b401183bd009e1b5c4c580ab06e22c3c5b680f916d62adc0a1802b02d500b601a802d08ee008c95880fe806b00f401a801700460f1c1de83cf256203ba01ec03d00830f1c011403da68e00b401a84cf05da005c01e804f256204d45bd82d705be0b741ed83e30cca1d443a7802b0d3242ec129858d049e1fcc40c832109da290201ed34705960f3c01ac01702dd00b6011890513d60f1c1e483bd0f06013c4c592b118720afc8db4023836a005e267878103be008ca2886db005a031c00b402383be00a401187810ca6188c2bf801b006a0a8c7d88025208900d60ef857f28a2008c36b94ef12ed00b602780178a060c32008c3d901720782005cb6d16f22dfc5b982f516dd002600381df001600b400484cd0052249422d4009807a0a1c01684610022002c00383cd0386075c0e881cb06e20b8c15b87a9016202a4004814903323ef40ef8bbf1dde18dc00989c7052a30a401a90911e7640ec83e801720e500f6008800705c60f340eb8371172e30a420d402d8022002c01681b4805f132c077402d8022002c16e802d072606ac9a38eb101dd00b617182dd0022002c0d59347008900461e380068017001c1e38011001611840ef846b28a200a400383cd0386075c0e881cb01260dc434a90390572063417480871312160441c85950ec602d405f81008023002c0ef9451098e24bc230846b0052001c1e681c303ae07440e581ad01260dc40bd875d0d2a1ca405a9039057206341748989107212543b186050a561bda005c007079a075c0e881df0016132c36b90391836036c3fe82630dee4582005c0070386075c0e581df031a021c6eb800b099a117c25f855d0bd2262417488b10c260984382857905521aec1718b2108b5002e0ef800703ae06340e180ef08b2217c3ae81c909a1002615b802908c225f410283a0800f00b40058287007a0b8c00380c300521a540ef846b0c6e392c29b829722be020c8554007805a002c143803d05c6077c0088007228e0fcc4fe8cb502f9001e17682dd268e0b8c005802d007a0a1c0498081000e10f40c190aa800f024c16e82e3007a002c143802d01022464219843d01de0994003910f221a4a6404386f8800f19dc2008041049e1fbc003843d03be0dc42ed82c7058a002403d807907aa052c050802f2a55028665a8f6c810310040208e17214e442c7b5904d228a093c2ed87ef000e0b1c004807b00f2172c017c49102ca057c14e401185c6002c0bb818900220adc6d885828023020440780a1010200b4005803d05c60b740c482b703be0a1c1f9804100220a142d585fd167203cc01783a704ca30ca008c37107160e441e78011198648ec2fe8c07167206c407940a181020b8c016800b01260adc12e8c3b17722cf409280b90c320bdc10880a0810300f4171802d001606241b883c907860adc040882b050a16fc413841d1d62279a040c2e3001600b401e82b707860f2414381df068e0e441c9826b06be020406c834501920fca06ccdd7035d032621e8dd7104e107481c8712810306340a3872f068a020421983f28103455c4f190a8805b00b41e480c305ba0b8c0d583c9268e011426580d8808b03c44be402d81920b8c0058177008a0ef41c5833d007a0b7404981df072e4e9c15b825d07160e54143880f0132040c2ab8081090a00b48dd4103813203bc7ee8dff1c964d1c3db818e81930b74005804507160b8c0bb83bd067a00f404982b704ba077c1cb93a707160e54143880f019213e42ab80ef268e063c04c8fdd0f6e37fa064c0c90132040c2428080820743548488f5323e1032621e802d85360264016864116722f9401a820f0fa102061188adf183a2fbc6108b31042e055a022c00b05c6011415b8eb1099609bc095406990a22834937404585ba077c1e7804501023f441dd818703f64d2431b809306e2065c2a48aa315922cb2022c53705ba02041e783b302ee1414022800b050e00f417181df0c6e0adc0818d11132616043d08589060e01a41ef80830cbd00d60418f4b21ae435486090b3167600d2041c7c923423d4c8e5408181b206aa022c03d05c60b740bb818903be02cc0408083008a0ef40ad81a5044e08ec14780c91fa209ea147c4c112f909ee1de81aa84770c0c23581aa844f02cc0a9872902b20e8404381df005214dc144865e834b02cc04180810eb9056e059808301021d740ad412b83be04aa0adc045077a02cc00582e304f6104a095c92503550116059800b008a0f3c1f683950716056c394404580163b94059812b0d2a00f4022800b1dca020414382e30126077c51c824f0fe6) (ReplayFast.packedGroup 6 0x301c9a283cd17d6302c3728208806f003460380c5001a301c08d8c0b093e0432000cbfd020e02640008bfd006e2b6c1be92af157642f41b88edb11422274444881100be3004a2788c70fc201860068c0700c2046a02fc00d180e046c77590df04ba018201bc10101320124596803700fa041a01bc11b00922cb40068c070eda18cc2668c0500e6228444f88a3111249cc43687bb00be2dbc0da803680bf0124596815d001a301c08d87e117ba24d48fc8415013e145c22484470bf62d1c9e394f903162faa000cbfd08be2ff404c8c0500020124596807d27ca2ffc12e8049165a301457488a11052017c137810317b9017e11b8c05001a301c08d8b6f036a172402f407d801a301c08d891f175900065fe8099001a301c08d8adb05e23b6c5b788a30f76233403e8bdd0fc22eb40828927000101f61a383a129a101865d681ab22f5017e6df93a10e7e017a024c4cd0101003603e846b0092301408d80cd15b6085c22680bb00c21e0404b8c0b048a22744388131014202a45d68faf1a4a1054601809d01ca2f7400680d081cb00a40ef8393240503462628c00813b046c0668adb042e11ac60280971816091445187bb00c202ec5b78017276d025e1e6804880c3012407c811b019a2b6c04b806108d6301404c8049035a18dc4dc89bb17fe04c428a80bb042e086c2a884670e7e1a8434f85f70bfe0ebcaa4409788d630140668adb01323b6c45187bb11421f3c3b7811b017601240d68217137226ec0728097013a0f340988c0b13a605c40a0813f0f82119c925869508823e4a024c46b180a034404c876f165a033456d811b08c22ff476d88a30a2e039c04f87bb00ce50fc5b7930726ee012429b8135110a2902068c46b005e2cb42358c050236302c06986290c4e2ff4a008bb7134222745f58415111a14dc9bd8798819b133460280d118161da406640d1899a3014066876f012903362a58081165a046c2308bfd013e145c05d847f019a00bc09040cd8236087c2a58081165a145c99b889f24e62274446887108c22ff405d809f08fe01240ef8c0b0f321cd45f580cd1f5e105429b937a819b18a49a2908d06920b2c06880cd250e05a4028899c8243126c2288022821b4f1c5f5410788be3012048c11b180e300c5fe841710e6235c048890b1815024608d8c03180e2ff420b887324e60f345968211013e142c9b84049835a301408d8049175a06ac061846118162ff44d08bb7122a10545f58c031e624dea024cc05009203bc9e38beb03160242081d43d0203131c600404981fe06b40bb8189112e012404281bf180a145c049811b018600a46058099176e50045f5889f268a49cc0f98201001206dc0c282bd03c62b6c2be8b6e8103301411b84cf098e02646008bff0ede1a8c2aa88a111c602041b894df01f30f346054081980a133c04c876f046e155444f88d71142238c44484c718021a8c5ff812d044626e44dd850f030a422409e8bdd096a12dc11e847508f2300c67c8c0b29be492c984808125ba17f42ff85f71455039e08d8b2d110a0bea062cc050ee6046c1e1890317d5025601780988123301c3b9820d0235010602480b280231464990889f11ae49cc44e883311521da41ea94572886062c9b486e51ea2025438686590bba004402081fc80fb11845fe401f803e01c62ba80c50ef6030c14881df217a4b549de8575033610ac2138489004a1bc427584f2803f0a4492686950ef61514038801f050101c63bd80a926ee02349888366808302dc03b4035823e4bc2017c3c9005d009e0138106805f0f3401781df004e1de427c8733020e1bc41b8809107a23ef473982e4805f01c401383b7099e0f3409a81df0ef200bc31b80c301a623c41ee80a90dd20dc4020852f1f7a287487480030a920674734811a805f0a1c2678135098a077c35e807d163e00bc073893f1e66415c82c904d006a00e430681e681cf08ac3fe8884806b24fc827904907ee16c411f86590bea52a2017c1ab01ee0a243b980e706e200d401740e789c639a409040718786005c26783cd02a604d426280270ef23bcc05280f904be23b481c8de500e2039c48284e1040d03e63bf8fbc81cf3bcc073826d25ce30ac5fa8b37021e309457086eb00ce05fa073c77f21fd01c600b84cf03be009c038850109f210840734027879203e436b82bd12a60404346868f079a1c5c23b810b004e133c01581a300d504061e684cf026903e6347810105c61cb412d80f90e5e1a3436681af02da009c36b951124e2066a080c6cd0e5e0124396816d002a06bc622819a81f31a3434780f081ef2d6408740f183be0a32026c211009903a641c81fe81b30e0c0c840c983be4e9a05fc1df247902e60ef942081634f2c054c1df2619028e0f881788143077c7e8408383be15fa040c28701ed01ee18e864680f304b413a404f8bae0aa44584045803204da01ec1df0b6d00d69a382d7057900be281802e8037132c00d85370d9a1b5c26582e1036628d4077401b899e1b3436986d7099600d400d803d0d3203fc381403d8d1a07d416480270b8209cc00b83730146120200dc035099e04d436686d30dae1314265803d0d1a006c022846102c604345c781ba808b132c26786d3006a00f4366816d01dd006e02081df0d7a01ac83e90731e76423c84880550b62164c15785cf1166197c220878f1072)))) (q (q (ReplayFast.packedGroup 6 0x409c5598a6111b1015e15883dd0722099c0b08e088097007c0018021003a0ac4235808f01161d74025839309a2340423d803307824992025c01f011e0074045875d008600340ef83a100ae24a2021c003078e00ca010d21f00b1000e00f801d08d64ddc3138c4501160f743bd80e9079a0f243ae81530416028401080bf0006015c2688d010741008636b947f0146377200fc1df001a030200ec00d03be030415d846b07ba0284230805b00420f343bd88f1048603a400e808b1e26007c0a9820b02b2134200fc2bb00421dec05083dd08d61184121801d1e260d1c074883511e20f3402d82bd001a00dc14381df0c6e05745f384c7092a012c09d8db900be13e400f80710085007e47883cd006e0a1c31b8561117220c41c4801f21d24b9c6474021806601743c0805b08c20aec0068061090e017c0988021025a137434a808880c300340ef80af02624cb202ec4610576003405088ff188a0074789805f006602bc098405b8f0e0f2497f80328087069c3618f730506453a019c00d08d6077c00dc5371c9625fa006c3dd001a034c04186270c46006c1e48397284e010ca1c82bb00b607c421582a3003a188200dc00d01a6189c3c0846b07ba02840ef8033057a035c056825701e2199c267801b00fe04c4030405b801a02b415e825701e2199c06b846b0142077c6b1819a8067003435e8037050e077c31b805d0dae255490580f10caa016c2b081951166032c201878f006601b46ab80751faa407c20c813280eb077c0658287001a1af431b80370ac222cc3c78d570b620adc0788655177a01d416b8fda80eb10642198133192901b60ef9011200610cc80b4033806e0a1c0ef863701c200cc70093550f5e440202ec00d01a6188c0ef80830142020413883930736189c3c086bd07ba00dc1438637243e10ac2138c5700ba01fc02d812f00ea26342c3832f0ac231b44aa88b3116e06b490a87ab0f6a214c0de8a8b00da400c7ec80bd1f9d01b601c840500da09a40dc84ad1481020600680d30c4e1e041ee8aab106e022c02bc393073613140ee8310801b0324006805706e203242358e730c6e152203ec80f0805015e23580c900ae0244030c4f900c1015e23580c9260e4ddc47f8763057a020402b809108c2105404985370a5a04b405784dd00f9024e85281a922f2187c5004091a60e4ddc15e846b0102015c01b81df06aa00847298e4b184e40b422091f080af015ca7a85a708c20b02040c2bd04924c1c0ef819b00ae077c166407f83362bc441a407385ae3eca030c637001a39a42a4405f83be4cb201bc28703be18dc01b846107ba017c1cd87810a0600a402d80611512111441b921f000626340408073237e449c884909523ce0bbc03f4081a0163edc5e7902500ff128c5d74073888243ec7c78ab1223d016e1c980d30c46020c014850308d611840ef82b115f654a4175801d00b6487c4a889070335017e01b800903be017c8df8073093611ac5448445205e02048f386951f4e47cc07084a102a1017e039849b08d6118401b81df00fe487c02f82eb05624a1c34a807f03be2a240408461243e14dc0ea8609175e2f3c22090fb05de447a040c4dd0a5901ce0ef805f00c33fac8b284412289017e004803780e600dc02f844108d6077c8a2806114e901ce01b805f0882077c8a2808100e6133c0984073879a017c0ef808102623bbc039408181262f32039c0731b1a017c0498131015e04b403ecb8d033a048a039c03700be024c03f84610576077c5e68131004202bc26e848680bf0af402f82e31ffd017e02f83cd1b1a00dc03f82bd04aa04c403c82e3099e02bc09684c7021200947f58b8d02461a54872819c80bf00dc03f82bd04aa11ac0ef805f15123fac030c0d70a6d017e04380b2806f0af40ef803705c640ba01bc1df22ca035c7d3919b08d6038402f945b099e048c057803680bf077c0988037847214dc8f640059ef600140ef8f84800b017c0028037038a3dfa01bc00505c600147bd806b006e017e21e8f80806f3d1c7bd8cad1ea63e1a002c5f11dfd0006002800d00021134077400597fe00dc59681df001a301c265800518161a5428f8049a496102a002cbff023600dc5968001089a003405d8091013e147429283c3099a2fac56d8885026a05d41ea818b1f6a00140038480806f2ffc07c811b001a301c000804915b602ec01b81f70f7a234418e86170ece17f43244037806e300408d804915b60034603800100be30143b98ecf048e227420a881110e21d7c0398f4d181601f404c813917ba174c6808061091612341e083431d0d01f601b80d080e70004226800d0121017e01b84bf180100de02f83cd181600dc60183c117d61b941ea800d180e1d9c0248adb028a000430b807d08ea01cc0e384b480e701cc02f407d801a301c1e68c0b0ece149c0cf80010c2e046c278841526d621d40e680738d460f8202fc0371806012456d811b001a301c0008617017630143b982471d9e1054450889d11463d3444488710f76302c3af81f7080e017c23a84b327320a945f5405f96de00040068c070236301456d8145042e11344dc89bb083e24d425a809917ba1a9c6f581ab08a60b6c14540378002113400684d3012100065fe800109960034603811b180a08dc01b8bad0356186448f88f9119d00de01b8b2d01aa18cc11b8c05001a) (q (ReplayFast.packedGroup 6 0x641e38b370052043c24f83bd17e9006602581df0032012c000810f043a00a43ba83e9108e0f3459b890f0a3a306a00cc019000900961e48c368007000c002401f8bfa007a003c0130996001c0e782f90249001e00984cb00be4ac41de809906e20c74194838b000e492c5738b3d17f62fa40a1811f02d5001e009805f0eda0dc449f8007004a1a9436388df11c2235c0298027070d014e56c811f1655009e37282a50c761c2a012d45315ad001e49f81cf03be004c02f86411f52038400390328027155c0ef83cd004e1df4003845f099612fc42280530336109c2158013004a387a029c71b0e65009e266802700a6016c3be807900ae01cc1e486b280af1df402d80571dd601d203cc05b00ae042c3be8845046a4abc85e82330b4e0aca02dc45f004e01f44cc843880af009c3be84cd08be015c02d807d00eb08d4957405b899a009c22f80571332016c1bd843880b7015c266802725620af495782e31ff9015e02d814d004e015c03c805700b6009c22f814d256242f403e405780b6009c22f836504de09dc03a8057035d01d63be920b0481016e3be807506d6042c39986f3099a132c03c826f08be1df42af805a80f3117c4cc8439079242f203ad0470d6201d4266845f00f201f69de8f9524de0d5203cc77d046a42f203ad04700ea169c15e4075a08e1ac435a869680e71ccc5b8895c80d31a5492591f0809f0b5c182401b878e0002004c45f03be132c1e3801b097e133411483cd0aae15740c6892905d2375c90f927924f6021c2bc85710b0237ec4c48069258e013c00490e927922af47bb400980120a7a00dc3c7079a03e400d802080bf017c17c80208007000c14d40718006036a037c003183901b60018b7a80c3000c037405f80064c9202ec00304fd016e001827880b3000c076405780065582028c0032115012e00180f6808f000c112404580061aa2021c00303dd01060018bc4807b000c0da403980062ce201bc00317ed00ce0018bb48063000c608402d800603ca015c00315c500a60018c328043000c61d401f83be001200ec00304b1006e18f81248033000c61b85fd1865005600180ee8017000c0d540059ee2002c00190af22ca0014494855701de4534226824c800b0a64002882503a60af424c9160800b459400c8f71002a002400240198032002c7b84019a0b23dc489c8167215e45943dc914c800b000c3f7878f1252155c00280ee802b002c8a390af0b4200e4621824e80174594001800b228e0b8c06089290aae45340778055089a116445a88610f5a00540e087dd1d09005682c8ba3094626448ad832f2271002e00191470e321134077855705c624a2002c44d1aae4532001c0050016000c0ef80cb018211140118017055a1144005800503be005400189dd00f9005600280150016077c9014015800a002c00181df002a066c0608023002e02a404c86c32826100a00ac0050016077c222400588c2001490f800b00b1004e94c93bd066900160028019125e002c001801500a212240aa837108d64ddc47f80730f0249e409680310d2a13743ae801b00263ef200cc003002a122400280b911fe1e041d24015803a005462280b90006001400e80150856044400d801911060e9200ec0050006096c2b8842b004a518c088801b0032008c0aa8371014a11ac02290e91736126499f8b8b078e031c016401b811606843a5842a803300140018155243e4d24011875d09ca002c0ef8928800b000c002921f0852022c9a48c730521001690f800500060a442448003017223fc3c090bd11fe1e049bb80b908d6000c2638019015e113a00cc5371c3a0f3a002c291000612240ef800b017211ac002932d179a0ab45cb400d816e03aa005c0090052002c06194870032003400181df1eee42f400681df031a375c05c401980060064023829125aa006c00680c303be062413e8281045e15e429b846105d1006e00180af04461ecc14840198c52021400d812d037d00360068003004618a4042801d0032006c0018023001a00f485e401d816601e4098400d8006008c3148085001601040058003004618a404281bf0006008c006801b933a0b749a4400d800604d403589530055002e1718003078e030c04c846b0782254c0054003801a0af41718002801b0024001c0030036003415882d7250d006e001850308a218a401e846b0162006c20892af011a0ddc6f880790a2a048c1bb8eef0a6e0f145c6401b800a006c00182ed050e077c31b920308c2487c1bc801d23023fd40708816803b077c00d920306aa000c23087eb09ba487c1bc8005006e0a1c31b83f5231a00e400e8ff720023fec2d88e3d116622dc3c78bbd10a651d423c8404803b00e40ef918d006e0a1c31b844101c24d548c5401b801a000c0ef8461003a487c94382b1265a000c230801d243e4a1c00682b126920804228846b03be006c2348130803b077c060400d88c20034001862903be104417582cf08560302006c2bd06e20f6c0ef8bbf000602a43b1845108d60bb401b82870c6e0bac1658461243e032c6638de30f96094480d87f30fe239a440c8793064a15842e680df01c62bb42d785ad108e20fc43b845518b20a94642400388c2010c00e801f00060084158846b001a077c01b8db9050e18dc12a804b188a10ac06985811bf600cc0d683c100ae0e8419f815d0302) (ReplayFast.packedGroup 6 0x9c00c8ac7008e1efc990889d1022016a001c701002e077c1c58015008e000a00ac0191db6228c466803b0a2a005201dc927004d005600b800d004e006400a8ba8802f005c27a801c806b0f24725401d803200042dd8026802f005c00e800d03be010c02c8004803b0074013801927ba000418f933f06e210da00ec01d006a2fa400bc3c90032005c0134035803a009c01a8b29078e012a01ac03b0032009c990801d1366227c46b9273113a0bb410f877325b600041de80ab17b60264372803526d2515c7a89249007d00ee00c8027264200744d988a91092227c46b9273113a0bb410f877315ae00ec04c873b00020ef45ed86e50cfa0f1c594803526d2515c7a8803f8d421a7c5c8403b8032009c990801d007600fc59488fb0097000418f801f803e009a01fc019004e4c8400e89b31362227c939821f25b600041de8bdb25e20464008403b9152212445187bb0032087c0138b6b063a00ec56b806703ee0da495980b500022f7c1de83c70c662f6c9038947165100ee0138b6b1146233426780990bfa01ea00ec019004e005c00e83c9001a308200ec01d078e009c0ef803f00762c3a01fc01d077a006401382ed001a077c0178b6d00770c74014402fa642227c46b9273113a20cc10f87730dca4da4a2b92f11ea2510c92492a7013603ec66f832d101a202c3e388c5024e1a1c00ac01527a1007600c80272642227c46b9273114220a444e821f001a007401d803f005d0046990889f24e6087c008811d25e100fe00c86a527a224f41e380270d7a0ef47ee82ed003237fc01a83c9152100d64198773006900ee1de8019004e4c8444f88d724e62274176821f078e0f2421a80990d4a20cc0068019004e1dcc61089c116622fbc01ad3690dca510ca2b82a51ea219f49538659007d00be0388098803b0034038825d0032009c990889d05da003404c86a5002a00741ca804f056500769f283bd0032009c3b98ad915ba185c15283c915cd005635283d72642227c46b88a111c620a43e7889d0ee60df41a88173077e053c994865901f6171ca578801118a208434483330556515a007d44325e203ec9b4803b0021003600683cd003a049400a8019004e003c00082210aa6227c46b83c1135204a200ec0150032009c0078017985e0002006c0150032009c0078001001a30bc067400f801a009c00c83c7019e0ef4595800f01560f2404c8b3d2a124fba007c027001a0f1c0ef801d01320f2459e800f002e00a62fe8004801f0f1c006800f16360ef4595801d01320f2459e86e50032009c0679427072e07cc9f68677120a382c15e401d803200341e38aa9004e033c0078b1b05e22c3c9ee8b2902720f2459e40158a1e0062007c0190a1e0bb400c800f004e005404c80192736228c466835b113a204400683c7019e2c3c18b805b06e20f240ed8b3c802b003400a83c7019d0056013861900321dcc10f9321062e274444e881111fa09741e38193161d00360068019004e247c00e80190a2600a404c800d002a08540138553113e49cc0d6812925e202ac0e7401d8032144c00683bd002b0bb400c800f8002002c973400d8032085401385130aa622a4424800f001a212c000400d801e00a404c8019042a009c289855311461eec44e88330ee6077c1e483bd015600541c78397002e00149668019042a2b9c56c80fd127a24ec56b8ab7031651040f58591001a0cac04d8076802b06b40148099002a02ac09a83bd07921e0c0078019042a009c2898553113e235c939889d106649a403581f300a600d437281eb254e0afc33b8905240d00561e4805d1771003e0148099001e02ac00780190a2606b401381df026a007429b80151a9e2ee42fe9090803b00a404a4015805e006410a80270a26154c44f886d24e6027c00a8ae7077a200c0c58bfa802b027c2fe8449002a03fc20a80d5003900be0d6802707920ef409285fd0425003e01480990032144c000805f001e00bc025405f804e006461780f4801f000400c80270a2630bc0148099001e00bc092400f8002006410a80270a26154c4548849113e235c3808c09135200f409480290132385408a84c9024a006410a80270a26154c44e888d114222240d681131a3224d410c800e8097000400c8215004e144c2a988a9109230bc0d6800106e204940ec8c09079e012c01e403597f600d4573405d804e006410a85130aa603d40148099113e49cc96d805d00010036031800c80bb06b405583bd1a9e4bc45d5405b8c32015e9e188fc8053006410a80270a26154c45488490052000457680290002006435e85130702015c01e8f9a80af00a400080190d7a085401385130aa622a4424805700164d6a02bc3710002015c21b812280af009c2dd801880530f2401480010032009c2da85bb024900a60d6853700321af4289802703be00a4019c5fd00d100a600c8125013e0ef43db8bfa804f006401380010792008401683bd078e00dc5db8038804f00b400c8777004e00841e680390786240c01b40278052009c01c402987c600cc01e800b005200b400c8e73176e0dc40308037009701749e4402787c600a4013802b003204b411185151cd20dc4844806080671ff400c4029804e133c015402780321ddc016821f0aaa0c64454806d1ce621240ae877707c600b41b88041086e10c40194025826a017a00cc019004a))) (q (ReplayFast.packedGroup 4 0xc00980210ed600440ae800d043a0f8c850839907ce00f400580991bd6010200bc4bf1665005622f8c148023000c00884cd00550046001801300221334573401180061334002800d10462aa2002c00308be0012004c21d07d6210c47188890f9e05149c094cf09aa0364a1b81f900aa01942e1840f0f8648ba002c0030012004401885fd00090046006830b0ed6003410e83e300061334007809900a20f9c42088d7078200dc2e2806e801f132c001400583be0034018831f0009003600184cb001a000c00981250a360542006c003005a004c09281df02a21a540244003800600340a84003803a0f24013800f00320f1c001891f1679003e001801707922ee2001c02703be005c00180230051000e00b8019004e1dcc001809901560f1c1de800f132e266c5638b1b175614640c580110232186a007c00301320e5c1e38027003e0c5c30c802e8007009c00183c7045a0e545be83bd0e8e003c00a8619003e00be4098056803f009c00c88a5006a4c8200ac01700320034013877316362eac28c802f03162ea408b861a801f005c00c821f001a009c18b8b1b17561464a0086e5005e062c2c8889d175203741254003802e006410f8027078e000c76d889d113e20cc939801f062e265c4cd8b1b0a320ef40078baa8007000c1e38701002e) (q (ReplayFast.packedGroup 3 0xe00180131842001e00184cd0006004c003800909961a5409a82648013001400d40078006001400092b10996004c34a800d00120c7400583c716fe4f5c1ca80068017146c00184cb0012155c0ef801300650026001800500024ac41b884cb0132004c010924b078e0ef401c8025006e147c261838d0dca01141914005800a002c006801100061b9c265909e800b002c008800d001e026400283f90011001642387bd000a0034411800a800b000c0098005001a002c18f8b3d009a0052004c011213e02640058775001a0c7c00280030012005a005c011000a00340018013004200e400588470fbe027c053806e8017) (ReplayFast.packedGroup 0 0x1000e01ba000c00700060014000800d078e2cc41de849f17dd)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36877 : (runProg 6 (evenMask 217) (s36877,get4 s36877 0) p36877).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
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
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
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
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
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
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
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
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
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
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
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
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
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
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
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
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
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
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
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
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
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
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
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
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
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
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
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
  intro h26 h38 h68 h86 h88 h90 h94 h100 h102 h104 h106 h108
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u116 := (R u108 (R u104 (R u100 Z1861 100) 104) 108)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36877 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3503,Z6980,(R u1 Z3 1)⟩,⟨(R u79 Z751 79),Z4542,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1729 38),(R (R Z5536 u26 26) u90 90),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R Z2775 u22 22),Z6320,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u65 Z221 65),Z3706,Z7148,(R u65 Z221 65)⟩,⟨Z966,(R (R Z4824 u26 26) u90 90),Z966,Z966⟩,⟨Z2104,Z5828,Z2104,Z2104⟩,⟨Z2986,(R (R Z6534 u98 98) u99 99),Z2986,Z2986⟩⟩,⟨⟨(R u1 Z426 1),Z3882,(R Z7368 u99 99),(R u1 Z426 1)⟩,⟨Z1174,(R Z5040 u106 106),Z1174,Z1174⟩,⟨Z2352,Z6030,Z2352,Z2352⟩,⟨Z3177,Z6695,Z3177,Z3177⟩⟩,⟨⟨(R u108 Z607 108),(R Z4225 u106 106),(R Z7650 u98 98),(R u108 Z607 108)⟩,⟨Z1412,Z5236,Z1412,Z1412⟩,⟨(R u113 Z2534 113),Z6155,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3295 127),(R Z6825 u68 68),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3559,Z7015,(R u65 Z26 65)⟩,⟨(R u15 Z768 15),Z4676,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1897,(R (R (R Z5571 u26 26) u90 90) u106 106),Z1897,Z1897⟩,⟨Z2829,(R (R Z6367 u88 88) u99 99),Z2829,Z2829⟩⟩,⟨⟨(R u38 Z265 38),Z3760,(R Z7185 u116 116),(R u38 Z265 38)⟩,⟨Z983,Z4900,Z983,Z983⟩,⟨Z2144,Z5864,Z2144,Z2144⟩,⟨(R u63 Z3023 63),(R Z6562 u98 98),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z480 u26 26),Z4008,(R Z7451 u98 98),(R Z480 u26 26)⟩,⟨(R Z1203 u22 22),Z5098,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u38 Z2368 38),Z6054,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3215,(R Z6719 u68 68),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z656 79),Z4340,(R (R Z7737 u98 98) u99 99),(R u79 Z656 79)⟩,⟨(R Z1443 u90 90),(R Z5297 u106 106),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u49 Z2551 49),Z6186,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3341,(R (R Z6878 u68 68) u116 116),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3615,Z7052,(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4744 u106 106),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 Z1943 38),(R Z5601 u106 106),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2872,(R Z6411 u98 98),Z2872,Z2872⟩⟩,⟨⟨(R u15 Z318 15),Z3817,(R Z7253 u98 98),(R u15 Z318 15)⟩,⟨Z1037,Z4933,Z1037,Z1037⟩,⟨(R u108 Z2274 108),(R Z5963 u68 68),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3082,(R (R Z6591 u99 99) u116 116),Z3082,Z3082⟩⟩,⟨⟨(R u15 Z517 15),Z4072,(R (R Z7525 u88 88) u98 98),(R u15 Z517 15)⟩,⟨(R Z1285 u90 90),Z5143,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6087,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3244 63),(R Z6747 u68 68),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z704,(R (R (R Z4395 u26 26) u90 90) u106 106),(R (R Z7767 u98 98) u116 116),Z704⟩,⟨(R u94 (R u86 Z1534 86) 94),Z5456,(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R (R Z2645 u99 99) u116 116),(R Z6222 u116 116),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3412,Z6909,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z146,Z3651,Z7110,Z146⟩,⟨Z934,Z4780,Z934,Z934⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z5733 u106 106),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u49 Z2932 49),(R Z6458 u99 99),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z365,Z3859,(R (R Z7310 u88 88) u98 98),Z365⟩,⟨(R u86 Z1112 86),(R (R Z4975 u26 26) u90 90),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2328,(R Z5998 u68 68),Z2328,Z2328⟩,⟨(R u63 Z3126 63),Z6624,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z568,(R (R Z4136 u26 26) u90 90),(R Z7562 u88 88),Z568⟩,⟨Z1381,(R (R Z5208 u26 26) u90 90),Z1381,Z1381⟩,⟨(R u49 Z2509 49),(R Z6115 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3263 127),(R (R Z6783 u68 68) u98 98),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4452,(R Z7837 u116 116),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5514 u26 26) u90 90) u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2731 113),Z6264,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3458,(R Z6947 u88 88),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3519,(R Z6997 u98 98),(R u1 Z8 1)⟩,⟨(R u79 Z755 79),(R Z4624 u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1783,(R (R Z5540 u26 26) u90 90),Z1783,Z1783⟩,⟨Z2790,Z6342,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z232 65),Z3719,Z7159,(R u65 Z232 65)⟩,⟨Z971,(R Z4852 u106 106),Z971,Z971⟩,⟨Z2109,(R Z5844 u106 106),Z2109,Z2109⟩,⟨(R Z2990 u26 26),(R Z6539 u98 98),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z441 65),Z3886,(R Z7395 u116 116),(R u65 Z441 65)⟩,⟨(R Z1180 u88 88),Z5052,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u38 Z2356 38),Z6035,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3198,(R Z6702 u116 116),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z620 15),Z4234,(R (R Z7657 u99 99) u116 116),(R u15 Z620 15)⟩,⟨Z1419,Z5254,Z1419,Z1419⟩,⟨(R u113 Z2538 113),Z6162,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3300 127),(R (R Z6840 u68 68) u98 98),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3575,(R Z7031 u116 116),(R u65 Z30 65)⟩,⟨(R u79 Z788 79),Z4696,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1919 u102 102),(R (R Z5576 u26 26) u90 90),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2841 127),(R Z6379 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u86 Z281 86),Z3764,(R Z7207 u88 88),(R u86 Z281 86)⟩,⟨Z987,(R (R Z4907 u26 26) u90 90),Z987,Z987⟩,⟨Z2154,(R Z5874 u68 68),Z2154,Z2154⟩,⟨(R u63 Z3037 63),(R Z6567 u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z484 u26 26),Z4032,(R (R Z7491 u88 88) u98 98),(R Z484 u26 26)⟩,⟨Z1235,(R (R Z5102 u26 26) u90 90),Z1235,Z1235⟩,⟨Z2384,(R Z6063 u98 98),Z2384,Z2384⟩,⟨(R u94 Z3219 94),(R Z6727 u68 68),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u79 Z660 79),Z4354,(R Z7742 u98 98),(R u79 Z660 79)⟩,⟨Z1465,(R (R Z5418 u26 26) u90 90),Z1465,Z1465⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z6196 u98 98),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3355,(R Z6883 u68 68),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3619,(R Z7082 u88 88),(R u65 Z67 65)⟩,⟨Z864,Z4750,Z864,Z864⟩,⟨(R (R u38 Z1948 38) u40 40),(R Z5632 u106 106),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R Z2883 u40 40),Z6426,(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨(R u79 Z334 79),Z3827,Z7268,(R u79 Z334 79)⟩,⟨(R Z1048 u22 22),Z4954,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u108 Z2278 108),(R (R Z5974 u68 68) u88 88),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R Z3094 u44 44),(R Z6598 u99 99),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z539 79),Z4092,(R (R Z7530 u88 88) u98 98),(R u79 Z539 79)⟩,⟨Z1343,Z5147,Z1343,Z1343⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6092 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3250 127),(R (R Z6754 u68 68) u98 98),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u94 Z709 94),(R (R Z4404 u26 26) u90 90),(R Z7792 u99 99),(R u94 Z709 94)⟩,⟨(R u94 (R u86 Z1541 86) 94),Z5463,(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨Z2665,Z6228,Z2665,Z2665⟩,⟨Z3420,(R Z6918 u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z162,Z3670,Z7116,Z162⟩,⟨Z939,Z4802,Z939,Z939⟩,⟨(R u104 Z2066 104),(R Z5737 u106 106),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u113 Z2947 113),Z6464,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z377 u40 40),Z3864,Z7330,(R Z377 u40 40)⟩,⟨(R u94 (R u86 Z1122 86) 94),Z4980,(R u94 (R u86 Z1122 86) 94),(R u94 (R u86 Z1122 86) 94)⟩,⟨Z2339,(R Z6008 u68 68),Z2339,Z2339⟩,⟨(R u63 Z3138 63),Z6660,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z582,(R Z4164 u106 106),(R Z7566 u88 88),Z582⟩,⟨Z1389,Z5219,Z1389,Z1389⟩,⟨(R u49 Z2515 49),(R Z6130 u98 98),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3267 63),(R (R Z6794 u68 68) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4472,(R Z7841 u116 116),(R u15 Z735 15)⟩,⟨(R Z1630 u30 30),(R (R Z5520 u26 26) u90 90),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u113 Z2743 113),Z6286,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3464,(R Z6955 u88 88),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3536,(R Z7001 u99 99),(R u1 Z18 1)⟩,⟨(R u15 Z760 15),Z4635,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1789 u36 36),(R (R Z5563 u26 26) u90 90),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2800 u102 102),(R Z6354 u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u65 Z239 65),Z3737,Z7168,(R u65 Z239 65)⟩,⟨Z975,Z4857,Z975,Z975⟩,⟨(R Z2130 u106 106),(R Z5849 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3012 u106 106),(R Z6548 u98 98),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z450 65),Z3974,Z7421,(R u65 Z450 65)⟩,⟨Z1189,Z5062,Z1189,Z1189⟩,⟨Z2360,Z6042,Z2360,Z2360⟩,⟨(R Z3203 u30 30),(R Z6707 u116 116),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u15 Z632 15),Z4244,Z7665,(R u15 Z632 15)⟩,⟨Z1428,Z5266,Z1428,Z1428⟩,⟨(R u49 Z2543 49),Z6168,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3319,(R (R Z6846 u68 68) u98 98),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z35,Z3587,(R Z7035 u116 116),Z35⟩,⟨(R u79 Z792 79),Z4716,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u38 Z1929 38),(R (R Z5580 u26 26) u90 90),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u127 Z2850 127),(R (R Z6390 u88 88) u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u86 Z290 86),Z3774,(R Z7214 u88 88),(R u86 Z290 86)⟩,⟨Z998,Z4917,Z998,Z998⟩,⟨Z2189,(R Z5918 u99 99),Z2189,Z2189⟩,⟨(R u127 Z3051 127),(R Z6572 u99 99),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z506 u90 90),Z4048,(R (R Z7502 u88 88) u98 98),(R Z506 u90 90)⟩,⟨(R Z1259 u26 26),(R (R (R Z5108 u26 26) u90 90) u106 106),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2397 u106 106),(R Z6068 u99 99),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u94 Z3223 94),(R Z6731 u68 68),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R Z692 u30 30),(R (R Z4369 u26 26) u90 90),(R Z7747 u98 98),(R Z692 u30 30)⟩,⟨(R u94 Z1478 94),(R (R Z5425 u26 26) u90 90),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2597 49),Z6202,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3375,Z6893,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3637,(R Z7087 u88 88),(R u1 Z89 1)⟩,⟨(R Z888 u26 26),Z4764,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z1999 u40 40),Z5650,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u104 Z2899 104),(R Z6438 u116 116),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u79 Z343 79),Z3831,Z7282,(R u79 Z343 79)⟩,⟨(R u86 Z1057 86),Z4962,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u108 (R Z2291 u106 106) 108),(R Z5983 u68 68),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨(R u108 Z3107 108),Z6614,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z550 79),Z4104,(R Z7540 u88 88),(R u79 Z550 79)⟩,⟨Z1364,(R Z5174 u106 106),Z1364,Z1364⟩,⟨(R Z2477 u44 44),Z6098,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3254 127),(R Z6763 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u94 Z714 94),(R (R Z4414 u26 26) u90 90),(R Z7805 u116 116),(R u94 Z714 94)⟩,⟨Z1553,(R Z5493 u106 106),Z1553,Z1553⟩,⟨(R Z2672 u36 36),(R Z6238 u88 88),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3437,(R Z6923 u99 99),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3680,(R Z7131 u98 98),(R Z166 u36 36)⟩,⟨Z949,(R (R Z4814 u26 26) u90 90),Z949,Z949⟩,⟨(R u104 Z2076 104),Z5747,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u113 Z2956 113),Z6479,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u104 Z394 104),Z3874,Z7339,(R u104 Z394 104)⟩,⟨Z1132,Z4991,Z1132,Z1132⟩,⟨Z2343,(R (R Z6018 u68 68) u116 116),Z2343,Z2343⟩,⟨(R u127 Z3153 127),Z6667,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4188,(R Z7595 u98 98),(R Z589 u44 44)⟩,⟨Z1394,(R (R Z5227 u26 26) u90 90),Z1394,Z1394⟩,⟨(R u113 Z2526 113),(R Z6135 u99 99),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3271 63),(R (R Z6804 u68 68) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4500,Z7851,(R u79 Z743 79)⟩,⟨(R Z1657 u88 88),(R (R Z5526 u26 26) u90 90),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2753,Z6298,Z2753,Z2753⟩,⟨Z3489,(R Z6961 u98 98),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3547,(R Z7008 u99 99),(R u65 Z22 65)⟩,⟨(R u15 Z764 15),(R Z4656 u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u38 Z1874 38),(R (R (R Z5567 u26 26) u90 90) u106 106),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u63 Z2815 63),(R (R Z6362 u88 88) u98 98),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u38 Z256 38),Z3742,Z7172,(R u38 Z256 38)⟩,⟨Z979,(R Z4886 u106 106),Z979,Z979⟩,⟨Z2135,Z5857,Z2135,Z2135⟩,⟨(R (R Z3016 u90 90) u106 106),(R (R Z6557 u98 98) u116 116),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z460,(R (R Z3993 u26 26) u90 90),(R Z7431 u116 116),Z460⟩,⟨Z1199,Z5072,Z1199,Z1199⟩,⟨Z2364,(R Z6048 u88 88),Z2364,Z2364⟩,⟨Z3211,(R Z6714 u68 68),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4314 u26 26) u90 90),Z7684,(R u79 Z645 79)⟩,⟨Z1439,(R Z5293 u106 106),Z1439,Z1439⟩,⟨(R u49 Z2547 49),(R Z6178 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3325,(R Z6862 u68 68),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3595,Z7047,(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4736,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1933 38),(R (R Z5584 u26 26) u90 90),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2860,(R Z6398 u88 88),Z2860,Z2860⟩⟩,⟨⟨(R u15 Z308 15),Z3800,(R Z7235 u116 116),(R u15 Z308 15)⟩,⟨(R (R Z1020 u68 68) u116 116),Z4924,(R (R Z1020 u68 68) u116 116),(R (R Z1020 u68 68) u116 116)⟩,⟨(R u108 Z2218 108),(R Z5956 u68 68),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3063 127),(R Z6586 u99 99),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4064,(R Z7510 u88 88),(R (R Z510 u90 90) u106 106)⟩,⟨Z1277,(R (R Z5112 u26 26) u90 90),Z1277,Z1277⟩,⟨Z2401,Z6078,Z2401,Z2401⟩,⟨(R u63 Z3237 63),(R Z6742 u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z696 u30 30),(R (R Z4377 u26 26) u90 90),(R (R Z7763 u98 98) u116 116),(R Z696 u30 30)⟩,⟨Z1491,(R (R Z5430 u26 26) u90 90),Z1491,Z1491⟩,⟨(R u49 Z2609 49),Z6212,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3393,Z6899,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3644,(R Z7093 u88 88),(R u1 Z104 1)⟩,⟨(R u86 Z909 86),(R (R Z4770 u26 26) u90 90),(R u86 Z909 86),(R u86 Z909 86)⟩,⟨(R u104 Z2007 104),Z5683,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u49 Z2921 49),Z6446,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z353,Z3848,(R Z7290 u116 116),Z353⟩,⟨(R u86 Z1108 86),(R (R Z4967 u26 26) u90 90),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2318,(R (R Z5992 u68 68) u98 98),Z2318,Z2318⟩,⟨(R u108 Z3116 108),(R Z6619 u116 116),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z557 79),Z4122,(R Z7553 u88 88),(R u79 Z557 79)⟩,⟨Z1370,Z5183,Z1370,Z1370⟩,⟨(R u108 Z2493 108),Z6103,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 Z3259 127),(R Z6775 u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z719,Z4424,Z7814,Z719⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5505,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2706 49),(R Z6254 u98 98),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3452,(R Z6936 u98 98),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3697,(R Z7136 u98 98),(R u1 Z206 1)⟩,⟨Z960,(R (R Z4820 u26 26) u90 90),Z960,Z960⟩,⟨Z2086,Z5751,Z2086,Z2086⟩,⟨Z2968,Z6486,Z2968,Z2968⟩⟩,⟨⟨(R u1 Z411 1),Z3878,(R Z7356 u98 98),(R u1 Z411 1)⟩,⟨Z1155,Z5010,Z1155,Z1155⟩,⟨Z2348,(R Z6024 u68 68),Z2348,Z2348⟩,⟨(R u127 Z3164 127),(R Z6690 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4200 u26 26) u90 90),(R Z7644 u98 98),(R u108 Z595 108)⟩,⟨Z1402,(R (R Z5231 u26 26) u90 90),Z1402,Z1402⟩,⟨(R u113 Z2530 113),Z6140,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3291 127),(R Z6817 u68 68),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4532,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5530 u26 26) u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2764,(R Z6312 u98 98),Z2764,Z2764⟩,⟨Z3496,Z6974,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3505,(R (R Z6992 u98 98) u99 99),(R u1 Z4 1)⟩,⟨(R u79 Z752 79),Z4544,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u38 Z1730 38),(R (R Z5537 u26 26) u90 90),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨Z2781,Z6334,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z225 65),Z3707,(R Z7149 u116 116),(R u65 Z225 65)⟩,⟨Z967,(R (R Z4825 u26 26) u90 90),Z967,Z967⟩,⟨Z2105,Z5833,Z2105,Z2105⟩,⟨(R Z2987 u26 26),(R (R Z6535 u98 98) u99 99),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z434 65),Z3883,Z7387,(R u65 Z434 65)⟩,⟨(R Z1176 u88 88),Z5047,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u38 Z2353 38),Z6031,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3182,Z6696,Z3182,Z3182⟩⟩,⟨⟨(R u108 Z610 108),(R Z4226 u106 106),(R Z7651 u98 98),(R u108 Z610 108)⟩,⟨Z1413,(R Z5240 u106 106),Z1413,Z1413⟩,⟨(R u113 Z2535 113),Z6156,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3297 127),(R (R Z6826 u68 68) u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3560,Z7023,(R u65 Z27 65)⟩,⟨(R u79 Z785 79),Z4680,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1911,(R (R Z5572 u26 26) u90 90),Z1911,Z1911⟩,⟨(R u127 Z2834 127),(R (R Z6368 u88 88) u99 99),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z268 u22 22),Z3761,(R Z7202 u88 88),(R Z268 u22 22)⟩,⟨Z984,Z4903,Z984,Z984⟩,⟨Z2145,Z5865,Z2145,Z2145⟩,⟨(R u63 Z3024 63),(R Z6563 u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z481,Z4020,Z7477,Z481⟩,⟨(R Z1204 u22 22),Z5099,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2371,Z6055,Z2371,Z2371⟩,⟨(R u94 Z3216 94),(R (R Z6721 u68 68) u98 98),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4344 u106 106),(R (R (R Z7738 u98 98) u99 99) u116 116),(R u79 Z657 79)⟩,⟨(R Z1444 u90 90),Z5307,(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R u113 Z2572 113),Z6187,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3351,(R Z6879 u68 68),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3616,(R Z7058 u98 98),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4746,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1944 38),Z5603,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2874,(R Z6412 u98 98),Z2874,Z2874⟩⟩,⟨⟨(R u15 Z320 15),Z3820,(R (R Z7254 u98 98) u116 116),(R u15 Z320 15)⟩,⟨Z1038,Z4935,Z1038,Z1038⟩,⟨(R u108 Z2275 108),(R Z5964 u68 68),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3086,(R Z6594 u99 99),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z518 15),Z4076,(R (R Z7527 u88 88) u98 98),(R u15 Z518 15)⟩,⟨(R Z1286 u90 90),Z5144,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6088,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3247 63),(R Z6748 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u94 Z705 94),(R (R (R Z4396 u26 26) u90 90) u106 106),(R Z7768 u98 98),(R u94 Z705 94)⟩,⟨(R u94 (R u86 Z1535 86) 94),(R Z5457 u106 106),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨Z2652,(R Z6223 u116 116),Z2652,Z2652⟩,⟨Z3413,Z6913,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z147,Z3661,Z7112,Z147⟩,⟨Z935,Z4781,Z935,Z935⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z5734 u106 106),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u113 Z2940 113),(R Z6459 u99 99),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z370,Z3860,(R (R Z7311 u88 88) u99 99),Z370⟩,⟨(R u94 (R u86 Z1119 86) 94),(R (R Z4976 u26 26) u90 90),(R u94 (R u86 Z1119 86) 94),(R u94 (R u86 Z1119 86) 94)⟩,⟨Z2329,(R Z6000 u68 68),Z2329,Z2329⟩,⟨(R u63 Z3127 63),Z6626,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z573,Z4144,(R Z7563 u88 88),Z573⟩,⟨Z1382,Z5211,Z1382,Z1382⟩,⟨(R u49 Z2510 49),Z6118,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3264,(R Z6785 u68 68),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z731 15),Z4456,Z7838,(R u15 Z731 15)⟩,⟨Z1606,(R (R Z5517 u26 26) u90 90),Z1606,Z1606⟩,⟨(R u113 Z2732 113),Z6272,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3460,(R (R Z6949 u88 88) u98 98),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3522,(R (R Z6998 u98 98) u116 116),(R u1 Z9 1)⟩,⟨(R u79 Z757 79),Z4628,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1786 u36 36),(R (R Z5541 u26 26) u90 90),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u86 Z2792 86),Z6344,(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R u65 Z233 65),Z3722,(R Z7160 u116 116),(R u65 Z233 65)⟩,⟨Z972,Z4853,Z972,Z972⟩,⟨Z2121,(R Z5846 u106 106),Z2121,Z2121⟩,⟨(R Z2991 u26 26),(R Z6540 u98 98),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z3918 u26 26) u90 90),(R (R Z7401 u88 88) u98 98),(R u65 Z446 65)⟩,⟨Z1181,Z5053,Z1181,Z1181⟩,⟨(R u38 Z2357 38),Z6036,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R Z3199 u30 30),(R Z6703 u116 116),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u15 Z621 15),Z4236,(R Z7658 u99 99),(R u15 Z621 15)⟩,⟨Z1425,(R Z5261 u106 106),Z1425,Z1425⟩,⟨(R u113 Z2540 113),Z6163,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3316,(R (R Z6842 u68 68) u98 98),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3578,Z7032,(R u65 Z31 65)⟩,⟨(R u79 Z789 79),Z4700,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z1920 u102 102),(R (R Z5577 u26 26) u90 90),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2846 127),(R Z6380 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z284,Z3765,(R Z7211 u88 88),Z284⟩,⟨Z988,Z4910,Z988,Z988⟩,⟨Z2155,Z5886,Z2155,Z2155⟩,⟨(R u127 Z3045 127),(R Z6568 u98 98),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z485 u26 26),Z4036,(R Z7497 u88 88),(R Z485 u26 26)⟩,⟨Z1247,(R (R Z5103 u26 26) u90 90),Z1247,Z1247⟩,⟨Z2390,(R Z6064 u98 98),Z2390,Z2390⟩,⟨Z3220,(R (R Z6728 u68 68) u116 116),Z3220,Z3220⟩⟩,⟨⟨Z669,Z4356,(R Z7744 u98 98),Z669⟩,⟨(R Z1468 u30 30),(R (R Z5419 u26 26) u90 90),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨Z2594,(R Z6198 u99 99),Z2594,Z2594⟩,⟨Z3357,(R Z6887 u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3620,(R Z7083 u88 88),(R u65 Z69 65)⟩,⟨(R (R Z885 u22 22) u26 26),Z4751,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R (R u38 Z1950 38) u40 40),(R Z5634 u106 106),(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R Z2884 u40 40),Z6434,(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R u79 Z335 79),Z3828,(R Z7269 u116 116),(R u79 Z335 79)⟩,⟨(R u86 Z1051 86),Z4955,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u108 (R u100 Z2285 100) 108),(R (R Z5976 u68 68) u88 88),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R Z3096 u44 44),(R Z6599 u99 99),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4096 u106 106),(R (R Z7535 u88 88) u99 99),(R u79 Z543 79)⟩,⟨Z1355,Z5166,Z1355,Z1355⟩,⟨Z2454,Z6094,Z2454,Z2454⟩,⟨(R u127 Z3251 127),(R Z6760 u68 68),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u94 Z711 94),(R (R Z4408 u26 26) u90 90),(R Z7793 u99 99),(R u94 Z711 94)⟩,⟨(R u94 Z1542 94),Z5484,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R Z2668 u36 36),Z6230,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3432,Z6919,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3671,Z7117,(R Z163 u36 36)⟩,⟨Z940,(R Z4806 u106 106),Z940,Z940⟩,⟨(R u104 (R u100 Z2073 100) 104),Z5739,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u113 Z2952 113),Z6470,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z378 u40 40),Z3866,(R Z7333 u98 98),(R Z378 u40 40)⟩,⟨(R (R u86 Z1125 86) u88 88),(R Z4984 u106 106),(R (R u86 Z1125 86) u88 88),(R (R u86 Z1125 86) u88 88)⟩,⟨Z2340,(R Z6014 u68 68),Z2340,Z2340⟩,⟨(R u63 Z3140 63),(R Z6662 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z586,Z4172,(R (R Z7588 u98 98) u99 99),Z586⟩,⟨Z1390,(R (R Z5222 u26 26) u90 90),Z1390,Z1390⟩,⟨(R u49 Z2518 49),(R Z6131 u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3268 63),(R (R (R Z6796 u68 68) u88 88) u98 98),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4488 u106 106),Z7842,(R u15 Z737 15)⟩,⟨Z1631,(R (R Z5521 u26 26) u90 90),Z1631,Z1631⟩,⟨(R u113 Z2744 113),Z6288,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3465,(R (R Z6956 u88 88) u116 116),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3542,(R Z7003 u99 99),(R u65 Z19 65)⟩,⟨(R u15 Z761 15),Z4636,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1791,(R (R Z5564 u26 26) u90 90),Z1791,Z1791⟩,⟨Z2806,(R Z6355 u88 88),Z2806,Z2806⟩⟩,⟨⟨Z247,Z3738,Z7169,Z247⟩,⟨Z976,Z4877,Z976,Z976⟩,⟨(R Z2131 u106 106),(R Z5850 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3013 u90 90),(R Z6554 u98 98),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z452 65),Z3976,(R Z7424 u98 98),(R u65 Z452 65)⟩,⟨Z1190,(R Z5066 u106 106),Z1190,Z1190⟩,⟨Z2361,Z6043,Z2361,Z2361⟩,⟨Z3208,Z6710,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z633 15),Z4246,Z7677,(R u15 Z633 15)⟩,⟨Z1429,Z5267,Z1429,Z1429⟩,⟨(R u49 Z2544 49),Z6170,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3320,(R (R Z6847 u68 68) u98 98),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3589,Z7036,(R u1 Z36 1)⟩,⟨(R u79 Z793 79),Z4720,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z1930 38),(R (R Z5581 u26 26) u90 90),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u127 Z2852 127),(R (R Z6391 u88 88) u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z295 u102 102),Z3793,Z7223,(R Z295 u102 102)⟩,⟨(R (R Z1017 u68 68) u88 88),Z4918,(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨Z2203,Z5951,Z2203,Z2203⟩,⟨(R u127 Z3056 127),(R Z6578 u99 99),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z507 u106 106),Z4054,(R Z7504 u88 88),(R Z507 u106 106)⟩,⟨(R Z1260 u26 26),(R (R Z5109 u26 26) u90 90),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2398 u102 102),Z6070,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3224,(R (R Z6734 u68 68) u88 88),Z3224,Z3224⟩⟩,⟨⟨Z693,(R (R Z4371 u26 26) u90 90),(R Z7755 u98 98),Z693⟩,⟨(R u94 Z1479 94),(R (R Z5427 u26 26) u90 90),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2598 49),Z6204,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3376,Z6895,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3639,(R Z7089 u88 88),(R u1 Z91 1)⟩,⟨(R (R Z889 u22 22) u26 26),Z4766,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R Z2001 u40 40),Z5655,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2907 u88 88) u116 116),Z6442,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u79 Z344 79),Z3832,(R Z7287 u116 116),(R u79 Z344 79)⟩,⟨(R u86 Z1058 86),Z4964,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2295,(R Z5984 u68 68),Z2295,Z2295⟩,⟨(R u108 Z3109 108),Z6615,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z551 79),Z4108,(R Z7542 u88 88),(R u79 Z551 79)⟩,⟨Z1366,(R Z5175 u106 106),Z1366,Z1366⟩,⟨(R Z2478 u40 40),Z6099,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3256 127),(R (R Z6765 u68 68) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z715,(R (R Z4415 u26 26) u90 90),Z7807,Z715⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5500,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2673 u36 36),Z6244,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3439,(R Z6929 u116 116),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3682,(R Z7133 u98 98),(R Z167 u36 36)⟩,⟨Z950,(R (R Z4815 u26 26) u90 90),Z950,Z950⟩,⟨(R u104 (R Z2080 u102 102) 104),Z5748,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u113 Z2958 113),Z6480,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3875,(R Z7340 u116 116),(R (R Z400 u68 68) u88 88)⟩,⟨Z1148,Z5004,Z1148,Z1148⟩,⟨Z2344,(R (R Z6019 u68 68) u116 116),Z2344,Z2344⟩,⟨(R u127 Z3154 127),Z6668,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4194,Z7629,(R Z590 u44 44)⟩,⟨Z1399,(R (R (R Z5228 u26 26) u90 90) u106 106),Z1399,Z1399⟩,⟨(R u113 Z2527 113),(R Z6136 u99 99),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3272 63),(R (R Z6805 u68 68) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4512,(R Z7852 u116 116),(R u79 Z744 79)⟩,⟨Z1659,(R (R Z5527 u26 26) u90 90),Z1659,Z1659⟩,⟨Z2755,Z6302,Z2755,Z2755⟩,⟨Z3491,(R Z6968 u116 116),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3550,Z7012,(R u65 Z23 65)⟩,⟨(R u15 Z765 15),(R Z4660 u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z1875 38),(R (R (R Z5568 u26 26) u90 90) u106 106),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u63 Z2820 63),(R (R Z6363 u88 88) u98 98),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z258,Z3756,(R Z7174 u88 88),Z258⟩,⟨Z980,Z4890,Z980,Z980⟩,⟨Z2141,Z5859,Z2141,Z2141⟩,⟨(R (R Z3017 u90 90) u106 106),(R (R Z6558 u98 98) u116 116),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨Z463,(R (R Z3996 u26 26) u90 90),Z7432,Z463⟩,⟨Z1200,(R (R Z5088 u26 26) u90 90),Z1200,Z1200⟩,⟨(R u38 Z2365 38),Z6050,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u94 Z3212 94),(R Z6715 u68 68),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4315 u26 26) u90 90),(R Z7685 u116 116),(R u79 Z646 79)⟩,⟨Z1440,(R Z5294 u106 106),Z1440,Z1440⟩,⟨(R u49 Z2548 49),(R Z6179 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3327,(R Z6870 u68 68),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3596,Z7049,(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4737 u26 26) u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1934 38),(R (R Z5585 u26 26) u90 90),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2863,(R Z6399 u88 88),Z2863,Z2863⟩⟩,⟨⟨(R u15 Z309 15),Z3810,Z7236,(R u15 Z309 15)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),Z4926,(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨(R u108 Z2219 108),(R Z5958 u68 68),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3068,(R Z6587 u99 99),Z3068,Z3068⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R (R Z4065 u26 26) u90 90),(R Z7511 u88 88),(R (R Z511 u90 90) u106 106)⟩,⟨Z1280,(R (R Z5113 u26 26) u90 90),Z1280,Z1280⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6079,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3238 63),(R Z6744 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z697 u30 30),(R (R Z4379 u26 26) u90 90),(R Z7764 u98 98),(R Z697 u30 30)⟩,⟨Z1499,Z5432,Z1499,Z1499⟩,⟨(R u49 Z2610 49),Z6218,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3395,Z6900,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3645,(R Z7094 u88 88),(R u65 Z126 65)⟩,⟨(R Z914 u90 90),Z4772,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u104 Z2013 104),(R Z5689 u106 106),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u49 Z2927 49),(R Z6454 u98 98),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z354,Z3849,(R Z7291 u116 116),Z354⟩,⟨(R u86 Z1109 86),(R (R Z4968 u26 26) u90 90),(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨Z2319,(R (R Z5994 u68 68) u99 99),Z2319,Z2319⟩,⟨(R Z3119 u116 116),(R Z6620 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z562,Z4132,(R Z7555 u88 88),Z562⟩,⟨Z1371,Z5186,Z1371,Z1371⟩,⟨(R u104 Z2494 104),Z6106,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3260 127),(R (R Z6776 u68 68) u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4428,(R Z7815 u116 116),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5509 u26 26) u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2707 49),(R Z6255 u98 98),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3454,Z6938,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3699,(R Z7139 u99 99),(R u1 Z211 1)⟩,⟨Z961,(R (R Z4821 u26 26) u90 90),Z961,Z961⟩,⟨Z2087,(R Z5819 u106 106),Z2087,Z2087⟩,⟨Z2971,Z6487,Z2971,Z2971⟩⟩,⟨⟨(R u1 Z414 1),Z3879,(R (R Z7359 u98 98) u116 116),(R u1 Z414 1)⟩,⟨Z1167,Z5011,Z1167,Z1167⟩,⟨Z2349,(R Z6026 u68 68),Z2349,Z2349⟩,⟨(R u127 Z3165 127),(R Z6691 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u108 Z601 108),Z4206,(R Z7646 u98 98),(R u108 Z601 108)⟩,⟨Z1403,(R (R Z5232 u26 26) u90 90),Z1403,Z1403⟩,⟨(R u113 Z2531 113),Z6146,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3292 127),(R (R Z6819 u68 68) u98 98),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4536,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5531 u26 26) u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u38 Z2765 38),(R Z6314 u99 99),(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3498,Z6976,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3506,(R Z6993 u98 98),(R u1 Z5 1)⟩,⟨(R u79 Z753 79),Z4548,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1736 u36 36),(R (R Z5538 u26 26) u90 90),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u86 Z2783 86),Z6336,(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u65 Z226 65),Z3716,Z7150,(R u65 Z226 65)⟩,⟨Z969,(R Z4831 u106 106),Z969,Z969⟩,⟨Z2107,Z5834,Z2107,Z2107⟩,⟨(R Z2988 u26 26),(R (R Z6536 u98 98) u99 99),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u65 Z437 65),Z3884,(R Z7392 u116 116),(R u65 Z437 65)⟩,⟨(R Z1177 u88 88),Z5050,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2354,Z6032,Z2354,Z2354⟩,⟨Z3188,Z6698,Z3188,Z3188⟩⟩,⟨⟨(R Z612 u68 68),(R Z4228 u106 106),(R Z7652 u99 99),(R Z612 u68 68)⟩,⟨Z1414,Z5245,Z1414,Z1414⟩,⟨(R u113 Z2536 113),(R Z6158 u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3298 127),(R Z6827 u68 68),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3561,(R Z7024 u116 116),(R u65 Z28 65)⟩,⟨(R u79 Z786 79),Z4684,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1917,(R (R Z5573 u26 26) u90 90),Z1917,Z1917⟩,⟨(R u127 Z2837 127),(R Z6370 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z275,Z3762,(R Z7203 u88 88),Z275⟩,⟨Z985,Z4904,Z985,Z985⟩,⟨Z2146,Z5867,Z2146,Z2146⟩,⟨(R u63 Z3025 63),(R Z6564 u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4024 u106 106),Z7485,(R Z482 u26 26)⟩,⟨(R Z1205 u22 22),Z5100,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2377,Z6056,Z2377,Z2377⟩,⟨Z3217,(R Z6723 u68 68),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z658 79),Z4348,(R (R Z7739 u98 98) u99 99),(R u79 Z658 79)⟩,⟨(R Z1446 u90 90),Z5308,(R Z1446 u90 90),(R Z1446 u90 90)⟩,⟨(R u113 Z2574 113),(R Z6194 u98 98),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3352,(R Z6880 u68 68),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3617,Z7062,(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4747,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R u38 Z1945 38) u40 40),Z5606,(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨(R Z2880 u40 40),(R Z6414 u99 99),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u79 Z328 79),Z3823,(R Z7255 u98 98),(R u79 Z328 79)⟩,⟨(R Z1045 u22 22),Z4936,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z5966 u68 68),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R Z3092 u44 44),(R Z6595 u99 99),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z519 15),Z4078,(R (R (R Z7528 u88 88) u98 98) u116 116),(R u15 Z519 15)⟩,⟨Z1287,Z5145,Z1287,Z1287⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6090 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3248 127),(R (R Z6750 u68 68) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u94 Z707 94),(R (R Z4400 u26 26) u90 90),(R Z7783 u99 99),(R u94 Z707 94)⟩,⟨(R u94 Z1536 94),Z5460,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2656,Z6226,Z2656,Z2656⟩,⟨Z3417,(R Z6914 u116 116),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z152,Z3663,Z7114,Z152⟩,⟨Z937,Z4783,Z937,Z937⟩,⟨(R u104 Z2064 104),(R Z5735 u106 106),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u113 Z2943 113),(R Z6460 u99 99),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z375 u40 40),Z3861,(R (R Z7317 u88 88) u116 116),(R Z375 u40 40)⟩,⟨(R u94 (R u86 Z1120 86) 94),(R (R Z4977 u26 26) u90 90),(R u94 (R u86 Z1120 86) 94),(R u94 (R u86 Z1120 86) 94)⟩,⟨Z2330,(R Z6006 u68 68),Z2330,Z2330⟩,⟨(R u63 Z3128 63),Z6628,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z576,Z4148,(R (R Z7564 u88 88) u116 116),Z576⟩,⟨Z1387,(R Z5215 u106 106),Z1387,Z1387⟩,⟨(R u49 Z2511 49),Z6119,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3265 63),(R Z6789 u68 68),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4460,Z7839,(R u15 Z732 15)⟩,⟨(R Z1627 u30 30),(R (R Z5518 u26 26) u90 90),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u113 Z2738 113),Z6280,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3462,(R Z6951 u88 88),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3524,(R Z6999 u98 98),(R u1 Z10 1)⟩,⟨Z758,Z4632,Z758,Z758⟩,⟨(R Z1787 u36 36),(R (R (R Z5559 u26 26) u90 90) u106 106),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u86 Z2794 86),Z6346,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u65 Z237 65),Z3733,Z7162,(R u65 Z237 65)⟩,⟨Z973,Z4855,Z973,Z973⟩,⟨Z2122,(R Z5847 u106 106),Z2122,Z2122⟩,⟨Z2992,(R Z6546 u98 98),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z447 65),Z3922,(R Z7403 u88 88),(R u65 Z447 65)⟩,⟨Z1187,Z5058,Z1187,Z1187⟩,⟨Z2358,Z6038,Z2358,Z2358⟩,⟨(R Z3200 u30 30),(R Z6704 u116 116),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u15 Z622 15),Z4240,Z7663,(R u15 Z622 15)⟩,⟨Z1426,Z5264,Z1426,Z1426⟩,⟨Z2541,Z6164,Z2541,Z2541⟩,⟨Z3317,(R (R Z6844 u68 68) u98 98),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3579,Z7033,(R u65 Z32 65)⟩,⟨(R u79 Z790 79),Z4708,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z1922 u102 102),(R (R Z5578 u26 26) u90 90),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2847 127),(R Z6386 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u86 Z285 86),Z3767,(R (R Z7212 u88 88) u116 116),(R u86 Z285 86)⟩,⟨Z989,(R Z4914 u106 106),Z989,Z989⟩,⟨Z2156,Z5887,Z2156,Z2156⟩,⟨(R u127 Z3049 127),(R Z6570 u99 99),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z486,Z4040,(R (R Z7498 u88 88) u116 116),Z486⟩,⟨Z1248,(R (R Z5104 u26 26) u90 90),Z1248,Z1248⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z6066 u99 99),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u94 Z3221 94),(R Z6729 u68 68),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨Z671,Z4360,(R (R Z7745 u98 98) u116 116),Z671⟩,⟨(R Z1470 u30 30),(R (R Z5420 u26 26) u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2595 49),(R Z6199 u99 99),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3359,Z6889,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3632,(R (R Z7085 u88 88) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨(R (R Z886 u22 22) u26 26),(R (R Z4754 u26 26) u90 90),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z1977,Z5640,Z1977,Z1977⟩,⟨(R Z2885 u40 40),Z6435,(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R u79 Z340 79),Z3829,Z7270,(R u79 Z340 79)⟩,⟨(R u86 Z1052 86),Z4958,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u108 (R u100 Z2286 100) 108),(R Z5978 u68 68),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u108 Z3100 108),(R Z6600 u99 99),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z544 79),Z4098,(R (R Z7537 u88 88) u99 99),(R u79 Z544 79)⟩,⟨Z1356,Z5168,Z1356,Z1356⟩,⟨(R (R Z2475 u40 40) u44 44),Z6095,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3252 127),(R (R Z6761 u68 68) u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z712,(R (R Z4412 u26 26) u90 90),(R Z7796 u99 99),Z712⟩,⟨(R u94 (R u86 Z1546 86) 94),(R Z5490 u106 106),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R Z2670 u36 36),Z6231,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3433,Z6920,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3672,(R (R Z7128 u98 98) u99 99),(R Z164 u36 36)⟩,⟨Z941,Z4810,Z941,Z941⟩,⟨(R u104 (R u100 Z2074 100) 104),Z5741,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u113 Z2953 113),Z6472,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z379 u40 40),Z3868,(R Z7334 u99 99),(R Z379 u40 40)⟩,⟨Z1129,Z4988,Z1129,Z1129⟩,⟨Z2341,(R Z6015 u68 68),Z2341,Z2341⟩,⟨(R u127 Z3151 127),(R Z6663 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4176,(R Z7589 u98 98),(R Z587 u44 44)⟩,⟨Z1392,(R (R Z5223 u26 26) u90 90),Z1392,Z1392⟩,⟨(R u49 Z2524 49),(R Z6132 u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3269 63),(R (R Z6802 u68 68) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4492,(R Z7849 u116 116),(R u15 Z741 15)⟩,⟨(R u94 Z1644 94),(R (R Z5524 u26 26) u90 90),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u113 Z2745 113),Z6290,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3467,(R Z6957 u88 88),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3545,(R Z7005 u99 99),(R u65 Z20 65)⟩,⟨(R u15 Z762 15),Z4640,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1871,(R (R Z5565 u26 26) u90 90),Z1871,Z1871⟩,⟨(R u63 Z2811 63),(R Z6356 u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z249,Z3739,(R Z7170 u116 116),Z249⟩,⟨Z977,Z4879,Z977,Z977⟩,⟨(R Z2133 u106 106),(R Z5851 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z6555 u98 98),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨Z455,Z3984,Z7426,Z455⟩,⟨Z1191,Z5069,Z1191,Z1191⟩,⟨(R u38 Z2362 38),Z6044,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3209,Z6711,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z634 15),Z4252,(R Z7682 u116 116),(R u15 Z634 15)⟩,⟨Z1437,(R Z5285 u106 106),Z1437,Z1437⟩,⟨(R u49 Z2545 49),Z6172,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3323,(R Z6859 u68 68),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3591,(R Z7039 u88 88),(R u1 Z37 1)⟩,⟨(R u79 Z794 79),Z4724,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u38 Z1931 38),(R (R Z5582 u26 26) u90 90),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2855,(R Z6394 u88 88),Z2855,Z2855⟩⟩,⟨⟨Z300,Z3794,(R Z7228 u98 98),Z300⟩,⟨(R (R Z1018 u88 88) u116 116),Z4920,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨(R Z2212 u44 44),(R Z5954 u68 68),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3057 127),(R Z6579 u99 99),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z4056,(R Z7508 u88 88),(R (R Z508 u90 90) u106 106)⟩,⟨Z1273,(R (R Z5110 u26 26) u90 90),Z1273,Z1273⟩,⟨(R (R Z2399 u102 102) u106 106),Z6071,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3234 63),(R Z6736 u68 68),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z4372 u26 26) u90 90),(R (R Z7756 u98 98) u116 116),(R Z694 u30 30)⟩,⟨(R u94 Z1480 94),(R (R Z5428 u26 26) u90 90),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2606 49),Z6210,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3378,Z6897,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3641,(R Z7091 u88 88),(R u1 Z92 1)⟩,⟨(R u86 Z902 86),Z4767,(R u86 Z902 86),(R u86 Z902 86)⟩,⟨(R Z2002 u40 40),(R Z5656 u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2912,Z6443,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z346 79),Z3842,Z7288,(R u79 Z346 79)⟩,⟨Z1075,Z4965,Z1075,Z1075⟩,⟨Z2300,(R (R Z5990 u68 68) u98 98),Z2300,Z2300⟩,⟨Z3110,Z6616,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z555 79),Z4112,(R Z7544 u88 88),(R u79 Z555 79)⟩,⟨Z1367,(R Z5177 u106 106),Z1367,Z1367⟩,⟨(R (R Z2479 u40 40) u44 44),Z6100,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3257 127),(R Z6767 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u94 Z716 94),(R (R Z4416 u26 26) u90 90),(R Z7812 u116 116),(R u94 Z716 94)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5503,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2700,Z6246,Z2700,Z2700⟩,⟨Z3449,Z6930,Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z194,Z3684,(R (R Z7134 u98 98) u116 116),Z194⟩,⟨Z951,(R (R Z4818 u26 26) u90 90),Z951,Z951⟩,⟨Z2083,Z5749,Z2083,Z2083⟩,⟨Z2961,(R Z6482 u116 116),Z2961,Z2961⟩⟩,⟨⟨Z406,Z3876,Z7341,Z406⟩,⟨Z1153,Z5007,Z1153,Z1153⟩,⟨Z2345,(R Z6022 u68 68),Z2345,Z2345⟩,⟨(R u127 Z3162 127),Z6670,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z591 u44 44),Z4196,(R Z7630 u116 116),(R Z591 u44 44)⟩,⟨Z1400,(R (R Z5229 u26 26) u90 90),Z1400,Z1400⟩,⟨(R u113 Z2528 113),Z6138,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3273 63),(R (R Z6808 u68 68) u98 98),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4524,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5528 u26 26) u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u38 Z2756 38),(R Z6310 u98 98),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3493,(R Z6972 u98 98),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3553,(R Z7013 u116 116),(R u65 Z24 65)⟩,⟨(R u15 Z766 15),(R Z4664 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u38 Z1879 38),(R (R (R Z5569 u26 26) u90 90) u106 106),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u63 Z2823 63),(R (R Z6364 u88 88) u98 98),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u38 Z260 38),Z3758,Z7176,(R u38 Z260 38)⟩,⟨Z981,Z4898,Z981,Z981⟩,⟨Z2142,Z5860,Z2142,Z2142⟩,⟨Z3018,(R (R Z6559 u98 98) u116 116),Z3018,Z3018⟩⟩,⟨⟨Z470,Z4000,(R Z7449 u98 98),Z470⟩,⟨Z1201,Z5091,Z1201,Z1201⟩,⟨(R u38 Z2366 38),Z6051,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u94 Z3213 94),(R (R Z6717 u68 68) u88 88),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4316 u26 26) u90 90),(R (R Z7733 u98 98) u99 99),(R u79 Z647 79)⟩,⟨(R Z1441 u90 90),(R Z5295 u106 106),(R Z1441 u90 90),(R Z1441 u90 90)⟩,⟨(R u49 Z2549 49),(R Z6180 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3328,(R Z6872 u68 68),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3613,(R Z7050 u116 116),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4740,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1941 38),(R (R Z5586 u26 26) u90 90),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2866,Z6402,Z2866,Z2866⟩⟩,⟨⟨(R u15 Z315 15),Z3811,(R Z7249 u98 98),(R u15 Z315 15)⟩,⟨(R (R (R Z1022 u68 68) u88 88) u116 116),(R Z4930 u106 106),(R (R (R Z1022 u68 68) u88 88) u116 116),(R (R (R Z1022 u68 68) u88 88) u116 116)⟩,⟨(R Z2241 u99 99),(R Z5959 u68 68),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3071,(R Z6588 u99 99),Z3071,Z3071⟩⟩,⟨⟨Z512,(R (R Z4067 u26 26) u90 90),(R (R (R Z7522 u88 88) u98 98) u99 99),Z512⟩,⟨(R Z1282 u90 90),(R (R Z5114 u26 26) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6080,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3239 63),(R (R Z6745 u68 68) u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z702,(R (R Z4380 u26 26) u90 90),(R Z7765 u98 98),Z702⟩,⟨(R u94 (R u86 Z1528 86) 94),Z5440,(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u113 Z2633 113),Z6219,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3397,(R Z6903 u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3647,(R Z7108 u98 98),(R u65 Z128 65)⟩,⟨Z917,Z4773,Z917,Z917⟩,⟨(R Z2029 u99 99),Z5731,(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R u49 Z2929 49),(R Z6455 u98 98),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z356,Z3854,Z7292,Z356⟩,⟨(R u94 (R u86 Z1110 86) 94),(R (R Z4971 u26 26) u90 90),(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,⟨Z2326,(R (R Z5995 u68 68) u99 99),Z2326,Z2326⟩,⟨Z3124,Z6622,Z3124,Z3124⟩⟩,⟨⟨Z565,(R (R Z4133 u26 26) u90 90),(R Z7556 u88 88),Z565⟩,⟨Z1375,Z5187,Z1375,Z1375⟩,⟨(R u108 (R u104 Z2497 104) 108),Z6110,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨(R u127 Z3261 127),(R Z6777 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4440,(R Z7816 u116 116),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5510 u26 26) u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2719 49),(R Z6256 u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3455,(R Z6943 u116 116),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3703,(R Z7141 u99 99),(R u1 Z212 1)⟩,⟨Z964,(R (R Z4822 u26 26) u90 90),Z964,Z964⟩,⟨Z2089,Z5823,Z2089,Z2089⟩,⟨Z2976,Z6488,Z2976,Z2976⟩⟩,⟨⟨(R u1 Z415 1),Z3880,(R Z7360 u98 98),(R u1 Z415 1)⟩,⟨Z1168,Z5032,Z1168,Z1168⟩,⟨(R u38 Z2350 38),(R Z6027 u68 68),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3166 127),(R Z6692 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z603,Z4210,(R Z7648 u98 98),Z603⟩,⟨Z1404,(R (R Z5233 u26 26) u90 90),Z1404,Z1404⟩,⟨(R u113 Z2532 113),Z6147,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3293 127),(R (R Z6820 u68 68) u99 99),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4538,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5534 u26 26) u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u38 Z2767 38),(R Z6315 u99 99),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3500,Z6978,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3517,(R Z6995 u98 98),(R u1 Z6 1)⟩,⟨(R u79 Z754 79),Z4552,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1782,(R (R Z5539 u26 26) u90 90),Z1782,Z1782⟩,⟨(R u86 Z2788 86),(R Z6338 u116 116),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u65 Z227 65),Z3718,Z7151,(R u65 Z227 65)⟩,⟨Z970,Z4838,Z970,Z970⟩,⟨Z2108,(R Z5843 u106 106),Z2108,Z2108⟩,⟨(R Z2989 u26 26),(R Z6538 u98 98),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z440 65),Z3885,Z7394,(R u65 Z440 65)⟩,⟨(R Z1179 u88 88),Z5051,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2355,Z6034,Z2355,Z2355⟩,⟨Z3194,Z6700,Z3194,Z3194⟩⟩,⟨⟨Z618,Z4230,(R Z7656 u99 99),Z618⟩,⟨(R Z1416 u26 26),(R Z5251 u106 106),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u113 Z2537 113),(R Z6159 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3299 127),(R Z6828 u68 68),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3572,Z7026,(R u65 Z29 65)⟩,⟨(R u79 Z787 79),Z4692,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1918 u102 102),(R (R Z5575 u26 26) u90 90),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2840 127),(R Z6372 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u86 Z276 86),Z3763,(R (R Z7205 u88 88) u98 98),(R u86 Z276 86)⟩,⟨Z986,Z4906,Z986,Z986⟩,⟨Z2153,Z5870,Z2153,Z2153⟩,⟨(R u63 Z3030 63),(R Z6566 u98 98),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R Z483 u26 26),Z4028,(R Z7486 u116 116),(R Z483 u26 26)⟩,⟨(R Z1208 u22 22),Z5101,(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2378,(R Z6062 u98 98),Z2378,Z2378⟩,⟨(R u94 Z3218 94),(R Z6725 u68 68),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u79 Z659 79),Z4352,(R (R Z7740 u98 98) u99 99),(R u79 Z659 79)⟩,⟨Z1447,Z5309,Z1447,Z1447⟩,⟨(R u113 Z2576 113),(R Z6195 u98 98),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3353,(R (R Z6881 u68 68) u116 116),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3618,Z7067,(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4749,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R u38 Z1946 38) u40 40),Z5628,(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨(R Z2882 u40 40),(R Z6416 u99 99),(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R u79 Z331 79),Z3826,(R Z7256 u98 98),(R u79 Z331 79)⟩,⟨(R Z1046 u22 22),(R (R Z4952 u26 26) u90 90),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z5970 u68 68),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨Z3093,(R Z6596 u99 99),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z531 15),Z4080,(R (R Z7529 u88 88) u98 98),(R u15 Z531 15)⟩,⟨Z1341,Z5146,Z1341,Z1341⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6091 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3249 127),(R Z6752 u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z708,(R (R Z4401 u26 26) u90 90),(R Z7785 u99 99),Z708⟩,⟨(R u94 (R u86 Z1540 86) 94),Z5461,(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨Z2658,Z6227,Z2658,Z2658⟩,⟨Z3418,Z6915,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z158,Z3665,(R Z7115 u116 116),Z158⟩,⟨Z938,(R (R Z4799 u26 26) u90 90),Z938,Z938⟩,⟨(R u104 Z2065 104),(R Z5736 u106 106),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u113 Z2946 113),Z6462,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z376 u40 40),Z3863,(R Z7318 u88 88),(R Z376 u40 40)⟩,⟨(R u86 Z1121 86),(R (R Z4978 u26 26) u90 90),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2338,(R Z6007 u68 68),Z2338,Z2338⟩,⟨(R u63 Z3137 63),Z6659,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z579,Z4160,(R (R Z7565 u88 88) u116 116),Z579⟩,⟨Z1388,Z5218,Z1388,Z1388⟩,⟨(R u49 Z2514 49),Z6122,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3266 63),(R (R Z6793 u68 68) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4468,(R Z7840 u116 116),(R u15 Z734 15)⟩,⟨(R Z1629 u30 30),(R (R Z5519 u26 26) u90 90),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2739 113),(R Z6282 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3463,(R Z6953 u88 88),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3525,(R Z7000 u98 98),(R u1 Z12 1)⟩,⟨(R u15 Z759 15),Z4633,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1788 u36 36),(R (R Z5562 u26 26) u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u86 Z2797 86),(R Z6350 u88 88),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u65 Z238 65),Z3735,(R Z7167 u116 116),(R u65 Z238 65)⟩,⟨Z974,Z4856,Z974,Z974⟩,⟨Z2128,(R Z5848 u106 106),Z2128,Z2128⟩,⟨Z3002,(R Z6547 u98 98),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z449 65),Z3930,(R Z7407 u88 88),(R u65 Z449 65)⟩,⟨Z1188,(R (R Z5059 u26 26) u90 90),Z1188,Z1188⟩,⟨(R u38 Z2359 38),Z6040,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R Z3201 u30 30),(R Z6706 u116 116),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u15 Z631 15),Z4242,(R Z7664 u116 116),(R u15 Z631 15)⟩,⟨Z1427,Z5265,Z1427,Z1427⟩,⟨(R u49 Z2542 49),Z6166,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3318,(R (R (R Z6845 u68 68) u98 98) u116 116),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3581,(R Z7034 u116 116),(R u65 Z34 65)⟩,⟨(R u79 Z791 79),Z4712,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1923,(R (R Z5579 u26 26) u90 90),Z1923,Z1923⟩,⟨(R u127 Z2849 127),(R Z6388 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u86 Z287 86),Z3773,(R Z7213 u88 88),(R u86 Z287 86)⟩,⟨Z990,Z4916,Z990,Z990⟩,⟨(R Z2157 u44 44),(R Z5915 u98 98),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u127 Z3050 127),(R Z6571 u99 99),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z496,Z4044,(R Z7499 u88 88),Z496⟩,⟨Z1254,(R (R Z5107 u26 26) u90 90),Z1254,Z1254⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z6067 u99 99),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u94 Z3222 94),(R Z6730 u68 68),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z689,Z4364,(R Z7746 u98 98),Z689⟩,⟨(R Z1471 u30 30),(R (R (R Z5424 u26 26) u90 90) u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2596 49),(R Z6200 u99 99),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3372,(R Z6891 u98 98),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z88,Z3633,(R (R Z7086 u88 88) u99 99),Z88⟩,⟨(R Z887 u22 22),Z4757,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1989,Z5643,Z1989,Z1989⟩,⟨(R u104 Z2888 104),Z6436,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u79 Z341 79),Z3830,Z7279,(R u79 Z341 79)⟩,⟨(R u86 Z1053 86),Z4961,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z5982 u68 68),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨Z3101,Z6608,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z545 79),Z4100,(R (R Z7538 u88 88) u99 99),(R u79 Z545 79)⟩,⟨Z1363,(R Z5173 u106 106),Z1363,Z1363⟩,⟨(R (R Z2476 u40 40) u44 44),Z6096,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3253 127),(R Z6762 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u94 Z713 94),(R (R Z4413 u26 26) u90 90),Z7804,(R u94 Z713 94)⟩,⟨(R u94 (R Z1549 u90 90) 94),(R Z5491 u106 106),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R Z2671 u36 36),Z6232,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3434,(R Z6922 u98 98),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3675,(R Z7129 u98 98),(R Z165 u36 36)⟩,⟨Z948,(R (R Z4813 u26 26) u90 90),Z948,Z948⟩,⟨(R u104 (R u100 Z2075 100) 104),Z5743,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u113 Z2955 113),Z6478,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u104 Z383 104),Z3873,Z7335,(R u104 Z383 104)⟩,⟨Z1130,Z4989,Z1130,Z1130⟩,⟨Z2342,(R Z6016 u68 68),Z2342,Z2342⟩,⟨(R u127 Z3152 127),Z6666,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4180,(R (R Z7594 u98 98) u116 116),(R Z588 u44 44)⟩,⟨Z1393,(R (R Z5224 u26 26) u90 90),Z1393,Z1393⟩,⟨(R u113 Z2525 113),(R Z6134 u99 99),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3270 63),(R (R (R Z6803 u68 68) u88 88) u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4496,(R Z7850 u116 116),(R u79 Z742 79)⟩,⟨(R u94 Z1645 94),(R (R (R Z5525 u26 26) u90 90) u106 106),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨Z2750,Z6292,Z2750,Z2750⟩,⟨Z3488,(R Z6958 u88 88),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3546,(R Z7007 u99 99),(R u65 Z21 65)⟩,⟨(R u15 Z763 15),Z4648,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1873 38),(R (R (R Z5566 u26 26) u90 90) u106 106),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u63 Z2814 63),(R (R Z6361 u88 88) u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u38 Z251 38),Z3741,(R Z7171 u116 116),(R u38 Z251 38)⟩,⟨Z978,(R Z4885 u106 106),Z978,Z978⟩,⟨(R Z2134 u106 106),Z5853,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6556 u98 98),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z459,Z3992,Z7430,Z459⟩,⟨Z1192,Z5070,Z1192,Z1192⟩,⟨(R u38 Z2363 38),(R Z6046 u88 88),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u94 Z3210 94),Z6712,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z643,(R (R Z4313 u26 26) u90 90),Z7683,Z643⟩,⟨Z1438,(R Z5292 u106 106),Z1438,Z1438⟩,⟨(R u49 Z2546 49),Z6174,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3324,(R Z6861 u68 68),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3593,(R Z7043 u98 98),(R u1 Z38 1)⟩,⟨Z810,Z4733,Z810,Z810⟩,⟨(R u38 Z1932 38),(R (R Z5583 u26 26) u90 90),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2859,(R Z6396 u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z305 15),Z3799,Z7230,(R u15 Z305 15)⟩,⟨(R (R (R Z1019 u68 68) u88 88) u116 116),(R (R Z4923 u26 26) u90 90),(R (R (R Z1019 u68 68) u88 88) u116 116),(R (R (R Z1019 u68 68) u88 88) u116 116)⟩,⟨(R Z2214 u44 44),(R Z5955 u68 68),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3062 127),(R Z6580 u99 99),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4062,(R (R Z7509 u88 88) u116 116),(R (R Z509 u90 90) u106 106)⟩,⟨Z1274,(R (R Z5111 u26 26) u90 90),Z1274,Z1274⟩,⟨(R (R Z2400 u102 102) u106 106),Z6072,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u63 Z3235 63),(R (R Z6738 u68 68) u98 98),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z695 u30 30),(R (R Z4376 u26 26) u90 90),(R Z7758 u98 98),(R Z695 u30 30)⟩,⟨(R u94 Z1482 94),(R (R Z5429 u26 26) u90 90),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2607 49),Z6211,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3392,(R Z6898 u116 116),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3642,(R (R Z7092 u88 88) u116 116),(R u1 Z100 1)⟩,⟨(R u86 Z903 86),Z4769,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u104 Z2006 104),Z5661,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u49 Z2920 49),Z6444,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z349,Z3847,Z7289,Z349⟩,⟨(R u94 (R u86 Z1107 86) 94),(R (R Z4966 u26 26) u90 90),(R u94 (R u86 Z1107 86) 94),(R u94 (R u86 Z1107 86) 94)⟩,⟨Z2314,(R (R Z5991 u68 68) u98 98),Z2314,Z2314⟩,⟨(R u108 Z3113 108),(R Z6618 u116 116),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z556 79),Z4120,(R Z7545 u88 88),(R u79 Z556 79)⟩,⟨Z1369,Z5179,Z1369,Z1369⟩,⟨(R u108 (R u104 Z2491 104) 108),Z6102,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨(R u127 Z3258 127),(R (R Z6769 u68 68) u98 98),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u94 Z717 94),(R (R Z4420 u26 26) u90 90),Z7813,(R u94 Z717 94)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5504,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2701 49),Z6248,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3451,Z6934,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3686,(R Z7135 u98 98),(R u1 Z200 1)⟩,⟨Z952,(R (R (R Z4819 u26 26) u90 90) u106 106),Z952,Z952⟩,⟨Z2084,Z5750,Z2084,Z2084⟩,⟨Z2965,(R Z6483 u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z408 1),Z3877,(R Z7354 u98 98),(R u1 Z408 1)⟩,⟨Z1154,Z5008,Z1154,Z1154⟩,⟨Z2347,(R Z6023 u68 68),Z2347,Z2347⟩,⟨(R u127 Z3163 127),Z6672,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z594,(R (R Z4198 u26 26) u90 90),(R (R Z7643 u98 98) u99 99),Z594⟩,⟨Z1401,(R (R Z5230 u26 26) u90 90),Z1401,Z1401⟩,⟨(R u113 Z2529 113),Z6139,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3274 63),(R Z6812 u68 68),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4528 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5529 u26 26) u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u38 Z2761 38),(R Z6311 u98 98),(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3495,(R Z6973 u99 99),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3555,Z7014,(R u65 Z25 65)⟩,⟨(R u15 Z767 15),(R Z4672 u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1887,(R (R (R Z5570 u26 26) u90 90) u106 106),Z1887,Z1887⟩,⟨(R u63 Z2826 63),(R (R Z6366 u88 88) u99 99),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u38 Z262 38),Z3759,(R Z7178 u98 98),(R u38 Z262 38)⟩,⟨Z982,Z4899,Z982,Z982⟩,⟨Z2143,Z5863,Z2143,Z2143⟩,⟨(R u63 Z3019 63),(R (R Z6560 u98 98) u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z472,Z4004,(R (R Z7450 u98 98) u116 116),Z472⟩,⟨Z1202,Z5094,Z1202,Z1202⟩,⟨Z2367,Z6052,Z2367,Z2367⟩,⟨Z3214,(R Z6718 u68 68),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z648 79),Z4320,(R (R Z7735 u98 98) u99 99),(R u79 Z648 79)⟩,⟨(R Z1442 u90 90),(R Z5296 u106 106),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u49 Z2550 49),Z6182,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3335,(R Z6873 u68 68),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3614,Z7051,(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4743,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1942 38),Z5600,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2870,(R Z6410 u98 98),Z2870,Z2870⟩⟩,⟨⟨(R u15 Z317 15),Z3813,(R Z7251 u98 98),(R u15 Z317 15)⟩,⟨Z1023,Z4932,Z1023,Z1023⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z5962 u68 68),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨Z3073,(R (R Z6590 u99 99) u116 116),Z3073,Z3073⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4068 u26 26) u90 90),(R (R Z7523 u88 88) u98 98),(R u15 Z513 15)⟩,⟨(R Z1283 u90 90),(R Z5141 u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6086,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3241 63),(R Z6746 u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u94 Z703 94),(R (R Z4392 u26 26) u90 90),(R (R Z7766 u98 98) u116 116),(R u94 Z703 94)⟩,⟨(R u94 Z1530 94),Z5452,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2635 113),Z6220,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3399,(R Z6907 u98 98),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),Z3649,(R Z7109 u99 99),(R (R Z139 u68 68) u99 99)⟩,⟨Z922,(R Z4777 u106 106),Z922,Z922⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z5732 u106 106),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u49 Z2930 49),(R Z6456 u98 98),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z359,Z3858,(R Z7308 u88 88),Z359⟩,⟨(R u94 (R u86 Z1111 86) 94),(R (R (R Z4972 u26 26) u90 90) u106 106),(R u94 (R u86 Z1111 86) 94),(R u94 (R u86 Z1111 86) 94)⟩,⟨Z2327,(R (R Z5996 u68 68) u99 99),Z2327,Z2327⟩,⟨(R u63 Z3125 63),Z6623,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z567,(R (R Z4135 u26 26) u90 90),(R (R Z7561 u88 88) u116 116),Z567⟩,⟨Z1376,Z5189,Z1376,Z1376⟩,⟨(R u108 (R u104 Z2498 104) 108),(R Z6114 u88 88),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨(R u127 Z3262 127),(R Z6781 u68 68),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4448,Z7817,(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5513 u26 26) u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2727 113),(R Z6260 u99 99),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3456,(R Z6946 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3704,(R Z7144 u99 99),(R u1 Z213 1)⟩,⟨Z965,(R (R Z4823 u26 26) u90 90),Z965,Z965⟩,⟨Z2095,Z5824,Z2095,Z2095⟩,⟨Z2977,Z6490,Z2977,Z2977⟩⟩,⟨⟨(R u1 Z423 1),Z3881,(R Z7361 u98 98),(R u1 Z423 1)⟩,⟨Z1171,(R Z5038 u106 106),Z1171,Z1171⟩,⟨Z2351,(R Z6028 u68 68),Z2351,Z2351⟩,⟨Z3175,Z6694,Z3175,Z3175⟩⟩,⟨⟨(R u108 Z604 108),Z4222,(R (R Z7649 u98 98) u116 116),(R u108 Z604 108)⟩,⟨Z1411,(R (R Z5234 u26 26) u90 90),Z1411,Z1411⟩,⟨(R u113 Z2533 113),Z6154,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3294 127),(R Z6821 u68 68),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4540,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5535 u26 26) u90 90) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u38 Z2770 38),(R Z6316 u99 99),(R u38 Z2770 38),(R u38 Z2770 38)⟩,⟨Z3501,(R Z6979 u116 116),Z3501,Z3501⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36877 ok36877)
