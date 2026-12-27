import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s32275 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539279) (lf 828753595465138214) (lf 90117)) (node (lf 1466531) (lf 981902379597906006) (lf 1466531) (lf 1466531)) (node (lf 11806492703664705568800) (lf 837764096207568940) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16443662547) (lf 15838576703) (lf 16443662547) (lf 16443662547))) (node (node (lf 1677860873) (lf 3359103) (lf 129756465823826) (lf 1677860873)) (node (lf 33538124849165) (lf 963865983540641808) (lf 33538124849165) (lf 33538124849165)) (node (lf 8929206034056095482002) (lf 117653516173364) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1153058410315284664) (lf 1099008066416705644) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14161207443) (lf 136350381572120) (lf 14161207443) (lf 14161207443)) (node (lf 31339638464533) (lf 94564442800152) (lf 31339638464533) (lf 31339638464533)) (node (lf 942181) (lf 117655261151318) (lf 942181) (lf 942181)) (node (lf 2023663) (lf 8707908112678497615880) (lf 2023663) (lf 2023663))) (node (node (lf 51131384569877) (lf 119857706909748) (lf 51131384569877) (lf 51131384569877)) (node (lf 94905178124558541550600218) (lf 774704903049543708) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 136355080093924) (lf 1004396186398179364) (lf 136355080093924) (lf 136355080093924)) (node (lf 3227941) (lf 9002857866071852417044) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1335435) (lf 3318163) (lf 11409260586) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 13087146080) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 178125514752004) (lf 1116987273641721900) (lf 178125514752004) (lf 178125514752004)) (node (lf 13724936101522781798452) (lf 1044940128856637490) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 13624500363) (lf 10939170832) (lf 846774592386596914) (lf 13624500363)) (node (lf 1062944631225090188) (lf 100062001020944) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 135804116164807) (lf 138546787385396) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846315739) (lf 90169080578056) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537312389) (lf 963877533110681628) (lf 10537312389) (lf 10537312389)) (node (lf 93696104730989123407855654) (lf 117653515960344) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1925315) (lf 1004396184519131144) (lf 1925315) (lf 1925315)) (node (lf 8657838145) (lf 111060070252556) (lf 8657838145) (lf 8657838145))) (node (node (lf 846764701413228684) (lf 963870386754863158) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 35738222026805) (lf 85767141883932) (lf 35738222026805) (lf 35738222026805)) (node (lf 9224444023324234301610) (lf 1004396186532397094) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3440943) (lf 111061680865316) (lf 3440943) (lf 3440943)))) (node (node (node (lf 9463472261) (lf 3309933) (lf 108863999754296) (lf 9463472261)) (node (lf 7046897701) (lf 117653515730960) (lf 7046897701) (lf 7046897701)) (node (lf 1663051) (lf 864786791201767470) (lf 1663051) (lf 1663051)) (node (lf 7986667575) (lf 122608163684412) (lf 7986667575) (lf 7986667575))) (node (node (lf 774704907278172292) (lf 10939531280) (lf 1098981670956761148) (lf 774704907278172292)) (node (lf 855780147877691534) (lf 117654187327504) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 51133398278219) (lf 102261024473146) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658288700) (lf 8560036922513145774088) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 48932092846101) (lf 94568939372588) (lf 48932092846101) (lf 48932092846101)) (node (lf 3825655861) (lf 1135009369000722456) (lf 3825655861) (lf 3825655861)) (node (lf 15906709733) (lf 860280996711710732) (lf 15906709733) (lf 15906709733)) (node (lf 3326217) (lf 9003074034455920082956) (lf 3326217) (lf 3326217))) (node (node (lf 1826977) (lf 1135009371618508858) (lf 1826977) (lf 1826977)) (node (lf 33538661785629) (lf 864776897878818844) (lf 33538661785629) (lf 33538661785629)) (node (lf 16980484269) (lf 122606955561002) (lf 16980484269) (lf 16980484269)) (node (lf 3391803) (lf 8560118002699601379364) (lf 3391803) (lf 3391803)))) (node (node (node (lf 79187223900077411688054791) (lf 3252619) (lf 134153036005436) (lf 79187223900077411688054791)) (node (lf 102815948431499) (lf 1116978477548142608) (lf 102815948431499) (lf 102815948431499)) (node (lf 12322848423038629232654) (lf 100062001020980) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 66527500640313) (lf 1099000917913403462) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1224988445433233416) (lf 100066497314840) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1089971177395601554) (lf 864776894657298456) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1567305453124927516) (lf 9150566950839874437184) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 1056891) (lf 6789203534629336137736) (lf 1056891) (lf 1056891))) (node (node (lf 10537361555) (lf 963865988708352046) (lf 10537361555) (lf 10537361555)) (node (lf 8120705081) (lf 1135024762163740696) (lf 8120705081) (lf 8120705081)) (node (lf 15638257863) (lf 1004392886789505044) (lf 15638257863) (lf 15638257863)) (node (lf 3408153) (lf 9932668948) (lf 3408153) (lf 3408153))) (node (node (lf 2214797329) (lf 1135012670153392192) (lf 2214797329) (lf 2214797329)) (node (lf 1135012671898730652) (lf 9150368781461153497132) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 13577380161132323242088) (lf 14966816828) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3260741) (lf 8707908128071660404772) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 155659) (lf 3342675) (lf 846767993974652966) (lf 155659)) (node (lf 6778363941) (lf 1117010366271782998) (lf 6778363941) (lf 6778363941)) (node (lf 1153027620231151800) (lf 9150449846254446313516) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16846315731) (lf 16376389748) (lf 16846315731) (lf 16846315731))) (node (node (lf 1006739467) (lf 3473791) (lf 16375513176) (lf 1006739467)) (node (lf 11068532865973856010252) (lf 1135002771930857488) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 16376283284) (lf 138546787237940) (lf 16376283284) (lf 16376283284)) (node (lf 2056315) (lf 6789032397843495747592) (lf 2056315) (lf 2056315))) (node (node (lf 1220629) (lf 774708756574732316) (lf 1220629) (lf 1220629)) (node (lf 64325524299813) (lf 95661001654296) (lf 64325524299813) (lf 64325524299813)) (node (lf 942115) (lf 119854284406874) (lf 942115) (lf 942115)) (node (lf 1958079) (lf 6789068428839538032652) (lf 1958079) (lf 1958079))) (node (node (lf 85837127663781805736280084) (lf 13087014964) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 138001394393267) (lf 774704905331245084) (lf 138001394393267) (lf 138001394393267)) (node (lf 7315742763) (lf 1004400584444756004) (lf 7315742763) (lf 7315742763)) (node (lf 3162407) (lf 747687702660694052) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7158066364012550996100) (lf 3473761) (lf 8560118005998136262698) (lf 7158066364012550996100)) (node (lf 819750800901554310) (lf 138551552344160) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1630279) (lf 9298276000423524368428) (lf 1630279) (lf 1630279)) (node (lf 16980549875) (lf 1099000916571226162) (lf 16980549875) (lf 16980549875))) (node (node (lf 24740957921293) (lf 102265520603152) (lf 846777889579302968) (lf 24740957921293)) (node (lf 1433647) (lf 102261024309264) (lf 1433647) (lf 1433647)) (node (lf 1108007568553951382) (lf 864791191529979958) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846119099) (lf 738665110243147784) (lf 16846119099) (lf 16846119099))) (node (node (lf 5838675991) (lf 85768349966364) (lf 5838675991) (lf 5838675991)) (node (lf 101717107957911) (lf 136347495333912) (lf 101717107957911) (lf 101717107957911)) (node (lf 8929278100447367282850) (lf 860288693024784392) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 141304157634752) (lf 127552744914956) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 270359) (lf 100066497790006) (lf 270359) (lf 270359)) (node (lf 33539064504365) (lf 85769423585308) (lf 33539064504365) (lf 33539064504365)) (node (lf 62129722662957) (lf 1004406082137194534) (lf 62129722662957) (lf 62129722662957)) (node (lf 3162419) (lf 127554355527716) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11074117765) (lf 3375473) (lf 12348784696) (lf 11074117765)) (node (lf 1333122668064718884) (lf 136347495104528) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 12175328513094792527882) (lf 95665028448302) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16712130775) (lf 1099000917242314812) (lf 16712130775) (lf 16712130775))) (node (node (lf 3154255887) (lf 136350381572112) (lf 1062977062656868420) (lf 3154255887)) (node (lf 8781505959233624260750) (lf 119853210615824) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 104576584825608357357895706) (lf 963875879145553984) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067245757) (lf 6789167505832317108232) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 84628054144109948558278664) (lf 981879287706239020) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 35737953558553) (lf 105559559241752) (lf 35737953558553) (lf 35737953558553)) (node (lf 15906676901) (lf 860285394758287372) (lf 15906676901) (lf 15906676901)) (node (lf 3326221) (lf 6936714443421567451156) (lf 3326221) (lf 3326221))) (node (node (lf 1826971) (lf 107215269249088) (lf 1826971) (lf 1826971)) (node (lf 106115557187757) (lf 981870487116922908) (lf 106115557187757) (lf 106115557187757)) (node (lf 7584211047) (lf 122606955724842) (lf 7584211047) (lf 7584211047)) (node (lf 3522875) (lf 846766895805202468) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13355786375) (lf 3424633) (lf 15570108484) (lf 13355786375)) (node (lf 6862972516324592599178) (lf 864785690750451728) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 63227757748243) (lf 864793387331960884) (lf 63227757748243) (lf 63227757748243)) (node (lf 113643491687329514818043960) (lf 1062972121162809418) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1204243) (lf 105557411520536) (lf 1204243) (lf 1204243)) (node (lf 31339638579237) (lf 85768349646872) (lf 31339638579237) (lf 31339638579237)) (node (lf 794719) (lf 1135012667535917120) (lf 794719) (lf 794719)) (node (lf 974959) (lf 828737102790721544) (lf 974959) (lf 974959))) (node (node (lf 12550627475) (lf 107214061436974) (lf 12550627475) (lf 12550627475)) (node (lf 12886417590) (lf 1135026961187029016) (lf 12886417590) (lf 12886417590)) (node (lf 16577781959) (lf 14966489108) (lf 16577781959) (lf 16577781959)) (node (lf 3375389) (lf 9932865556) (lf 3375389) (lf 3375389))) (node (node (lf 6509830161) (lf 119857706909774) (lf 6509830161) (lf 6509830161)) (node (lf 516155) (lf 94563234906156) (lf 516155) (lf 516155)) (node (lf 1657395039200706664) (lf 13557555274) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3211591) (lf 97867675353126) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204357) (lf 3277145) (lf 8707908129171172032550) (lf 1204357)) (node (lf 94569074278532) (lf 119857706958938) (lf 94569074278532) (lf 94569074278532)) (node (lf 565315) (lf 963864884700430380) (lf 565315) (lf 565315)) (node (lf 2007157) (lf 1004406082942500914) (lf 2007157) (lf 2007157))) (node (node (lf 2885902347) (lf 10939383875) (lf 129757942218856) (lf 2885902347)) (node (lf 103915460059277) (lf 5234917392) (lf 103915460059277) (lf 103915460059277)) (node (lf 48934106587207) (lf 1117010363385823284) (lf 48934106587207) (lf 48934106587207)) (node (lf 8255332443) (lf 6124985639985762959368) (lf 8255332443) (lf 8255332443))) (node (node (lf 15944596496389) (lf 107212853116956) (lf 15944596496389) (lf 15944596496389)) (node (lf 93091568025198314593337380) (lf 95663954444312) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1990885) (lf 136347495825504) (lf 1990885) (lf 1990885)) (node (lf 8658067569) (lf 91268860657676) (lf 8658067569) (lf 8658067569))) (node (node (lf 103914386186381) (lf 13087146036) (lf 103914386186381) (lf 103914386186381)) (node (lf 138001260109995) (lf 7895990175650529263644) (lf 138001260109995) (lf 138001260109995)) (node (lf 16846266603) (lf 122606552907812) (lf 16846266603) (lf 16846266603)) (node (lf 3457321) (lf 8707610890496253411364) (lf 3457321) (lf 3457321)))) (node (node (node (lf 2483101701) (lf 3162467) (lf 111062620389426) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 85763786211344) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15503909063) (lf 981880382318608430) (lf 15503909063) (lf 15503909063)) (node (lf 16980549861) (lf 1004418177973239864) (lf 16980549861) (lf 16980549861))) (node (node (lf 9887652997285959254020) (lf 105557613084688) (lf 8707709980683172020280) (lf 9887652997285959254020)) (node (lf 11142112669538808283150) (lf 981890277923356688) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 53332287348761) (lf 981884781841825846) (lf 53332287348761) (lf 53332287348761)) (node (lf 68727732019293) (lf 8560027915313891016712) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 12282159239) (lf 1134996726765027356) (lf 12282159239) (lf 12282159239)) (node (lf 100617327796375) (lf 981884780365135896) (lf 100617327796375) (lf 100617327796375)) (node (lf 7047258181) (lf 1004413776705437704) (lf 7047258181) (lf 7047258181)) (node (lf 3227907) (lf 6936804511016068513804) (lf 3227907) (lf 3227907))) (node (node (lf 221199) (lf 102265520767034) (lf 221199) (lf 221199)) (node (lf 68723570860077) (lf 819740901605031964) (lf 68723570860077) (lf 68723570860077)) (node (lf 13429734148749317144620) (lf 122606687289382) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3424565) (lf 6936777502612443775012) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1006706695) (lf 3482023) (lf 12617023548) (lf 1006706695)) (node (lf 32438747504683) (lf 85765396856848) (lf 32438747504683) (lf 32438747504683)) (node (lf 15772246155) (lf 95665028595758) (lf 15772246155) (lf 15772246155)) (node (lf 16577781975) (lf 14965997636) (lf 16577781975) (lf 16577781975))) (node (node (lf 3154239495) (lf 89620666875928) (lf 127550328897624) (lf 3154239495)) (node (lf 63225878454323) (lf 138546787385360) (lf 63225878454323) (lf 63225878454323)) (node (lf 1126021967331868874) (lf 1116998268757852224) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 141304224653501) (lf 9127362568) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1269787) (lf 107213927219244) (lf 1269787) (lf 1269787)) (node (lf 66524279136281) (lf 117653516173336) (lf 66524279136281) (lf 66524279136281)) (node (lf 7449944167) (lf 1004413776973873164) (lf 7449944167) (lf 7449944167)) (node (lf 3457297) (lf 91269397528596) (lf 3457297) (lf 3457297))) (node (node (lf 1564815) (lf 105564055797824) (lf 1564815) (lf 1564815)) (node (lf 139100906021037) (lf 85769423945756) (lf 139100906021037) (lf 139100906021037)) (node (lf 7449731119) (lf 12819251250) (lf 7449731119) (lf 7449731119)) (node (lf 3440961) (lf 90165859614756) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13355901063) (lf 3219847) (lf 127556637229126) (lf 13355901063)) (node (lf 8633913991695749628042) (lf 94565516541968) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12470512453668770955282) (lf 1135009369000722484) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 136905775554745) (lf 1062972121699680338) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5570224147) (lf 13086867480) (lf 5570224147) (lf 5570224147)) (node (lf 33538661834773) (lf 783720896249823256) (lf 33538661834773) (lf 33538661834773)) (node (lf 1827035) (lf 117654187327566) (lf 1827035) (lf 1827035)) (node (lf 2105591) (lf 9002839845076273135624) (lf 2105591) (lf 2105591))) (node (node (lf 14698373275) (lf 1135002774548742190) (lf 14698373275) (lf 14698373275)) (node (lf 16644571321) (lf 136347495825432) (lf 16644571321) (lf 16644571321)) (node (lf 1908841) (lf 860290892853379092) (lf 1908841) (lf 1908841)) (node (lf 3490077) (lf 6789203541226405904404) (lf 3490077) (lf 3490077))) (node (node (lf 1335331) (lf 7516831779) (lf 1335331) (lf 1335331)) (node (lf 1564859) (lf 94565516607532) (lf 1564859) (lf 1564859)) (node (lf 7852679219) (lf 1564760) (lf 7852679219) (lf 7852679219)) (node (lf 3195211) (lf 111061815083046) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1204359) (lf 3473755) (lf 103365502009386) (lf 1204359)) (node (lf 1368103) (lf 1117012567442522202) (lf 1368103) (lf 1368103)) (node (lf 1630403) (lf 981879283209945132) (lf 1630403) (lf 1630403)) (node (lf 68727329300533) (lf 1004413779524010034) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 11476787339) (lf 94568939094032) (lf 828760193877082162) (lf 11476787339)) (node (lf 130303739076749) (lf 7516618768) (lf 130303739076749) (lf 130303739076749)) (node (lf 65426915254295) (lf 1117012562409111604) (lf 65426915254295) (lf 65426915254295)) (node (lf 16980599027) (lf 6936642379230459625480) (lf 16980599027) (lf 16980599027))) (node (node (lf 10182836929063844724740) (lf 864780749122306076) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339772796951) (lf 100059182432280) (lf 31339772796951) (lf 31339772796951)) (node (lf 1990887) (lf 1004379691844468744) (lf 1990887) (lf 1990887)) (node (lf 8658034785) (lf 101164465455116) (lf 8658034785) (lf 8658034785))) (node (node (lf 103914386137229) (lf 136352529055796) (lf 103914386137229) (lf 103914386137229)) (node (lf 9224227824150620029082) (lf 9297942725255005323292) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16040943787) (lf 122606553071652) (lf 16040943787) (lf 16040943787)) (node (lf 3309867) (lf 101166076067876) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630618117) (lf 3342691) (lf 129754318340146) (lf 4630618117)) (node (lf 3825524745) (lf 100059182202896) (lf 3825524745) (lf 3825524745)) (node (lf 1908935) (lf 1135002771930906670) (lf 1908935) (lf 1908935)) (node (lf 8121147447) (lf 122608163520572) (lf 8121147447) (lf 8121147447))) (node (node (lf 11610988683) (lf 117658683621392) (lf 8707908139066776682552) (lf 11610988683)) (node (lf 96218744414351) (lf 1135012667535654928) (lf 96218744414351) (lf 96218744414351)) (node (lf 1549291054346977304) (lf 9298276005921082507318) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 68727329235005) (lf 6789149491433807593480) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 13745439023113) (lf 107213926858796) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651826838) (lf 1135007169977434136) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7315693605) (lf 1062972116733624328) (lf 7315693605) (lf 7315693605)) (node (lf 3318163) (lf 8707709956493916209164) (lf 3318163) (lf 3318163))) (node (node (lf 86441664369572614215221262) (lf 107214866743354) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 68723839311925) (lf 9150422815860589019164) (lf 68723839311925) (lf 68723839311925)) (node (lf 16980484331) (lf 12819185706) (lf 16980484331) (lf 16980484331)) (node (lf 3473719) (lf 6936804524210208047140) (lf 3473719) (lf 3473719)))) (node (node (node (lf 4764852231) (lf 3178869) (lf 12617187388) (lf 4764852231)) (node (lf 90068884532266470469812234) (lf 963856087935844368) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15906463885) (lf 9298276001523035996206) (lf 15906463885) (lf 15906463885)) (node (lf 66528440295513) (lf 134155384815684) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 11745222791) (lf 107214061027352) (lf 11745222791) (lf 11745222791)) (node (lf 133603213631667) (lf 774704900767711256) (lf 133603213631667) (lf 133603213631667)) (node (lf 68725987057755) (lf 963875880890449984) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153060609606975676) (lf 9127559176) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 3959644179) (lf 819750800632234030) (lf 3959644179) (lf 3959644179)) (node (lf 3825639449) (lf 138546787237912) (lf 3825639449) (lf 3825639449)) (node (lf 7986798631) (lf 122604942491660) (lf 7986798631) (lf 7986798631)) (node (lf 3227925) (lf 93468420816916) (lf 3227925) (lf 3227925))) (node (node (lf 2214830105) (lf 107215269527616) (lf 2214830105) (lf 2214830105)) (node (lf 139101174472861) (lf 9298275991627431346204) (lf 139101174472861) (lf 139101174472861)) (node (lf 131407344877742) (lf 12348809272) (lf 131407344877742) (lf 131407344877742)) (node (lf 3547567) (lf 90166128214052) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1677795335) (lf 3441021) (lf 129755928952906) (lf 1677795335)) (node (lf 59926403964965) (lf 819750793317302288) (lf 59926403964965) (lf 59926403964965)) (node (lf 16309248211) (lf 105559559241780) (lf 16309248211) (lf 16309248211)) (node (lf 136905641238713) (lf 129757338239064) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10403094675) (lf 119859854393368) (lf 10403094675) (lf 10403094675)) (node (lf 64324987412501) (lf 864785690750451736) (lf 64324987412501) (lf 64324987412501)) (node (lf 106390194929471084095537184) (lf 136347495694414) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2056439) (lf 8560136001704948105224) (lf 2056439) (lf 2056439))) (node (node (lf 51129237069837) (lf 10939383860) (lf 51129237069837) (lf 51129237069837)) (node (lf 67623924949035) (lf 774704901304713244) (lf 67623924949035) (lf 67623924949035)) (node (lf 8121098345) (lf 1062954525352886292) (lf 8121098345) (lf 8121098345)) (node (lf 3440927) (lf 828743701471100948) (lf 3440927) (lf 3440927))) (node (node (lf 417827) (lf 136350381572174) (lf 417827) (lf 417827)) (node (lf 11806208975238779568160) (lf 7896026213243641315372) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7718199347) (lf 15570108479) (lf 7718199347) (lf 7718199347)) (node (lf 3359055) (lf 127554489745446) (lf 3359055) (lf 3359055)))))) (node (node (node (node (node (lf 155653) (lf 3162451) (lf 828753596807315494) (lf 155653)) (node (lf 1351717) (lf 117658683703382) (lf 1351717) (lf 1351717)) (node (lf 106115557171361) (lf 7896071249239915102252) (lf 106115557171361) (lf 106115557171361)) (node (lf 16443662515) (lf 15839256684) (lf 16443662515) (lf 16443662515))) (node (node (lf 9739988966106397196292) (lf 3383707) (lf 753752) (lf 9739988966106397196292)) (node (lf 59927477723173) (lf 95663954444304) (lf 59927477723173) (lf 59927477723173)) (node (lf 16443400341) (lf 119852807864372) (lf 16443400341) (lf 16443400341)) (node (lf 1121531563521933496) (lf 6051162634893771505672) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12013756563) (lf 136352529055768) (lf 12013756563) (lf 12013756563)) (node (lf 64325255864357) (lf 94565516541976) (lf 64325255864357) (lf 64325255864357)) (node (lf 876647) (lf 1135024762163822678) (lf 876647) (lf 876647)) (node (lf 2023647) (lf 9003056017858387312648) (lf 2023647) (lf 2023647))) (node (node (lf 51131384569869) (lf 119859854393396) (lf 51131384569869) (lf 51131384569869)) (node (lf 94905178124557991190806554) (lf 7895981168451274506268) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1925227) (lf 11006369828) (lf 1925227) (lf 1925227)) (node (lf 3260709) (lf 91270471270436) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1597579) (lf 3375457) (lf 127554758180906) (lf 1597579)) (node (lf 100617059360903) (lf 136350381572192) (lf 100617059360903) (lf 100617059360903)) (node (lf 1459221259480481796) (lf 1135001672419639340) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13724936103172250566708) (lf 1062954527366152242) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1155085) (lf 4496719888) (lf 9002857882564526833714) (lf 1155085)) (node (lf 1062952877763674252) (lf 100063074762768) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 118211661586583) (lf 136347495825460) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846315707) (lf 6567779555349635563528) (lf 16846315707) (lf 16846315707))) (node (node (lf 85771907383428) (lf 981874339434151964) (lf 85771907383428) (lf 85771907383428)) (node (lf 93696104730989123407855638) (lf 119852807651352) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1925283) (lf 12818907144) (lf 1925283) (lf 1925283)) (node (lf 17249050873) (lf 115458116829196) (lf 17249050873) (lf 17249050873))) (node (node (lf 846763051944411276) (lf 981884785264377910) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 35738222026797) (lf 963856087936040988) (lf 35738222026797) (lf 35738222026797)) (node (lf 1941613) (lf 12819152934) (lf 1941613) (lf 1941613)) (node (lf 3457327) (lf 115459727441956) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10000343173) (lf 3342701) (lf 111063023042616) (lf 10000343173)) (node (lf 7046733833) (lf 119852807421968) (lf 7046733833) (lf 7046733833)) (node (lf 58829979639883) (lf 9150449847353957941294) (lf 58829979639883) (lf 58829979639883)) (node (lf 113038991888536552793096246) (lf 122608163717180) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1171471) (lf 13087014928) (lf 1062952873400959036) (lf 1171471)) (node (lf 1071961176664260774) (lf 117655261069328) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 67626206978123) (lf 9298122885732774887482) (lf 67626206978123) (lf 67626206978123)) (node (lf 114852675792889672121417788) (lf 8707610875103090622472) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 48932092911641) (lf 107213927071788) (lf 48932092911641) (lf 48932092911641)) (node (lf 31339772813337) (lf 105558351282200) (lf 31339772813337) (lf 31339772813337)) (node (lf 16443580645) (lf 1004396184787566604) (lf 16443580645) (lf 16443580645)) (node (lf 3178765) (lf 6125057704176870785044) (lf 3178765) (lf 3178765))) (node (node (lf 1269911) (lf 105558351282211) (lf 1269911) (lf 1269911)) (node (lf 68723570810925) (lf 9150449837458353291292) (lf 68723570810925) (lf 68723570810925)) (node (lf 1135037413930598572) (lf 1004411579963850794) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3440955) (lf 8707691955289546227748) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9597689991) (lf 3309943) (lf 13288128580) (lf 9597689991)) (node (lf 129205167038635) (lf 1134992876326060048) (lf 129205167038635) (lf 129205167038635)) (node (lf 12322920488879339945998) (lf 100063074762804) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 113643749955258445950943320) (lf 1004418179181199434) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1224996691971784716) (lf 107214597963800) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1089973376418857106) (lf 85767141687320) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1567320846287716380) (lf 9298140903429819285568) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 1056887) (lf 6936777487219280986120) (lf 1056887) (lf 1056887))) (node (node (lf 10537361547) (lf 963877534318641198) (lf 10537361547) (lf 10537361547)) (node (lf 66524816023577) (lf 119853210615832) (lf 66524816023577) (lf 66524816023577)) (node (lf 15638257831) (lf 1004393986301149204) (lf 15638257831) (lf 15638257831)) (node (lf 3424537) (lf 111060607123476) (lf 3424537) (lf 3424537))) (node (node (lf 4362346521) (lf 1135014321366990912) (lf 4362346521) (lf 4362346521)) (node (lf 1135011022429847708) (lf 819749693805723692) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1657386792662171752) (lf 1564740) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3293509) (lf 9003056033251550101540) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 846767995585265702) (lf 77978150488493595035746308)) (node (lf 3557072901) (lf 1117010368419266646) (lf 3557072901) (lf 3557072901)) (node (lf 9445602264933595545760) (lf 9298023798844391161900) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16846315699) (lf 860288695843356722) (lf 16846315699) (lf 16846315699))) (node (node (lf 2885787659) (lf 3506559) (lf 15570108508) (lf 2885787659)) (node (lf 103915460059301) (lf 100059182432272) (lf 103915460059301) (lf 103915460059301)) (node (lf 16376283284) (lf 981902372551442484) (lf 16376283284) (lf 16376283284)) (node (lf 8389615731) (lf 630578719186059272) (lf 8389615731) (lf 8389615731))) (node (node (lf 15944596496403) (lf 878296495806578716) (lf 15944596496403) (lf 15944596496403)) (node (lf 64325524299797) (lf 837765192095219736) (lf 64325524299797) (lf 64325524299797)) (node (lf 106994141370981130044981282) (lf 1117012562409160794) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445859000902036996286) (lf 90169349013516) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 85837127663781805736280076) (lf 7516618787) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 103916399583387) (lf 9150359765465805717532) (lf 103916399583387) (lf 103916399583387)) (node (lf 8255266859) (lf 860288694903832612) (lf 8255266859) (lf 8255266859)) (node (lf 3375401) (lf 747687704002871332) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1089541) (lf 3490145) (lf 101167015591986) (lf 1089541)) (node (lf 1035927981531652258) (lf 138549404860528) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12027736550504854511682) (lf 864786790262145070) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 139104933028069) (lf 1004406083345154104) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9887580933094851559428) (lf 107214866432016) (lf 846777890921480248) (lf 9887580933094851559428)) (node (lf 25841409253391) (lf 102262098051088) (lf 25841409253391) (lf 25841409253391)) (node (lf 1108007568553853078) (lf 9150449851752004452406) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9298289549712696230074) (lf 7748371176069194350600) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5838921751) (lf 107212853477404) (lf 5838921751) (lf 5838921751)) (node (lf 135802102669491) (lf 138546787024920) (lf 135802102669491) (lf 135802102669491)) (node (lf 1876069) (lf 1004403881100640264) (lf 1876069) (lf 1876069)) (node (lf 3162371) (lf 129751768203276) (lf 3162371) (lf 3162371))) (node (node (lf 270351) (lf 1116999922186387510) (lf 270351) (lf 270351)) (node (lf 33539064504349) (lf 1116978477548339228) (lf 33539064504349) (lf 33539064504349)) (node (lf 68727060930605) (lf 122606687125542) (lf 68727060930605) (lf 68727060930605)) (node (lf 3309875) (lf 129753378816036) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11074183301) (lf 3408241) (lf 127555697705016) (lf 11074183301)) (node (lf 1333122668064718856) (lf 138546786795536) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 12175328519691862294538) (lf 1135002771931119662) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16712130743) (lf 122608834625604) (lf 16712130743) (lf 16712130743))) (node (node (lf 5301739535) (lf 136352529055760) (lf 1099008059235991620) (lf 5301739535)) (node (lf 1466419) (lf 119854284357648) (lf 1466419) (lf 1466419)) (node (lf 138003407855819) (lf 981890277923471424) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067180221) (lf 97865662087176) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 84628054252200188107210772) (lf 981891932693938220) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 66524816023607) (lf 105560632983576) (lf 66524816023607) (lf 66524816023607)) (node (lf 16443547813) (lf 1004400582834143244) (lf 16443547813) (lf 16443547813)) (node (lf 3375377) (lf 738671708655091732) (lf 3375377) (lf 3375377))) (node (node (lf 1237135) (lf 963875884313002048) (lf 1237135) (lf 1237135)) (node (lf 106115557187741) (lf 981870488190664732) (lf 106115557187741) (lf 106115557187741)) (node (lf 7584211023) (lf 122606955757610) (lf 7584211023) (lf 7584211023)) (node (lf 3350935) (lf 846766896073637924) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208351879) (lf 3449251) (lf 15838576708) (lf 11208351879)) (node (lf 8633913991695816810658) (lf 94563234840592) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 12470512453668972421186) (lf 102259816349748) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 113643749955258445145505848) (lf 1099000918181838922) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1543675923) (lf 105564055535640) (lf 1543675923) (lf 1543675923)) (node (lf 31339638579221) (lf 85769423388696) (lf 31339638579221) (lf 31339638579221)) (node (lf 778331) (lf 1116998268758130752) (lf 778331) (lf 778331)) (node (lf 909375) (lf 7453313342881852227592) (lf 909375) (lf 909375))) (node (node (lf 14698111123) (lf 95668451278894) (lf 14698111123) (lf 14698111123)) (node (lf 136352328261814) (lf 7516979224) (lf 136352328261814) (lf 136352328261814)) (node (lf 16577781927) (lf 860285395295158292) (lf 16577781927) (lf 16577781927)) (node (lf 3391773) (lf 127553281785876) (lf 3391773) (lf 3391773))) (node (node (lf 6510092321) (lf 119859854393422) (lf 6510092321) (lf 6510092321)) (node (lf 516151) (lf 963864884029063212) (lf 516151) (lf 516151)) (node (lf 1990771) (lf 14966931530) (lf 1990771) (lf 1990771)) (node (lf 3260743) (lf 101166210285606) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1335429) (lf 3342681) (lf 9003056034351061729318) (lf 1335429)) (node (lf 125355869642914) (lf 119859854442586) (lf 125355869642914) (lf 125355869642914)) (node (lf 581699) (lf 963864885774172204) (lf 581699) (lf 581699)) (node (lf 68727329415221) (lf 105015306387506) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 5033517067) (lf 10938941456) (lf 134155988795496) (lf 5033517067)) (node (lf 130304812884139) (lf 117653515960336) (lf 130304812884139) (lf 130304812884139)) (node (lf 65426915254355) (lf 1135024762163740724) (lf 65426915254355) (lf 65426915254355)) (node (lf 8255332411) (lf 81372987424776) (lf 8255332411) (lf 8255332411))) (node (node (lf 29139004497941) (lf 819744752848519196) (lf 29139004497941) (lf 29139004497941)) (node (lf 93091568025198314593337364) (lf 95665028186136) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1876163) (lf 138546787516512) (lf 1876163) (lf 1876163)) (node (lf 8658067553) (lf 747674510131773452) (lf 8658067553) (lf 8658067553))) (node (node (lf 88521223348365) (lf 136347495333923) (lf 88521223348365) (lf 88521223348365)) (node (lf 138001260109979) (lf 783712103512260636) (lf 138001260109979) (lf 138001260109979)) (node (lf 15906726091) (lf 1004411579561197604) (lf 15906726091) (lf 15906726091)) (node (lf 3162411) (lf 93469494558756) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630585349) (lf 3195235) (lf 11946098738) (lf 4630585349)) (node (lf 3825524773) (lf 94560952975376) (lf 3825524773) (lf 3825524773)) (node (lf 14430036103) (lf 95663954493486) (lf 14430036103) (lf 14430036103)) (node (lf 1135043461982863588) (lf 105015709204536) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 9887652997286160605188) (lf 107215269134352) (lf 9002857885863061717048) (lf 9887652997286160605188)) (node (lf 11142328850567594852390) (lf 105559559241744) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 66526426882073) (lf 1135007169977778230) (lf 66526426882073) (lf 66526426882073)) (node (lf 70926889558125) (lf 8707601867903835865096) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14429642887) (lf 1135014318951071772) (lf 14429642887) (lf 14429642887)) (node (lf 7010591510958326464662) (lf 100062001020952) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7047258149) (lf 1004418174752014344) (lf 7047258149) (lf 7047258149)) (node (lf 3252619) (lf 828739303424589836) (lf 3252619) (lf 3252619))) (node (node (lf 778267) (lf 107214866595898) (lf 778267) (lf 778267)) (node (lf 68723570860061) (lf 7084387479601361141788) (lf 68723570860061) (lf 68723570860061)) (node (lf 13429788193594314407980) (lf 122606687322150) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3359031) (lf 801730899531415588) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1543577607) (lf 3506545) (lf 108864268189756) (lf 1543577607)) (node (lf 25841543503883) (lf 819740897712504848) (lf 25841543503883) (lf 25841543503883)) (node (lf 1053962173196812426) (lf 1116988373153349678) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577781943) (lf 14966030404) (lf 16577781943) (lf 16577781943))) (node (node (lf 5301723143) (lf 94568939094040) (lf 9003074085033454960744) (lf 5301723143)) (node (lf 63225878470707) (lf 136347495825424) (lf 63225878470707) (lf 63225878470707)) (node (lf 999919527894007962) (lf 1135012667535769664) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 139104664527037) (lf 111059801817096) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1946378259) (lf 94568939651116) (lf 1946378259) (lf 1946378259)) (node (lf 4362543157) (lf 6443089944) (lf 4362543157) (lf 4362543157)) (node (lf 7047274567) (lf 1004418175020449804) (lf 7047274567) (lf 7047274567)) (node (lf 3490065) (lf 6789149498030877360148) (lf 3490065) (lf 3490065))) (node (node (lf 1826959) (lf 105559559266368) (lf 1826959) (lf 1826959)) (node (lf 139100906021021) (lf 1116978477548699676) (lf 139100906021021) (lf 139100906021021)) (node (lf 110620845065368920025317422) (lf 14966734898) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3473729) (lf 1044925280483311652) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13356032135) (lf 3375485) (lf 129755660517446) (lf 13356032135)) (node (lf 1417261) (lf 1116987273641295888) (lf 1417261) (lf 1417261)) (node (lf 14698602707) (lf 105558351282228) (lf 14698602707) (lf 14698602707)) (node (lf 136905775456441) (lf 1099000918718709842) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5570256915) (lf 117658683621400) (lf 5570256915) (lf 5570256915)) (node (lf 64325524299827) (lf 94561490010136) (lf 64325524299827) (lf 64325524299827)) (node (lf 1827031) (lf 117655261069390) (lf 1827031) (lf 1827031)) (node (lf 2105583) (lf 846751501300236296) (lf 2105583) (lf 2105583))) (node (node (lf 8043618171440365453450) (lf 100066497314868) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1531963) (lf 138546787516440) (lf 1531963) (lf 1531963)) (node (lf 66528037642343) (lf 122605479165972) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522845) (lf 6936777493816350752788) (lf 3522845) (lf 3522845))) (node (node (lf 303139) (lf 10939662414) (lf 303139) (lf 303139)) (node (lf 1564855) (lf 1116987273641361452) (lf 1564855) (lf 1564855)) (node (lf 7986896979) (lf 1826904) (lf 7986896979) (lf 7986896979)) (node (lf 3260747) (lf 115459861659686) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1335431) (lf 3490139) (lf 11409063978) (lf 1335431)) (node (lf 3691372583) (lf 1135026963804553306) (lf 3691372583) (lf 3691372583)) (node (lf 1663171) (lf 981879284283686956) (lf 1663171) (lf 1663171)) (node (lf 13724936103172250681444) (lf 1004418177570586674) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13624270987) (lf 107213926793232) (lf 8560118010396182773810) (lf 13624270987)) (node (lf 130304812884109) (lf 136347495333904) (lf 130304812884109) (lf 130304812884109)) (node (lf 65426781003799) (lf 1135026961187029044) (lf 65426781003799) (lf 65426781003799)) (node (lf 16980599019) (lf 8707529810309797806088) (lf 16980599019) (lf 16980599019))) (node (node (lf 10182836931262867980292) (lf 878307490923020316) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 30239992635415) (lf 102258474123288) (lf 30239992635415) (lf 30239992635415)) (node (lf 1892547) (lf 1004384089891045384) (lf 1892547) (lf 1892547)) (node (lf 8658034753) (lf 103363488743436) (lf 8658034753) (lf 8658034753))) (node (node (lf 6936696433977169445004) (lf 138549404860468) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 9224227824150619963546) (lf 819740897712701468) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16846250187) (lf 122606553104420) (lf 16846250187) (lf 16846250187)) (node (lf 3326251) (lf 103365099356196) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2483200005) (lf 3211625) (lf 134152364916786) (lf 2483200005)) (node (lf 7046897703) (lf 102258473893904) (lf 7046897703) (lf 7046897703)) (node (lf 1630345) (lf 819750796135940142) (lf 1630345) (lf 1630345)) (node (lf 7986896983) (lf 1004411581171810364) (lf 7986896983) (lf 7986896983))) (node (node (lf 10537246853) (lf 117660831105040) (lf 9003056044246666379320) (lf 10537246853)) (node (lf 131403384971431) (lf 117653516173328) (lf 131403384971431) (lf 131403384971431)) (node (lf 1549304248486510616) (lf 864793390553235514) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 68726792364093) (lf 6936723444023752441864) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 48929945346069) (lf 819749701120606252) (lf 48929945346069) (lf 48929945346069)) (node (lf 9076653868811560468630) (lf 864793387331960856) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7852564549) (lf 1099000913752653832) (lf 7852564549) (lf 7852564549)) (node (lf 3326211) (lf 1062926485121859596) (lf 3326211) (lf 3326211))) (node (node (lf 1319067) (lf 102265521045562) (lf 1319067) (lf 1319067)) (node (lf 35738221912093) (lf 9297996768450533867548) (lf 35738221912093) (lf 35738221912093)) (node (lf 15906726061) (lf 14966669354) (lf 15906726061) (lf 15906726061)) (node (lf 3506487) (lf 828752495953510436) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2617434119) (lf 3228021) (lf 12617220156) (lf 2617434119)) (node (lf 102816082665643) (lf 981870486713761808) (lf 102816082665643) (lf 102816082665643)) (node (lf 1941645) (lf 864791188308672564) (lf 1941645) (lf 1941645)) (node (lf 66528306077785) (lf 1004413780866187334) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 95667109314694) (lf 10939170840) (lf 95667109314694) (lf 95667109314694)) (node (lf 133603213598867) (lf 783712100156669976) (lf 133603213598867) (lf 133603213598867)) (node (lf 53332555816989) (lf 9150548936441364922432) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153060609606910140) (lf 127552476479496) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 6107127827) (lf 837765199141748782) (lf 6107127827) (lf 6107127827)) (node (lf 8120639541) (lf 981902372551442456) (lf 8120639541) (lf 8120639541)) (node (lf 6912794663) (lf 1062954524816015372) (lf 6912794663) (lf 6912794663)) (node (lf 3277077) (lf 97866467393556) (lf 3277077) (lf 3277077))) (node (node (lf 2214830097) (lf 1116998268757737507) (lf 2214830097) (lf 2214830097)) (node (lf 139100905906333) (lf 783720896652492844) (lf 139100905906333) (lf 139100905906333)) (node (lf 62129856946281) (lf 14966784056) (lf 62129856946281) (lf 62129856946281)) (node (lf 3178821) (lf 1062939679261392932) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13745036271621) (lf 3473789) (lf 134153975529546) (lf 13745036271621)) (node (lf 33538124898317) (lf 837765192095219728) (lf 33538124898317) (lf 33538124898317)) (node (lf 14698569875) (lf 105560632983604) (lf 14698569875) (lf 14698569875)) (node (lf 141303956185273) (lf 134155384815704) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12013707411) (lf 10939531288) (lf 12013707411) (lf 12013707411)) (node (lf 33538930286629) (lf 94563234840600) (lf 33538930286629) (lf 33538930286629)) (node (lf 12987084341976450695200) (lf 138546787385422) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056431) (lf 1098953083654275080) (lf 2056431) (lf 2056431))) (node (node (lf 18143888187405) (lf 117658683621428) (lf 18143888187405) (lf 18143888187405)) (node (lf 94902964506261946789871642) (lf 6715389547731715719196) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 13282196226605860044900) (lf 1062972117538930708) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3473695) (lf 8560117993903508357140) (lf 3473695) (lf 3473695))) (node (node (lf 1351843) (lf 136352529055822) (lf 1351843) (lf 1351843)) (node (lf 11806492703664705601592) (lf 819749696624312364) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 111830139851395719213236274) (lf 15570821224) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3408207) (lf 129753513033766) (lf 3408207) (lf 3408207)))))) (node (node (node (node (node (lf 90119) (lf 3277139) (lf 8560118003799113007142) (lf 90119)) (node (lf 3557138469) (lf 117660831187030) (lf 3557138469) (lf 3557138469)) (node (lf 141300197728441) (lf 864785692898099244) (lf 141300197728441) (lf 141300197728441)) (node (lf 16577880275) (lf 15839518828) (lf 16577880275) (lf 16577880275))) (node (node (lf 9195012228) (lf 3408255) (lf 15570108504) (lf 9195012228)) (node (lf 59926403915789) (lf 95665028186128) (lf 59926403915789) (lf 59926403915789)) (node (lf 1999058) (lf 6443089972) (lf 1999058) (lf 1999058)) (node (lf 1153058410315186360) (lf 6124949611188743929864) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14161240211) (lf 138549404860440) (lf 14161240211) (lf 14161240211)) (node (lf 64325255864341) (lf 1116987273641295896) (lf 64325255864341) (lf 64325255864341)) (node (lf 942183) (lf 1117010363386036310) (lf 942183) (lf 942183)) (node (lf 2023615) (lf 6124985642184786214924) (lf 2023615) (lf 2023615))) (node (node (lf 85835946946058649289785356) (lf 10939531316) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 103916399648939) (lf 8043555121041219354652) (lf 103916399648939) (lf 103916399648939)) (node (lf 7449976939) (lf 12819136548) (lf 7449976939) (lf 7449976939)) (node (lf 3309861) (lf 6789149506826970382372) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335443) (lf 3408225) (lf 129753781469226) (lf 1335443)) (node (lf 127005875364007) (lf 136352529055840) (lf 127005875364007) (lf 127005875364007)) (node (lf 1459221259480481796) (lf 1116987273641852972) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 139104933028083) (lf 1062972119552196658) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 15944059559947) (lf 100066497314832) (lf 1098976173398622258) (lf 15944059559947)) (node (lf 8707709974640019669132) (lf 864793387331960848) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1108007568553951430) (lf 138546787516468) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846250203) (lf 6789140484234552836104) (lf 16846250203) (lf 16846250203))) (node (node (lf 1237015) (lf 981891931620196380) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407757334) (lf 6442876952) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990851) (lf 14966390792) (lf 1990851) (lf 1990851)) (node (lf 17249050817) (lf 9395961868) (lf 17249050817) (lf 17249050817))) (node (node (lf 846764701413179532) (lf 100066497658934) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 35738222026781) (lf 981870486713958428) (lf 35738222026781) (lf 35738222026781)) (node (lf 68727060930667) (lf 14966636582) (lf 68727060930667) (lf 68727060930667)) (node (lf 3506479) (lf 11006574628) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11074084997) (lf 3211631) (lf 115461069619256) (lf 11074084997)) (node (lf 7046897673) (lf 6442647568) (lf 7046897673) (lf 7046897673)) (node (lf 50033081278475) (lf 9298023799943902789678) (lf 50033081278475) (lf 50033081278475)) (node (lf 16712130803) (lf 1044940129527726140) (lf 16712130803) (lf 16712130803))) (node (node (lf 1140973579) (lf 10939662352) (lf 9003056046445689634876) (lf 1140973579)) (node (lf 1071961176664260750) (lf 1117010363385823248) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51133398212635) (lf 1135009369001033786) (lf 51133398212635) (lf 51133398212635)) (node (lf 114852675792886373586534460) (lf 9002758780282980319240) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 48932092846089) (lf 963864889196724268) (lf 48932092846089) (lf 48932092846089)) (node (lf 66524279136309) (lf 963875879145439256) (lf 66524279136309) (lf 66524279136309)) (node (lf 15638241445) (lf 12818939916) (lf 15638241445) (lf 15638241445)) (node (lf 3244301) (lf 90169885884436) (lf 3244301) (lf 3244301))) (node (node (lf 1269903) (lf 105564055650368) (lf 1269903) (lf 1269903)) (node (lf 68723570810909) (lf 9298023790048298139676) (lf 68723570810909) (lf 68723570810909)) (node (lf 1957999) (lf 1004413778987139114) (lf 1957999) (lf 1957999)) (node (lf 3473723) (lf 9002839860469435924516) (lf 3473723) (lf 3473723)))) (node (node (node (lf 10134560903) (lf 3375481) (lf 720964) (lf 10134560903)) (node (lf 102816082649227) (lf 783720896249823248) (lf 102816082649227) (lf 102816082649227)) (node (lf 12322920488879339913230) (lf 1116992771199516724) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 113643749955258445950943288) (lf 122609103208522) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1224996691971784712) (lf 102265520603160) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 8929061901273685835922) (lf 963856087935844376) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1567320846489067548) (lf 105560633245760) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 1056879) (lf 9002812823478508863496) (lf 1056879) (lf 1056879))) (node (node (lf 12550643867) (lf 981880387217866798) (lf 12550643867) (lf 12550643867)) (node (lf 8120639513) (lf 119854284357656) (lf 8120639513) (lf 8120639513)) (node (lf 16040911047) (lf 860280997248581652) (lf 16040911047) (lf 16040911047)) (node (lf 3473689) (lf 115458653700116) (lf 3473689) (lf 3473689))) (node (node (lf 6509830169) (lf 117658683621454) (lf 6509830169) (lf 6509830169)) (node (lf 1135012671898615964) (lf 837764092583641132) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 1657395039200723052) (lf 1826884) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3342661) (lf 9003074047650059616292) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1106053) (lf 3490135) (lf 8560136018197622521894) (lf 1106053)) (node (lf 6778429477) (lf 1135024764781297750) (lf 6778429477) (lf 6778429477)) (node (lf 1153027620231151776) (lf 963864884029276204) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16309182643) (lf 1004403883919212594) (lf 16309182643) (lf 16309182643))) (node (node (lf 5033271307) (lf 3539327) (lf 15838576732) (lf 5033271307)) (node (lf 95119232770189) (lf 102258474123280) (lf 95119232770189) (lf 95119232770189)) (node (lf 1998996) (lf 117654187327540) (lf 1998996) (lf 1998996)) (node (lf 8389615707) (lf 8707493781512778776584) (lf 8389615707) (lf 8389615707))) (node (node (lf 29138736029715) (lf 783715955829489692) (lf 29138736029715) (lf 29138736029715)) (node (lf 64324987297813) (lf 95662746484760) (lf 64324987297813) (lf 64324987297813)) (node (lf 1892581) (lf 1135026961187209306) (lf 1892581) (lf 1892581)) (node (lf 2105473) (lf 6789140486433576091660) (lf 2105473) (lf 2105473))) (node (node (lf 86322065875085) (lf 10939662388) (lf 86322065875085) (lf 86322065875085)) (node (lf 138001394393259) (lf 9297933718055750565916) (lf 138001394393259) (lf 138001394393259)) (node (lf 7181262891) (lf 1004403882979688484) (lf 7181262891) (lf 7181262891)) (node (lf 3408169) (lf 747687704271306788) (lf 3408169) (lf 3408169)))) (node (node (node (lf 872488965) (lf 3514795) (lf 103366038880306) (lf 872488965)) (node (lf 1035923583015338118) (lf 138551552344176) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12027736546106338197510) (lf 95662746533934) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16980582645) (lf 122607895085112) (lf 16980582645) (lf 16980582645))) (node (node (lf 9887652990688889487364) (lf 105557411520528) (lf 846777891189915704) (lf 9887652990688889487364)) (node (lf 61026049810471) (lf 105558351282192) (lf 61026049810471) (lf 61026049810471)) (node (lf 9076798001593970114710) (lf 100062001217590) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072701) (lf 738665111585325064) (lf 2072701) (lf 2072701))) (node (node (lf 12282159251) (lf 89620667564060) (lf 12282159251) (lf 12282159251)) (node (lf 101717107859607) (lf 864791188308672536) (lf 101717107859607) (lf 101717107859607)) (node (lf 7315726437) (lf 860290892048072712) (lf 7315726437) (lf 7315726437)) (node (lf 3187075) (lf 134149814779916) (lf 3187075) (lf 3187075))) (node (node (lf 516129) (lf 1135007172595253302) (lf 516129) (lf 516129)) (node (lf 68723570860085) (lf 1134992876326256668) (lf 68723570860085) (lf 68723570860085)) (node (lf 13429788193594314408036) (lf 1004413778718703654) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3375413) (lf 134151425392676) (lf 3375413) (lf 3375413)))) (node (node (node (lf 738671712145571973) (lf 3441009) (lf 129754720993336) (lf 738671712145571973)) (node (lf 1333122668064702472) (lf 774704900767711248) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 15772377291) (lf 963865984212058158) (lf 15772377291) (lf 15772377291)) (node (lf 16577880279) (lf 122609103093828) (lf 16577880279) (lf 16577880279))) (node (node (lf 3154239499) (lf 138549404860432) (lf 1044946171204403274) (lf 3154239499)) (node (lf 32439284441139) (lf 1135026961187029008) (lf 32439284441139) (lf 32439284441139)) (node (lf 120410684874907) (lf 105559559356480) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304224719085) (lf 101164197019656) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 84628054252200188107210760) (lf 94568939520044) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 3825655833) (lf 1116998268757737496) (lf 3825655833) (lf 3825655833)) (node (lf 1099008067021611172) (lf 1004403881369075724) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3408145) (lf 738671708923527188) (lf 3408145) (lf 3408145))) (node (node (lf 1564823) (lf 981890282822516800) (lf 1564823) (lf 1564823)) (node (lf 139101174472891) (lf 9150566931048665137180) (lf 139101174472891) (lf 139101174472891)) (node (lf 7584210991) (lf 1062972119015325738) (lf 7584210991) (lf 7584210991)) (node (lf 3375425) (lf 8560136017098110894116) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13355835527) (lf 3539321) (lf 16375513156) (lf 13355835527)) (node (lf 8633859947400709554314) (lf 963864884028997648) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12470404365078690807826) (lf 102262098051124) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 113643749955257345633878072) (lf 122609640079442) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 3422724115) (lf 107215269134360) (lf 3422724115) (lf 3422724115)) (node (lf 64325255864371) (lf 1116978477548142616) (lf 64325255864371) (lf 64325255864371)) (node (lf 778327) (lf 1135012667536048192) (lf 778327) (lf 778327)) (node (lf 115457138689183988937637950) (lf 8560117987306438590472) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12550627467) (lf 1116988376039227438) (lf 12550627467) (lf 12550627467)) (node (lf 136352328261814) (lf 136347495694360) (lf 136352328261814) (lf 136352328261814)) (node (lf 15503777959) (lf 1004400583371014164) (lf 15503777959) (lf 15503777959)) (node (lf 3440925) (lf 129752305074196) (lf 3440925) (lf 3440925))) (node (node (lf 12953329821) (lf 10939531342) (lf 12953329821) (lf 12953329821)) (node (lf 516143) (lf 981879282806980652) (lf 516143) (lf 516143)) (node (lf 7986913395) (lf 14094426194) (lf 7986913395) (lf 7986913395)) (node (lf 3342663) (lf 103365233573926) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1597573) (lf 3359067) (lf 97867943788586) (lf 1597573)) (node (lf 125355399856260) (lf 119857707090010) (lf 125355399856260) (lf 125355399856260)) (node (lf 614467) (lf 9150548925446248644652) (lf 614467) (lf 614467)) (node (lf 68727597867109) (lf 122607492431922) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10403029131) (lf 13086425104) (lf 134156257230956) (lf 10403029131)) (node (lf 103915460010125) (lf 119852807651344) (lf 103915460010125) (lf 103915460010125)) (node (lf 65426915254343) (lf 119853210615860) (lf 65426915254343) (lf 65426915254343)) (node (lf 8255266875) (lf 6567707497755597504520) (lf 8255266875) (lf 8255266875))) (node (node (lf 10182728842672787832836) (lf 837759151358033948) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1499191) (lf 1116988373152940056) (lf 1499191) (lf 1499191)) (node (lf 1876131) (lf 1135043453861691488) (lf 1876131) (lf 1876131)) (node (lf 8658067521) (lf 93467883945996) (lf 8658067521) (lf 8658067521))) (node (node (lf 103914654638229) (lf 136350381572148) (lf 103914654638229) (lf 103914654638229)) (node (lf 7010609527555859234970) (lf 783712104586002460) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15906726059) (lf 1004413778584485924) (lf 15906726059) (lf 15906726059)) (node (lf 3244331) (lf 6936741473815424745508) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1409392645) (lf 3260771) (lf 11946131506) (lf 1409392645)) (node (lf 2617548809) (lf 95660598820880) (lf 2617548809) (lf 2617548809)) (node (lf 127008023044231) (lf 95665028235310) (lf 127008023044231) (lf 127008023044231)) (node (lf 2023543) (lf 122607895248952) (lf 2023543) (lf 2023543))) (node (node (lf 95118293049483) (lf 10939383824) (lf 1044936275599589432) (lf 95118293049483)) (node (lf 11142328850567594852366) (lf 105560632983568) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 66526963769369) (lf 1116992771199991862) (lf 66526963769369) (lf 66526963769369)) (node (lf 68727329366109) (lf 9002749773083725561864) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14429905047) (lf 783720904101576748) (lf 14429905047) (lf 14429905047)) (node (lf 9076653869361651925158) (lf 100063074762776) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7852630117) (lf 122604674023432) (lf 7852630117) (lf 7852630117)) (node (lf 3285391) (lf 8560117989505461846028) (lf 3285391) (lf 3285391))) (node (node (lf 188431) (lf 963877535123947578) (lf 188431) (lf 188431)) (node (lf 35738221977645) (lf 837755299040804892) (lf 35738221977645) (lf 35738221977645)) (node (lf 13429788191944845590572) (lf 1062972118746890278) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3408183) (lf 8707664933691781955620) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2617319431) (lf 3539313) (lf 111063291478076) (lf 2617319431)) (node (lf 58827026571307) (lf 864776894657298448) (lf 58827026571307) (lf 58827026571307)) (node (lf 1941707) (lf 1135002771931267118) (lf 1941707) (lf 1941707)) (node (lf 16577650871) (lf 129757338239044) (lf 16577650871) (lf 16577650871))) (node (node (lf 5301985295) (lf 107213926793240) (lf 5301985295) (lf 5301985295)) (node (lf 92487031301390908245950482) (lf 138546787516432) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1126021967331868826) (lf 8043744292016778559552) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1153060609606975724) (lf 115457848393736) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 3959660571) (lf 1135001675037114412) (lf 3959660571) (lf 3959660571)) (node (lf 35737953542169) (lf 7516831768) (lf 35737953542169) (lf 35737953542169)) (node (lf 7047274535) (lf 122604942458892) (lf 7047274535) (lf 7047274535)) (node (lf 3522833) (lf 747678906567671828) (lf 3522833) (lf 3522833))) (node (node (lf 8191210140627507527822) (lf 107215269396544) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 106115557073053) (lf 1134992876326617116) (lf 106115557073053) (lf 106115557073053)) (node (lf 16040943791) (lf 12348547128) (lf 16040943791) (lf 16040943791)) (node (lf 3506497) (lf 1062939679261229092) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1122313) (lf 3391869) (lf 134153707094086) (lf 1122313)) (node (lf 33538124898341) (lf 1135001672419213328) (lf 33538124898341) (lf 33538124898341)) (node (lf 16309215443) (lf 963875879145439284) (lf 16309215443) (lf 16309215443)) (node (lf 141303956283625) (lf 14966030424) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5570453523) (lf 117660831105048) (lf 5570453523) (lf 5570453523)) (node (lf 29140480991253) (lf 819749693805658136) (lf 29140480991253) (lf 29140480991253)) (node (lf 70925010313305) (lf 1117010363385823310) (lf 70925010313305) (lf 70925010313305)) (node (lf 2105567) (lf 846751502642413576) (lf 2105567) (lf 2105567))) (node (node (lf 1286173) (lf 102265520603188) (lf 1286173) (lf 1286173)) (node (lf 33539064487979) (lf 1135043453861691416) (lf 33539064487979) (lf 33539064487979)) (node (lf 7584161895) (lf 122605479329812) (lf 7584161895) (lf 7584161895)) (node (lf 3359007) (lf 9002812830075578630164) (lf 3359007) (lf 3359007))) (node (node (lf 319523) (lf 7516831811) (lf 319523) (lf 319523)) (node (lf 1564847) (lf 1135001672419278892) (lf 1564847) (lf 1564847)) (node (lf 7986896947) (lf 1564764) (lf 7986896947) (lf 7986896947)) (node (lf 3293515) (lf 11140792358) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1597575) (lf 3178845) (lf 111062083518506) (lf 1597575)) (node (lf 6912598055) (lf 1135026965952036954) (lf 6912598055) (lf 6912598055)) (node (lf 1728707) (lf 9298140892434703007788) (lf 1728707) (lf 1728707)) (node (lf 13724936103172250681396) (lf 122607492595762) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 11476885643) (lf 95668450738192) (lf 8707691962986127622194) (lf 11476885643)) (node (lf 846771849111306380) (lf 138546787024912) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 65426780905495) (lf 7516979252) (lf 65426780905495) (lf 65426780905495)) (node (lf 16980599003) (lf 9002677715489687502856) (lf 16980599003) (lf 16980599003))) (node (node (lf 10182836931263069331460) (lf 89620667285532) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 65424633258023) (lf 105557411659800) (lf 65424633258023) (lf 65424633258023)) (node (lf 1892515) (lf 860277697908342792) (lf 1892515) (lf 1892515)) (node (lf 8657969249) (lf 9395798028) (lf 8657969249) (lf 8657969249))) (node (node (lf 720662262378037388) (lf 864791194952532022) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 9224227823600260169882) (lf 837755296490618908) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16846250155) (lf 1062972118612672548) (lf 16846250155) (lf 16846250155)) (node (lf 3391789) (lf 11006410788) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630683653) (lf 3178861) (lf 103366441533496) (lf 4630683653)) (node (lf 7046750217) (lf 105557411430416) (lf 7046750217) (lf 7046750217)) (node (lf 1908873) (lf 837765194645454894) (lf 1908873) (lf 1908873)) (node (lf 7986896951) (lf 1004413780195098684) (lf 7986896951) (lf 7986896951))) (node (node (lf 11610988677) (lf 119857706909712) (lf 9003074058645175894072) (lf 11610988677)) (node (lf 131403384971407) (lf 7516831760) (lf 131403384971407) (lf 131403384971407)) (node (lf 1549304248956297240) (lf 9150449853951027707962) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 114852675792889672658419804) (lf 747672310840082440) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 31337759285257) (lf 837764099630121004) (lf 31337759285257) (lf 31337759285257)) (node (lf 1515577) (lf 981886979388424216) (lf 1515577) (lf 1515577)) (node (lf 7852564517) (lf 860268902083624972) (lf 7852564517) (lf 7852564517)) (node (lf 3457287) (lf 1098955282677694476) (lf 3457287) (lf 3457287))) (node (node (lf 1319063) (lf 107214866874426) (lf 1319063) (lf 1319063)) (node (lf 68723839311917) (lf 8043645193033766928412) (lf 68723839311917) (lf 68723839311917)) (node (lf 16980484325) (lf 860285396771553322) (lf 16980484325) (lf 16980484325)) (node (lf 3522871) (lf 7305739405685070168100) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4764917767) (lf 3277173) (lf 127555966140476) (lf 4764917767)) (node (lf 96218878664843) (lf 85768349646864) (lf 96218878664843) (lf 96218878664843)) (node (lf 15839346828) (lf 100060793061428) (lf 15839346828) (lf 15839346828)) (node (lf 66528306077753) (lf 122608834805830) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9346855575561) (lf 4496719896) (lf 9346855575561) (lf 9346855575561)) (node (lf 837769598262853778) (lf 85765396856856) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 68725718605853) (lf 9298122889031309770816) (lf 68725718605853) (lf 68725718605853)) (node (lf 1139548161054703804) (lf 129751499767816) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 3959644171) (lf 864786796906020910) (lf 3959644171) (lf 3959644171)) (node (lf 66524279119897) (lf 117654187327512) (lf 66524279119897) (lf 66524279119897)) (node (lf 16040927463) (lf 1062972117002059788) (lf 16040927463) (lf 16040927463)) (node (lf 3293461) (lf 101165002326036) (lf 3293461) (lf 3293461))) (node (node (lf 4362346525) (lf 1116998268757762112) (lf 4362346525) (lf 4362346525)) (node (lf 864795044787617948) (lf 783720898397323308) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 70926084186217) (lf 12819333180) (lf 70926084186217) (lf 70926084186217)) (node (lf 3195205) (lf 1098968476817227812) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1140924421) (lf 3506557) (lf 14093582418) (lf 1140924421)) (node (lf 59927477723179) (lf 864786790262095888) (lf 59927477723179) (lf 59927477723179)) (node (lf 16309182611) (lf 1116998268757737524) (lf 16309182611) (lf 16309182611)) (node (lf 1153058410315284712) (lf 129757338239068) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14161191059) (lf 13087014936) (lf 14161191059) (lf 14161191059)) (node (lf 33538930286613) (lf 963864884028997656) (lf 33538930286613) (lf 33538930286613)) (node (lf 12987084341976450662432) (lf 136347495825486) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2056415) (lf 1062924286098604040) (lf 2056415) (lf 2056415))) (node (node (lf 33537050976269) (lf 117653516083252) (lf 33537050976269) (lf 33537050976269)) (node (lf 94905178124558541550665770) (lf 6862963500321660567580) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16712016103) (lf 1098983322371915796) (lf 16712016103) (lf 16712016103)) (node (lf 3490079) (lf 9002839851673342902292) (lf 3490079) (lf 3490079))) (node (node (lf 1368227) (lf 138549404860494) (lf 1368227) (lf 1368227)) (node (lf 96718788228421268288241696) (lf 819749697698054188) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577896691) (lf 15570108511) (lf 16577896691) (lf 16577896691)) (node (lf 3457359) (lf 134151559610406) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 155655) (lf 3293523) (lf 8707691956389057855526) (lf 155655)) (node (lf 3020201989) (lf 117658683834454) (lf 3020201989) (lf 3020201989)) (node (lf 869299194305118368) (lf 864785693971841068) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16577880243) (lf 16376127604) (lf 16577880243) (lf 16577880243))) (node (node (lf 1138699) (lf 3441023) (lf 15838576728) (lf 1138699)) (node (lf 59927477723149) (lf 1116988373152940048) (lf 59927477723149) (lf 59927477723149)) (node (lf 1720468) (lf 136347495546932) (lf 1720468) (lf 1720468)) (node (lf 1153058410180968632) (lf 76974940848136) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 14161436819) (lf 138551552344088) (lf 14161436819) (lf 14161436819)) (node (lf 33538661720085) (lf 1135001672419213336) (lf 33538661720085) (lf 33538661720085)) (node (lf 942187) (lf 9298276023513268551766) (lf 942187) (lf 942187)) (node (lf 1958111) (lf 81373255860236) (lf 1958111) (lf 1958111))) (node (node (lf 85837127537679366701088780) (lf 6442999860) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 103916399648923) (lf 774704904257503260) (lf 103916399648923) (lf 103916399648923)) (node (lf 7315742795) (lf 14966620196) (lf 7315742795) (lf 7315742795)) (node (lf 3326245) (lf 6936723459416915230756) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1597587) (lf 3440993) (lf 134151828045866) (lf 1597587)) (node (lf 127005875298439) (lf 138549404860512) (lf 127005875298439) (lf 127005875298439)) (node (lf 1459221259480481796) (lf 1135001672419770412) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16712114419) (lf 1098983324385181746) (lf 16712114419) (lf 16712114419))) (node (node (lf 15944059559941) (lf 107214597963792) (lf 9003056040948131495986) (lf 15944059559941)) (node (lf 1062952877763625100) (lf 963872580610506768) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 999917328870719638) (lf 1135043453861691444) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846250171) (lf 6936714436824497684488) (lf 16846250171) (lf 16846250171))) (node (node (lf 3691192343) (lf 89620667432988) (lf 3691192343) (lf 3691192343)) (node (lf 101717107957927) (lf 7516618776) (lf 101717107957927) (lf 101717107957927)) (node (lf 1990819) (lf 1004400582565707784) (lf 1990819) (lf 1990819)) (node (lf 17249018049) (lf 9395994636) (lf 17249018049) (lf 17249018049))) (node (node (lf 270363) (lf 107214598307894) (lf 270363) (lf 270363)) (node (lf 68723839311931) (lf 85768349843484) (lf 68723839311931) (lf 68723839311931)) (node (lf 68727060930661) (lf 1004400584578973734) (lf 68727060930661) (lf 68727060930661)) (node (lf 3522863) (lf 11006607396) (lf 3522863) (lf 3522863)))) (node (node (node (lf 10000375941) (lf 3285391) (lf 12348751928) (lf 10000375941)) (node (lf 1333096278577676296) (lf 7516389392) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 12175256455500754599946) (lf 95663954706478) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16712130791) (lf 1062972120223285308) (lf 16712130791) (lf 16712130791))) (node (node (lf 1140973575) (lf 13087146000) (lf 129749620588612) (lf 1140973575)) (node (lf 1071961176664227982) (lf 1135024762163740688) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 104576584825608357357961242) (lf 9298276008120105762874) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067245805) (lf 93467615510536) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 84626873552489231146975240) (lf 963877534184423468) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 4362543159) (lf 981890277923356696) (lf 4362543159) (lf 4362543159)) (node (lf 16443613413) (lf 14966423564) (lf 16443613413) (lf 16443613413)) (node (lf 3293453) (lf 6567779561946705330196) (lf 3293453) (lf 3293453))) (node (node (lf 1564827) (lf 105558351306816) (lf 1564827) (lf 1564827)) (node (lf 68723570745373) (lf 8043744272225569259548) (lf 68723570745373) (lf 68723570745373)) (node (lf 7584211051) (lf 1004418177033715754) (lf 7584211051) (lf 7584211051)) (node (lf 3506491) (lf 846766894463025188) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11208302727) (lf 3408249) (lf 753732) (lf 11208302727)) (node (lf 129205167055019) (lf 94561490010128) (lf 129205167055019) (lf 129205167055019)) (node (lf 1728595) (lf 1135007169977434164) (lf 1728595) (lf 1728595)) (node (lf 113643749955258445950812216) (lf 122609103241290) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1224996691971768328) (lf 107214866432024) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 33538930286643) (lf 981870486713761816) (lf 33538930286643) (lf 33538930286643)) (node (lf 1826911) (lf 1116998268757999680) (lf 1826911) (lf 1826911)) (node (lf 1007727) (lf 6936804508817045258248) (lf 1007727) (lf 1007727))) (node (node (lf 14698127515) (lf 95668451147822) (lf 14698127515) (lf 14698127515)) (node (lf 136902151184567) (lf 1117012562409111576) (lf 136902151184567) (lf 136902151184567)) (node (lf 16040911015) (lf 12819005460) (lf 16040911015) (lf 16040911015)) (node (lf 3490073) (lf 9932832788) (lf 3490073) (lf 3490073))) (node (node (lf 4362346513) (lf 117660831105102) (lf 4362346513) (lf 4362346513)) (node (lf 532543) (lf 864785690750517292) (lf 532543) (lf 532543)) (node (lf 1657395039200723048) (lf 14966898758) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3162439) (lf 93469628776486) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138821) (lf 3211609) (lf 1044926379995136038) (lf 1138821)) (node (lf 88255274414894044026257412) (lf 1135024766928781398) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1153027620231119008) (lf 1135001672419491884) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9224480056519836713138) (lf 860290894866645042) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 2885804043) (lf 105564055560256) (lf 16375513180) (lf 2885804043)) (node (lf 130303739125925) (lf 105557411659792) (lf 130303739125925) (lf 130303739125925)) (node (lf 1761367) (lf 117655261069364) (lf 1761367) (lf 1761367)) (node (lf 8389615675) (lf 6051198663690790535176) (lf 8389615675) (lf 8389615675))) (node (node (lf 29139004465171) (lf 89620667072540) (lf 29139004465171) (lf 29139004465171)) (node (lf 93089501971846011145191444) (lf 963865983540641816) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1925349) (lf 9298276025712291807322) (lf 1925349) (lf 1925349)) (node (lf 8658067577) (lf 738667309266403340) (lf 8658067577) (lf 8658067577))) (node (node (lf 103914386186389) (lf 7516741684) (lf 103914386186389) (lf 103914386186389)) (node (lf 102816351084699) (lf 783712100559470620) (lf 102816351084699) (lf 102816351084699)) (node (lf 16040960235) (lf 1004406082002976804) (lf 16040960235) (lf 16040960235)) (node (lf 3424553) (lf 8560036937906308562980) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1409359877) (lf 3539297) (lf 11945934898) (lf 1409359877)) (node (lf 1035927981061849222) (lf 1135043453861691459) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12027736550504384708614) (lf 963865983540690990) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16712114405) (lf 1004413779926663224) (lf 16712114405) (lf 16712114405))) (node (node (lf 9887652997286160605194) (lf 105564055535632) (lf 8560136028093227171896) (lf 9887652997286160605194)) (node (lf 61026049777679) (lf 963875879145439248) (lf 61026049777679) (lf 61026049777679)) (node (lf 66526963769431) (lf 981884780768084022) (lf 66526963769431) (lf 66526963769431)) (node (lf 68727732084845) (lf 738665111853760520) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14429642899) (lf 107212853608476) (lf 14429642899) (lf 14429642899)) (node (lf 135802102669479) (lf 100060793061400) (lf 135802102669479) (lf 135802102669479)) (node (lf 7852597349) (lf 122604673859592) (lf 7852597349) (lf 7852597349)) (node (lf 3219847) (lf 8707664920497642422284) (lf 3219847) (lf 3219847))) (node (node (lf 221207) (lf 864793393975787578) (lf 221207) (lf 221207)) (node (lf 33539064438813) (lf 819740900531290140) (lf 33539064438813) (lf 33539064438813)) (node (lf 110016824881924623630630956) (lf 1004418176765280294) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3391797) (lf 6789203550022498926628) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1105927) (lf 3457393) (lf 134152767569976) (lf 1105927)) (node (lf 1400875) (lf 783712100156669968) (lf 1400875) (lf 1400875)) (node (lf 14698504331) (lf 9150548926545760272430) (lf 14698504331) (lf 14698504331)) (node (lf 16577880247) (lf 122609640030276) (lf 16577880247) (lf 16577880247))) (node (node (lf 5301723147) (lf 138551552344080) (lf 1044950569250914386) (lf 5301723147)) (node (lf 32439150206995) (lf 136347495694352) (lf 32439150206995) (lf 32439150206995)) (node (lf 138003407790235) (lf 105560633098304) (lf 138003407790235) (lf 138003407790235)) (node (lf 141304224719037) (lf 103363220307976) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 84628054252200188107194376) (lf 94564442988588) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8120639543) (lf 1135012667535654936) (lf 8120639543) (lf 8120639543)) (node (lf 1892455) (lf 860290892316508172) (lf 1892455) (lf 1892455)) (node (lf 3440913) (lf 9002749779680795328532) (lf 3440913) (lf 3440913))) (node (node (lf 1826967) (lf 981891934036115520) (lf 1826967) (lf 1826967)) (node (lf 103916399599773) (lf 9298140883638609985564) (lf 103916399599773) (lf 103916399599773)) (node (lf 7449927727) (lf 1099000916034355242) (lf 7449927727) (lf 7449927727)) (node (lf 3408193) (lf 9002857874867945439268) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208417415) (lf 3187075) (lf 13288308806) (lf 11208417415)) (node (lf 8633913990596238000266) (lf 94564442800144) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12470512451469747699730) (lf 1116994970222805044) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 136905775554793) (lf 122609640112210) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5570207763) (lf 10939383832) (lf 5570207763) (lf 5570207763)) (node (lf 33538661834789) (lf 1134992876326060056) (lf 33538661834789) (lf 33538661834789)) (node (lf 778319) (lf 9298276011418640646208) (lf 778319) (lf 778319)) (node (lf 2105595) (lf 8707691939896383438856) (lf 2105595) (lf 2105595))) (node (node (lf 14698111115) (lf 1116999921649516590) (lf 14698111115) (lf 14698111115)) (node (lf 16644513974) (lf 138546787385368) (lf 16644513974) (lf 16644513974)) (node (lf 9076870068535266164902) (lf 860288693830090772) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473693) (lf 134150351650836) (lf 3473693) (lf 3473693))) (node (node (lf 12886220956) (lf 13087014990) (lf 12886220956) (lf 12886220956)) (node (lf 1581247) (lf 94564442865708) (lf 1581247) (lf 1581247)) (node (lf 7852679251) (lf 14966997074) (lf 7852679251) (lf 7852679251)) (node (lf 3162443) (lf 11140628518) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1138823) (lf 3391835) (lf 101166478721066) (lf 1138823)) (node (lf 1026915284114751620) (lf 119859854573658) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 680003) (lf 9298122878036193493036) (lf 680003) (lf 680003)) (node (lf 68727597867061) (lf 1004411580500721714) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11476770955) (lf 89620666875920) (lf 6936804531906789441586) (lf 11476770955)) (node (lf 130304812884133) (lf 6442876944) (lf 130304812884133) (lf 130304812884133)) (node (lf 48934106488855) (lf 119854284357684) (lf 48934106488855) (lf 48934106488855)) (node (lf 8255135803) (lf 6789068426640514777096) (lf 8255135803) (lf 8255135803))) (node (node (lf 10182836931263069331474) (lf 878304192388087836) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 31339772796967) (lf 1135002771930857496) (lf 31339772796967) (lf 31339772796967)) (node (lf 1925351) (lf 122608163479612) (lf 1925351) (lf 1925351)) (node (lf 8658034801) (lf 97865930522636) (lf 8658034801) (lf 8658034801))) (node (node (lf 103914654638221) (lf 136347495456820) (lf 103914654638221) (lf 103914654638221)) (node (lf 9224227824150620029098) (lf 9150368772665060474908) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16040943819) (lf 1004418176631062564) (lf 16040943819) (lf 16040943819)) (node (lf 3260715) (lf 97867541135396) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2483134469) (lf 3309923) (lf 127555295051826) (lf 2483134469)) (node (lf 7046750245) (lf 3489857552) (lf 7046750245) (lf 7046750245)) (node (lf 1035945575395639430) (lf 1116988373152989230) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8121147479) (lf 1099000916973879352) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537246859) (lf 13086867472) (lf 1098979471933538360) (lf 10537246859)) (node (lf 11142328850567594819598) (lf 1116998268757737488) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1549304248956297302) (lf 1135007169977909302) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 68727329366077) (lf 91268592222216) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 963870385950048390) (lf 94568939159596) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076653869361651925142) (lf 1116992771199516696) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7315693637) (lf 122604674056200) (lf 7315693637) (lf 7315693637)) (node (lf 3293443) (lf 846753701665669132) (lf 3293443) (lf 3293443))) (node (node (lf 516111) (lf 102265520914490) (lf 516111) (lf 516111)) (node (lf 35738221977629) (lf 837755300114546716) (lf 35738221977629) (lf 35738221977629)) (node (lf 13429788193594314358828) (lf 1099000915765919782) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3424567) (lf 9002812838871671652388) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4764803079) (lf 3539315) (lf 115461338054716) (lf 4764803079)) (node (lf 90068884478223274941366282) (lf 85767141687312) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663117) (lf 1135002771931398190) (lf 1663117) (lf 1663117)) (node (lf 2039929) (lf 134153237332036) (lf 2039929) (lf 2039929))) (node (node (lf 11745222795) (lf 95668450738200) (lf 11745222795) (lf 11745222795)) (node (lf 92487031319405306755432466) (lf 1135043453861691408) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1126021967331803290) (lf 963875879816708160) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 9445872513900345131196) (lf 9127526408) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6107144219) (lf 95668450787374) (lf 6107144219) (lf 6107144219)) (node (lf 66524816023605) (lf 136347495546904) (lf 66524816023605) (lf 66524816023605)) (node (lf 7986798663) (lf 105012756447244) (lf 7986798663) (lf 7986798663)) (node (lf 3178773) (lf 9002758786880050085908) (lf 3178773) (lf 3178773))) (node (node (lf 1318945) (lf 105564055928896) (lf 1318945) (lf 1318945)) (node (lf 139101174472877) (lf 1134992876326748188) (lf 139101174472877) (lf 139101174472877)) (node (lf 16040911023) (lf 12819300408) (lf 16040911023) (lf 16040911023)) (node (lf 3522881) (lf 1098968476817063972) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1140924423) (lf 3416479) (lf 127556905664586) (lf 1140924423)) (node (lf 24741897609229) (lf 95661001654288) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134419) (lf 981890277923356724) (lf 14430134419) (lf 14430134419)) (node (lf 141303956283577) (lf 127550328864831) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10134659219) (lf 119857706909720) (lf 10134659219) (lf 10134659219)) (node (lf 64324987412517) (lf 837764092583575576) (lf 64324987412517) (lf 64324987412517)) (node (lf 12987084341976450695256) (lf 119853210615886) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2105535) (lf 846751502910849032) (lf 2105535) (lf 2105535))) (node (node (lf 15944730714125) (lf 105564055535668) (lf 15944730714125) (lf 15944730714125)) (node (lf 32439015923739) (lf 6420241642551826022428) (lf 32439015923739) (lf 32439015923739)) (node (lf 7584161893) (lf 1044940126843371540) (lf 7584161893) (lf 7584161893)) (node (lf 3408159) (lf 6936804515414115024916) (lf 3408159) (lf 3408159))) (node (node (lf 352291) (lf 13087146062) (lf 352291) (lf 352291)) (node (lf 1581121) (lf 7084369473998944649260) (lf 1581121) (lf 1581121)) (node (lf 8255332403) (lf 1826908) (lf 8255332403) (lf 8255332403)) (node (lf 3342667) (lf 11140825126) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1204363) (lf 3277149) (lf 11409227818) (lf 1204363)) (node (lf 6912663591) (lf 10939662432) (lf 6912663591) (lf 6912663591)) (node (lf 178127595151426) (lf 94565516967980) (lf 178127595151426) (lf 178127595151426)) (node (lf 13724918087124272316468) (lf 122607492628530) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 13624369291) (lf 3489947664) (lf 9002839868166017318962) (lf 13624369291)) (node (lf 1062952877763674276) (lf 100060793061392) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 103367511432038939215151126) (lf 136347495694388) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980598971) (lf 6125057697579801018376) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537312403) (lf 107212853329948) (lf 10537312403) (lf 10537312403)) (node (lf 65424633159703) (lf 5234917400) (lf 65424633159703) (lf 65424633159703)) (node (lf 1990891) (lf 1004392885984198664) (lf 1990891) (lf 1990891)) (node (lf 8657969217) (lf 108861046964236) (lf 8657969217) (lf 8657969217))) (node (node (lf 846764701413228692) (lf 100066497511478) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1548349) (lf 864776894657495068) (lf 1548349) (lf 1548349)) (node (lf 15772246187) (lf 1099000915631702052) (lf 15772246187) (lf 15772246187)) (node (lf 3359023) (lf 108862657576996) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630814725) (lf 3244397) (lf 12348588088) (lf 4630814725)) (node (lf 3825508361) (lf 5234688016) (lf 3825508361) (lf 3825508361)) (node (lf 15570878600) (lf 9150422825756193669166) (lf 15570878600) (lf 15570878600)) (node (lf 7986798647) (lf 1004418178241675324) (lf 7986798647) (lf 7986798647))) (node (node (lf 11611119757) (lf 119859854393360) (lf 1044938474623008828) (lf 11611119757)) (node (lf 131403384938639) (lf 136347495546896) (lf 131403384938639) (lf 131403384938639)) (node (lf 1794139) (lf 9298023806540972556346) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658419772) (lf 747672311108517896) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 48929945329673) (lf 864785697394393132) (lf 48929945329673) (lf 48929945329673)) (node (lf 35737953558581) (lf 102261024309272) (lf 35737953558581) (lf 35737953558581)) (node (lf 6778560549) (lf 1004392886252634124) (lf 6778560549) (lf 6778560549)) (node (lf 3211529) (lf 1062926485121892364) (lf 3211529) (lf 3211529))) (node (node (lf 1319055) (lf 1116999922454822970) (lf 1319055) (lf 1319055)) (node (lf 68723839311901) (lf 864776896805077020) (lf 68723839311901) (lf 68723839311901)) (node (lf 15906676909) (lf 1004400584847409194) (lf 15906676909) (lf 15906676909)) (node (lf 3359035) (lf 828752497564123172) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4765048839) (lf 3309941) (lf 129754989428796) (lf 4765048839)) (node (lf 129204361732267) (lf 85769423388688) (lf 129204361732267) (lf 129204361732267)) (node (lf 12322920488879339946054) (lf 963870381587218484) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 66528305946681) (lf 1062972120894373958) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 18143082815497) (lf 13086654488) (lf 18143082815497) (lf 18143082815497)) (node (lf 1089973376620322978) (lf 819740897712504856) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 68725987057693) (lf 981890279399964736) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153060609204256956) (lf 134149546344456) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 6107389979) (lf 95668451000366) (lf 6107389979) (lf 6107389979)) (node (lf 4362543129) (lf 117655261069336) (lf 4362543129) (lf 4362543129)) (node (lf 16577798375) (lf 1099000914021089292) (lf 16577798375) (lf 16577798375)) (node (lf 3326229) (lf 103364025614356) (lf 3326229) (lf 3326229))) (node (node (lf 6509830173) (lf 1116999922857476160) (lf 6509830173) (lf 6509830173)) (node (lf 1135012671898730668) (lf 783720899605282860) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 13577380161132323242088) (lf 12617244732) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3227973) (lf 1044925280483508260) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1677795333) (lf 3539325) (lf 127557442535506) (lf 1677795333)) (node (lf 59926403964941) (lf 95662746484752) (lf 59926403964941) (lf 59926403964941)) (node (lf 120410953375891) (lf 1135012667535654964) (lf 120410953375891) (lf 120410953375891)) (node (lf 9445854497302812360888) (lf 134155384815708) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12013723795) (lf 10939662360) (lf 12013723795) (lf 12013723795)) (node (lf 64325524332597) (lf 981879282806915096) (lf 64325524332597) (lf 64325524332597)) (node (lf 876645) (lf 9150566962934502342742) (lf 876645) (lf 876645)) (node (lf 2056383) (lf 1044909887320719368) (lf 2056383) (lf 2056383))) (node (node (lf 51129237020685) (lf 117660831105076) (lf 51129237020685) (lf 51129237020685)) (node (lf 94905178124558541550665754) (lf 7084324429206577840156) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16712016101) (lf 1004393987374891044) (lf 16712016101) (lf 16712016101)) (node (lf 3522847) (lf 846758099980615700) (lf 3522847) (lf 3522847))) (node (node (lf 1400995) (lf 138551552344142) (lf 1400995) (lf 1400995)) (node (lf 11806492703664705601568) (lf 837764095133827116) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16846332147) (lf 15571083368) (lf 16846332147) (lf 16846332147)) (node (lf 3490127) (lf 6936804525309719674918) (lf 3490127) (lf 3490127)))))))
set_option maxRecDepth 524288 in
private def p32275 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a6e54d80811d9d3a361b78327062a2ca41f78a9b23f2103404081bb03da2eac7468e9d1dca109477d4e8d9d1a3a667798e99084a3b8a746c3b30d6e31bc1ca828f051a3a6c0be8e8ca45f08a4115800d0a1a0852742cca71f063fac742804b06e20fbc54d8b29010210340f681230032021475b522d807a48ae30f9229884e217e8db885ea44f03b49014e8596520dc49108bab132a2a6c0408e851fda3fec35b8ffc9d0b15248fd8215008a3a12912c4b1193d488e8be878aa44307b487b521fa366217a90ec06b243245ba343c0670d0d0afe38582bf03a9486e039856d086d486606c80d70051485e00a8513220148567b4905b02fa3c9a909c155031148460ef882f0312483e3ec8772830f06241438186a3ff07ac8ff520d8d3e0e5a27ec4e909f9482e413886990d621a2904c5630b01481e033804301091096208803d0216109416a90cb0fb5481637886f90da9480e208803d023246ac212520189e6194421884aaa3ff13a439084f922ba43b28fec41b0b3e14a28fdc049053244021ccc3f1073147e602291f780ce0212748c5890116142c12b88390f371f2c3cd4e859d763a440be8e84a3eb005400e8084a3e747b48f751f1803202128f7c067045d47b62b585670e1547ae12d839685ab07e416a51e9850e3c2a8f3c69f07314796392840aa3c707f42b1822aa3c303241f585cd0e3a458c888c5e70f3f44443cf51df81920ada1cdc3f1073547761f8869f0735476e0b281a0a3b3167c050826ea3af1c3c30b86c0858f0fd416351d587de07b4203421783f6152c10b51c7a38e47328e9c2c323a3175c2ea8528a39f124425d51cd83ee022c12c472d84fe1cb28e5c437087d47265768a4901522c128e3d10d0e8543a67ae8ecd027e411a1a5d0e90696471c62d836318c9471e1a4835118f90d2e8748b2916320d2c58e51c58096048a8e1c6f90dde1a128e0c7110d8146fe7f7823d20d1108e01c8422a37b0fc42ff8603072d46ee0fb809304b146e630084868e5b14dc2c4841103ee022c01c872ca36f20843f151b58a9618ca8d9c8210eb946c60248210a35f151c3698632a35b10440bf912f229646ae3f2875f8f961d7a8d4c5170a321aaa879c56d21e5469e39286daa34b17341f680c90569468e43a8877109546861ec919f8e4a43da1ffc71307ce07ac1de83fea33b17342d585e4a3371c541fe519989d21c7427d51978822108e29b8422a21714d48854757a1961d5a8cac6990e461c2a8c9c41909e610da8c8c6730cf61c2a8c7c13f023146360498256a19721bc3d4500183f6012c10a4f89a00208fc11c8f88a003400411a8fba9faf3f5c29e853921953f5e7ea85351fad462e7ce82351fdd4626083848086470fac191473f8e7e1f728acc3e722b1461e0198422a30b10640368436a3070c9c8795181809244028bfc7cd22fb220c3cf517b904a45e643b876aa2ef1c7427485cb08ca45d62f39173a2221fe234cc69b0d3214a28b8c5970bb145be0fe822ca1e707f4879516d87de1c9c1b3840ea2d70fbc20751698a8619e42c0516782ae13228b2c5cd0bcd458e2e6821b056d4586350847909a9457e27481eb22b213ec8aec7d5105720b4415515b87d60d1c8acc1eb0801455e1f5821b0b9a0adc0da8324a2ab1a5c0af837ea2a708548a8c04b0919453e2be867ca29b18b436c41a58c1a041c17041a3834606ec0d251438a16450c2da514b85f24526076811aa28f156c02f842e8e7f21c439f468780e610fa341c6870de21a0a3c0d1350f0120fe35a85b48e671ccc41f85b0a28b1f9c3ed441f8822107a8a1c83d10de20c28a0c1f3006e0a1410744278822109a89fc0c1031a064c0ea513d8716075289dc18309c544e621185b5226f1f7c89ac861107d44c60cb80c08f2744c43c947358e6a2174310472d84b21e4c39687db084d44ce32a8135066d1fbe3f7913190de1f6a897c53b007a109a896c60b0d520b8a895c655026a12a2894c0e510ea21dc3a6475b908e1d6a893c0b1224b1fbc4378742a24719bc33a870aa2431a7426a511f8a8a084a2dbc097018116ce2b1832d00de08ba27fc5b709fe16ca88ed1190245446e2c385b4a23303e407b81d4a22f07ec10846df87ea0b1236ec6dd0dde1b7a88ac0710051438610090e0a2271bb42f388812223220c424510f90de1fba3f3c72d0fcd443643787928fe31fa43f851078b12441a885c6b70b69201639a8804a213154c216483b862a08ba397c72f10751fa639787e8a20f20f42da51058e721e62787c02d1e1d440e38885e68feb3c6c14b8f2a85830fd416047398e721fd23c4c86f0f111e564308794a20307ec10b50ff81ce43f6414875190a21d4287dc12f026600a287cc131025a00a287bc3ef081943d606480e4a1e701cc11750f1879607b420650ef8f7e220c43950ed87ce0ffa875c0fb05c143a687490eb06ba0d1459650eba1d232ac1a18b4ca1d30d5c19f8355166d439e78a8285204943967858fab04fe3e4a871c2851e59438607d860305c1437e0de81c30341436e0df81c503413ee686d8fb921be3f3c17490a2a1b7436c17f82e705f63eda86cd0d905fe0bec7d650df85da0c0c7d850dd9f360bdc8164fb99f72436e86d82f306123eba86dcfc505de427a86ccf990612413a7dccfb9212e0bdc85944218822108286bc27d05063e4a86ac1eb07f9) (ReplayFast.packedGroup 6 0xe061f48380898f13ac263449f89da127a230c4ef08c1117e277845e88cb13bc2324447882a111a225c415089511c620b847089f313a427c44f789d213da8f3c3f1241944862789120a3cb0fbc8f251d983fa47ba8ddc1ff23f946c61f891e6a30715b48c151a183f646c28c4c1e9233145663909158a2c316348dd51558c1a4622897c411225d450629c9140a25b0804896514787d2455288fc1fb223d44ce2099146a25713c48b050f18096445a161c3f505850b261fa82c8842b07ec10a421383f6084a134c1ff04d109b60ff826c84d707fc13544d189e21342229c41b08a543ae10090ea866b0fcc19a433987e60ce219dc3f306750e761f8839c872f0fc41cb439587e20e52117c1fd045d08ae0fe822a846307f4118426f83fe09ba16ec20105b90b8610082e089031074240422983fa08a2256c4f3095912ae27984aa895313cc254433387e60cca19bc3f3066d3f661f890f085cb080417242df84020b7a171c20105c509c60ff8270886f106421b44a589e61292253c4f3094d10261f7840888170fbc205440787de101a26ac4f109a9134e27884d289af13c426b4fd18832486a7e3c54923f53d360ff91d89e97152c8004efb83da468274cc4f32255069610081a490330fcc89945b383fa16ca0cdc19b084b329c5948e9906de0f2c637840307de26644ca8819193e10947c18fa5023e04840c7832d0962075464892012439066e0cd8b289d5717c4360419b83363aac03a8e9906de2eac0ec8ca70d16327c274871309be0afc6488129096205348f584f8857f13a4895847308ce32640ab84c7102a220c15f4eab821210920cdc36f1756329c0cd8eab1df63d32755c04323e2048a0cdc19b1e89103e2a1863283372a6c0408e9f064e3a8c2f885f91d6a120c75541118222066c7cc422d80d645ba0cdc40f03360dbc65381111f8e2ca411683cb18de109440cc0750d1e3a6464f84e91f4a091c25887911922214489584731032119c64c84d902be131a212cfa51e8a04fc750422d97560dbc5948ca7084a08b45f98a9b01523e0c7858f4380ce0104042422d994e2ca41b78403175610941f783c9045a3e0a15fc82309f508b65d58b291d320dbc18a8995064e0cbc1968067010a003c0088041045a324464f84b11e9508b6895920108e611d41168173057e075435582b90b220a82212cf43064e10927a1cf431f1604fc74f4425862a3f447478ea3084a3aa27e8cc9f09be3f6409f8f4c9e973d2c7d984251fa13f1e7e38f8524722ca28f5c8270ec721ac3b14fc786de2ca41f789951f62010c74c8fc702460f2c64f91eb192212c49038f8aa3d744ac32a813508ea481c171833a9f8f010c8f84e9989e63a646cc4fb1a4662ca27abcbab1df63e9a162c229045e159c1624f55a1e608bc2b1843e881f044491842119f5a1ad47d34111833604445948a9b01023fac8fc8ecc8223103c5948995194e04445f9821104263c16022883b8a921dde6518a9b0b56020476e411186de0c541b88b29132a0a541ea8bab022246d42a586030eed04465d58b2910763c140888ffd24563fba7a9c2c101b20212782cf571e0a3d5430f8039245120ee1b78315064e20ea3bbc215008a1dda41dcbab165247e43bbca9b01023a4c76584251da11dce3bb81b8881f2ca41cf8995194e04240258215042214347428f5307de0f241ea840f18de2eac8e281d701d2006454d8085193e020426f8eb910761dca7a9cc7d073e0f9c65387151652078c1fe87d110d61d8c74289950096084410a85450a2204248238f5318ca049c0a38075087e43cc7f54f5385162ca44ca83f31ea6047c1e782e3193e44cc2588c909ea70fcc1f091c501ee03ec07c83370df20e72742c9950096084410a854b06e20f543f1d1c50f5303f4242477382aa1a3c1f481890ee61da43ec888310fe1efc1bf82d50f5221bc42c861f2382328a0cdc19b24620fbc2048e8503363d4c9188b29194e0dbc3f1923724460c9c7c147e3862a3e1c7a483271f6203b416a87ab10421f8c7e390a9807a109a801c11b1f7f46ac2134f53994e120c91883ef1ea6102c7df81ed193e137c5d54f5396520dbc91a8f8b1afe44ac74cd22519211d76410875d02313a362a18581081b1464319419b9d0a265465391b50a9614642fe86030bfe08541099001001a01240228b2903360fbc54d8409081a02041b781bb03da0c541cc8bab18de0ecc74c419b965231f41b8819b1d723d4c09f900283372654117822d062a0fcc8f5833718de070c0de83a7033642a47bb9097084a2eaa742cca71d0a3a3491a923107de10249188b2906de0c54193923b246e488e1f783c707662fcc6378a9b081a02040dd8ef3072a30dc12783ed01920ac49118246a4773f3c7a48fb101da0b543d4886f10b2187a3c7c86b0f1d48e69038a9b01023a9291bd221175548d6594920724672a6c0408ea0a4630dc47cc480d905a20323dbc86b0f6d3bee26f8c9e9d1b3a144ca8ca71d1a012c10a85491df60dc4858d231216642c435a90aca463413435b904e9df7265402582150a1a08441f78b29240e2a6c0408409081a0dbc0dd81ed064e048c5d58019045a3bcc63783b31d9d3bce12d83949d1b3a341b88b29153647e474dc0811d993a361f78b291d363a342044e9b932a2fcc10891b1008a3a6c1e383b1175631bc0f681650335)) (q (ReplayFast.packedGroup 6 0xe7c1eb85c118fa43b43ea87530ffe038c231925381464946220845ca49f16f431886d4a4972eac64f811124962a6a926d18922f6062a925c1df073e492463e83d7079a2fcc63780a902aa062c8bc88252312328a924c72121da491e8ae84faa48b032c23152439946321c38e80cb0b9603943a587510ff220a423184fd088212c42688473192149066518c872312032c3c5523f909e179a91ec85f083d48ee42f8622a4731f5c42a523781522fca91ac04523f51d868bc8760a46704240ce5231a3e613f2916c7670fa948ae76f86b51db948a60d88380a44b172c2f3522389f647ce4158852a3df1fe43a551678ba20ada8a5c56323b13ec6412885722f2208c3df839f079231bc0aa868f0702062c361824f0146168c1504f57852a46827a9c0e518cb46742f34777900a1f82123c68d098d066e8d186c282232ca47d8811123de091a088c371048e329c1ea8bf30222084c88b8549008a1ddc5944111867a091c088914b0335091e1238c6523e631f2632c2471756327c6538f5709be1c4c0ef916b037a06fc6324f058d863aae42b88248f1b46243c5d0fd01c9091e1238b288d1708f47d44247867a0dc41b79167194e091c5f982131e0a445a123c1111756327c65384df0e260e7c1e4828b18de0fa40aa878b048e2a6c15fc0811db1091e2f591b503be329c26f871309d21a2c03a8045048e086415f8f5309f2422480f8c37105617b415688368f171a2c3c5878d0f7e215c755837ea2cf0dbc8b38baa82232ca40888fb198fa0e7c653871503c60d7c1fe87d50ea6078c54d80811f6148760658c86a3e70f941f0837323e5486e8db877aa41b1e6c3be51f3a3e62ca28fec04b23f7151410a51f386be3e6414a82970516075e8269017207e1cb478c41118222329c8f991ef03ad47e60b38c9883af2eac8b581d7037a06fc64f871309be31965948a9b010213a476c804523f2085488b80850a220f24145801905c631bc160833307d2055461b8c65019213ec093873b104547ce0888f5723df07b48b551e980c601940ea51df8a82160287fd0ff2311474e0dc8836a35b038c2f2919d8eaa21528cdc0170109463e29d922a8a17211c28551878a824822088c11106e1454e308848c9f63321c41dc0cb01c90446088883b07aa3ec48a58045222d452e10c83cb1f4a2ca41b78c9f0962324409a86551d3211d419d810705c53ec61ea8bf307963ec4109911f222e46842878549001e09bc8a5483b907614ac8a99187175546367ce853b1f59461e594836f22cf0afc7d2515f89be13e28a5ce85047a3a1c76e827f1d8d3a16794909104fe408a41dcbab16520dbc7ab8e851076011410a854b057e4194844922d1ecd0afe64f82bf096213cc648483b994e327c8a5821310762fca8a5c4df0e2607641e48c6f0d1e2a6c0408d251dae12c48a54f579eae329a15fc1d9194e327c38984df0962324474c82bf08e61a3464c515b8f9220ba212c1070c1a0b8a088c33d022214ac21291538426085414b804515361b148a7c08116511b1676e85371da11096362833d08491b166538bab165248cc03a833d073e327c38984df1f3a091c29b853b0f1a215c362514d89be3e9a8a5c2bf192144fe36085350d8544e6023913e9d2307dc7485131882244e2162c1fd05893d560fe8f54a2130fd48e950f583fa47ca86ac1fb22a53bce0fe921c911b00bc8c7488b8e22467241fc535107d22261f3915e910f0fc47794885850647a2441c3ed23bd22061f3919a90ef10448c34875807a46b2438c58d231921be275916690d7104c88448638e42456a430c0412261217601e914a90a3191c8a7482d8e464532200c3e708010ad61f682b484b307dc12c425783ee095a410c1e721e913ee27484fa8857104c215442f882610ba192c3eb064908860fa8220856f0fb415b42b187da0ac2224c41508910c861f5832086fb0fa41be42b387da0aca107c1f3041d0b5e0fc82d690370f9c86a43fd87ce0ff21fdc3e707f50fe61f383f88fb300f4210446f882e11ba216c413085911ae20b846a88db105c23644c989d61322231c4ef08c51dd63ec87748faf1f643eb47c98fb21f223dec7d90f791e9e3ec87a68eab1f643aa41b9905a06e23b8c82d0ee11ffe41687fe8f9720b440d4753905a1d4a3b3c82d0ecd002e3e5800a8f0f1f2c3c347498f961d223a0c7cb0e811cde41087368e8f20843a348079042201a030c85100c1213e428884e8ffb21443fe47a390a21e8a3c8c8510f211ec643587b0901721ac405485790ee21d240bc877102d1f0643b87c08f5f21dc3d7479d90ee1e72419c88310651cee441873a902b220c40a47f991061fe23dfc8830f7d1ece44187b2908f211c42e481f908e207a408c84710211d1643087448ba721c42e9480f90e2203a3bfc86f0efd1cae437872a900721bc40146ed91121bb2422c88d0dd920e644286ec906f222c3764835910e1bb2419c8810dd9190e43186428bf7215c2fd45d3908a174a285c8350a1520c6419850a8eff20c4285477d9072142a3bdc8370a1506e63be81b88ef31dec0dc47758efe06e239ec77903711cee3ba81b880c31cf4030400b8e76002a39bc73700151cc6398800a8e571cac005476b83be13a427d882510ee1dac0aa818910ea1a3c360882311061efc17c837e87070fa41c1437b87d20dea1bfc3e906fd) (ReplayFast.packedGroup 6 0x115c22d908d20be13641d88c9918de059c2f4526d82223c6c1de83b118fa31bc8fcc1ed23b51dee3bd8ca7110e0444648c0bf25711dee39c8c9f19461c7454d8c371652221c05f877b18fa07b48fc8f268e732a6c61b8b291946327c443811113322654051873917e632446538efb18fa068c86d92bb258231bc0b2869f0732477407d8265258a49b414092c708aa16f426b8c99024244040148fa109823e8c24181a50db2088c95652c78dba4b0c7d5526d8e3a495c3e9884f24d94b162d18285050e1b747cd92c38096085a960cbf30e3a04441b983a324ae1f4c42792c11e9a49b4051925aa5831b7c80c85c5257f09fc2f252bba4920a1c140908d1f4e16f492fc04b2201324639c8bf30146327c651871d153630dc443925f18fa0ef41ff8c912491497e39c8bf3194616ac64f871d110e04440f690f70dde497a39cc0a3193e328c38e8a9b186e2ca444381110e7231f43bd8ca7257317040d182a71e961b72956c6f3058d1dee08890db0ef631bc1d3924924ae324664889978faa264e41584fc8ef7059495647398146328c38e8a9b186e2ca44438111132e264c0f68efb21ee329c379927b23f231bc8c4868f1046209441487bf102a215c42781a10346436c0a881670dbe326412784c709920e0c2fc808d2572179435e85e30b8e172c2e4852f08921ce43bd52b9a0b6168c35b82a71e96423a61bc1e9193d2ca661b8ca3153603244438c9f0e3a4aec63e92b901c64adc93f874b22fa469413e8bf3017e2ca295cd2bb18fa1c742e680a316522fcc95c85e5109221548be87d7234a09ec92b52b9850e09fc92b917f23492ca695d8c7d0e3a032408892b9231213f46488ca71652469412785c105452ca63d2917d0ea61f340729159028a2ca2648c11121be47e426c81bb19322ca42588c91257b11cc26a86f909514aee38e8efb194e4aec05192b70b5602fc5f952bb9df6329c0f6871d022247e48c488292572213c4458bf2a3f3044426c91f903414ae62e68823105245f442791a50bca093c2d182a2a56f03242e691aca56b0efc38a90ec8b9f0ecc2e752438192038a920c70105912eae26f871309f5221e64f8ca315362eac4438ca7165202040ed924109b6326434e9242910f1c740ed811109be4a0427d8c7d20b60f1c1d98bf318de4acc61b825b24f643dc20481bb037e0dbc4438327058149ee12d86ef0de60e6c0e2927aa56720a44278751104645f406485cd25634594957c883047a0392940c3bf25014ab612d92aba4f64aa637d839aa54f1a3c1c052a58b2a09aa951c715254343b4361929f90ae1f3a90ed21d24f94a7691885e4a53713f48f5814ca53302ec090819c9e0b1c747829188a52f1104231528f81524a3a94ac2c1058e175413752938f0e1f92948d0fd09f94a3e064825101c64a368d2928ba2fa1d2a944c25f0b4148b6916814ca50f43e419c528581aa1192941c4df0c7d4a060ee84df2491054e0a981888c7f077c0549189249a20a40d8875101c5173e347815507d2137c38981df09d2208c41287bf22f2215c1c0837f0312062c36186c1227e022c2c485f101da16c441e910d21961dfc12b82d50c7e173c41952458b96491293fc0c924fb43b492c80e2a4f3173493c527b84b61b7a93cd26124ef48e42f2527582e2135a907c6c310ff483c43f527382be1a5c1c0527180ce45ba92ecf0509f5453e2b1916e82230e7c651914f18fa327c0f581110e1a43b43ea8a9b0fa6213c3ff875324ba321a937c4290ae2499e03a843ea29f453c64f811119461c941ea9267194d49a62a48212a4bf2a6c64381e90196172c2f2885310561ffc27d846309b2110464c923782ce135a8a7cc9f02221c34651914f0e520e7c5d58c7d24c21f543a981df246d49562e58462a46f2a6c64380cb0b96038c92a9236a29f2eac64f81110e4a329c26f81df1536453c9204fb182ae1374103c68d09910446088839f19463ec410383d918fa1c7c64f81eb24be43b2103cca302220e7c5d5820718fa077438f926124bf1f543e98753109e2a6c64388138196172c07282430bcd081e5d58fb102220e7c1eb83cd17e6081c64f8ca318de055454d8bf301520fa44098c86a49b077c926481383be1c7427480cb0b96038c3a5874d0ea21fe439d9179105211940c284fd027603ac24b84bb02321d7c4094fb199460e7c65387111f62327c9348c7d03d643b43ea87d30ffe213c54d925f194e1c445f985ab24db17942e58c86a4bf1c4405f925f190e168c935c0cb0b96494423152699946329c7d88c9f07aa499e5f985ab0e22497a914c68f11161734128884922fa1efc91482b4a4bf2a6c64381e90196172c2f288530ea6453c0724fb18222080c6518ca70e220e7c5d58c9f09be077c27d924924be31f42d58fb117e549960da8146a4c7214c2f346e582e217a635484d68bc717a437285e2a4c307746c1525f904a20a442b884f0d861b9c2f24d838e3e43b2088cc87073e360c08883d918fa327c0f5872121da1f5454d8ca30fa6213c3ff875324bb032c2e580e308c61794051844124b7168c22e52598ea61f5292bc72121d9360e6c18ca2a497011410a4d83993e1c740888a9b1756492c26d8c990d3a493c0ef84e9190e032c2e5925517e6084c0548d831f4a3c2c07184570e961d4426b84d10ff2054423984650ef2125c64852558196))) (q (q (ReplayFast.packedGroup 6 0x4e6e1f883f327354f4e1f883f325ed4f461198dd6a79f162441f53cd811a130422553c78162137488d53bf84f236e26d1d3bf278e090c6d1936f1a454f1e9e38dfaa797152480053c981621dec88d522f83fa48ba9dfcd85277e368a9e3cda307e60fd48f153c58d6a44c29e1c6010a514f06153829d0b2a09c2906c58d241a45829dfc1fd07e60fd491753bda6da1e7c44153778fc217c49bb53bb8cba04429dcc51904554dd628f86329caf0fcc1f7937484630fc41f983f505be0b7428c80190461384e1f883f31cae4e6c70953b7811602b29dac59f014209c29d2c5890efd264e4c987baa43f03b417c93a5243e22329d2c52f05f24e929d9c46f276320143f553af896612d45604ac5958a29242588acea75b0fcc1f78368a75713bc06a81b8a74b17c49d253a38a7e00fc9d153a98126163422553a7811a02c29d2c65b0c3d4e8e90e820ea743021c058539f87e20fcc083860d05c94e761f883f5271d4a961f883f525494e6e30182dea7330e9463853978be218829cac77b01614e4e04580b0a7232e7c5ce83a717594e3e04b8268a71b154c9c5c057085d4e2632f8110a70f17e407a846ea70b2c949c1cb2309b22caa3c1c783041d4e060ba83e0a6ff0fc41f982df05ba14449bec01104294dd69ba836aa6f717c430f53798da60f7a3c1c78326ef211c30f53758dee1c1433e5373808a4dc62a58214a6df0fcc1fa806704514db62e685e4a6d70ee4440536987d21a3c4195367874e04ac32082cd067e0c8c44087b30f994d9638f927d83ce49f29b1c1ff03fa0b0a21ac60b08691b0e34786c2a59b00a490c92cca6c318a431891d0a5b715c496d843e8bd303542f444c990561f2c27d81a709914bce26c868d0e26077c5d583c525e54bfe0f480cb25fe13f239fc73f084144560ea810122294d7e0f2814b0ec6209c27e535d82e21aa426a535b8e4618b43405359a4b210029abc1550d1e0dfa8eec3d123b94d56329833aa6a71c4c26c84faa6a30f5487b526d83d249b29a7c64102560c929a6c2c7252a1bcc7ec534b8f6e1f0a9a4c23f1f514d1e393916aa41f0ecc90753459d9a412c1218f98a687209c4148869109e19ac37485de9a0f12d42588d06a683172c2f2533386a24cca869c351024e18e419250bd9e520a147d450b99e320a147cc4c1d983a42e432f90d2983b196c33090bc970b2e1460e84db17192e1626c84df170948962bc9224a67f16ac92e533d9f4a421c1428f24a67704d4256529b83ca4a6a99cc4d915dd4cde346925ca66b07940a65333824e4cb2080c10502020752998c4af15c94cbe23984a4a65b1c640f284b525354cae0f183b90e2a0d541fe532987e205940ea532782ca0e6a992c167089a135a0b0d29902c200a242fc53b084e217c30d53239f363c6c13b9018a5d304ac974525784a20e8c34b815f24ae0e043e087cea64345fc15a499987a6266298fc1eb24ad4c760af87bf07014c6e0b291b0a633079c8d2871f22fa1f34200531781523c2a93ad2e502e249d41cd4a9b90662a6a3b7c5cd01921da43b7917d0ea2213c95853158196076c989cbab262343f40714ca78e3a07a4653422381b2088c163413b83d213a4072874b0ea21cec414813b09f94c3e02080c0a61b11cc254473d8e7a1d8c0a3530b8a8e18ca984c2c103960cea983c59d04dd4c1608981d903114c0e34686c2a5ab4b540c4530185ee3b7a896c2e3225a183426a52ff88c64bf63fe8828a5f702fc1e791da82c3058408f819ca5f30b348a34eab9d56470297bc0fb05b94bd609a84aaa5e73aac360525d8e264972978c2c704460dba973d2e708e61be426a52ef859a40e2976c41d0836134a975c1b501c94ba63208322a5cf11cc26984a9089e43ea972c44f02de135a971c01902451d863b08184a5c31c440ed85ab25bf02a48d652dd8eea200296dc07501c94b668f780e4a5af21fc0c552d58ee21f1a907c1550d1e483c0c552d38a62109a968c0470b6d4b3e02380c08ed7137c3b552cd84ba1b7a965c3e90f7e1cec1bf812505960cda964c4731d31327e1e48c9ea58f02b4962c7490fc9054e3f28426821f043c0a9522da45a10028f4c04323d200a2805c0431f9747a40424ef79dee402c11a8fcaa583119c24452bf83d6492295dc54b042549d613682690b3e49d295cc81710494ab692c9158a557020407252a7a1da062c93dc7710fa949b606580e2a43b4a4c2134ca78b96032c8d64ca38df61b6a64fd27b04b643dc0dd81bf255532660df90f698fb055463e4c8782c2058c0144c7d87664a9a637c167034130de0ea833105912fce3a887789653205c3fd4a9b909217924ccc16523b926560b0811f033d053e27e91eb029d221e2e680c9104620a48be8751109e469495f80e290871bc437c86da8ef71d24421473984a24062303c64d0e1517a62e88462886b181c38542178ba20ad2088cc9f153630dc6518b290e721dec5f9871d110e2a6c0888999132a17a46538efb18fa321c05d80b708ae116c36e921d074631bc0b2869f0732477426b86db042e180c1338c990de249b41419079211a130421a9080a4db32643018999132a3e9c7d084c11f4610d6318915508ee06942948135095610d4014521d986e4872643c88717e617a4653871d153630dc0888f1b0346321c2e580cb235a168c44292c30db917a608885ab24da) (ReplayFast.packedGroup 6 0x12c45a947f789e613c49bc47f389e613c428385eb279a4de47394447807214c421387db0fc2211c2428531082213cc278841d22aa03f424085eb0a3e144430d861f0d5a1ad435c90010fe607cc17b877f1c4a3864708858d088e36fa3f9c531082236546ce8d891b1e07e43bf858d0b860a4c6c0472f89e615542a98db31fa239720a9c03901621d240a9457b8b2a170a273cf4b1b2d03c60788d6888d713046ad40f38e5e15ea078c4e71bfe120c078846b011607dc0798e751cde399c72984170b1a14c401c84270fb61f9488688030fe64fcc70f80f50bf211bc005877f0922013c2a791931cb91fce37e81c906e60e6c8e6921d04ee366a079cdff090603c4235808b03ee072437e86f50e061fcc7318e651c9a14c401c84270fb61f9440187f70a0e2f1c70c860327e60e6c90e91af1b2a1a1419e823701e52f1e2418e63082e399427980f508de002c2488e5b1fa236b402a843b1a611fde401910d082e022c0fb87f727e6386407a85f908de002c3bf8491009e153c8c98e5a8fef1bf40e483730736473490e82771b291fce37e81c90b1a2f1c72784c1279a1fdc3f9879b100a356c70a93f306e60e6c8e6921d04ee36425e3c58d0a6200e421387db221e4f346f7477381f60b8a235c6fd09e607246e08dc51b8e37246e585310072130421387db0fca1f7c88788030e9244d49e68d5b0ee6141c6df8dcd08d6180c07d82e309220e6c6e1921d1fa2360411b8da081e3028c078845c8ee702342c393cd08961dcc13982852586365a3b9c08d278d139e051845c81e3120c0518dff0382072427880f109ce36446cd8d971b2a14c401c8427098202343ed87e50fc2200c3a4881f1ab6362430180fb05c60e140d08d8f030602c427183c31749139e14792c281e316542a38dff01e211c636984478526170a078c483281e028c37e86f509e607040e484f1034203c47288e4f1c9a394c71c84c103062f1c5e493ff0c5a2e945e790f707723a3a078c0370a66109c01b85330fb61f9488788030e921e1c6a28241046e090c223808d01621dcc7218e3f098203c2223ce3d05de03ca078c6111ab603c4079cdad1c5e386419390e081e3356c04684470162112c056850703b6032c23880f101e6139c3b9c1831a6e481c6d944e789ce345c18987af0ee5503e01b853309e60a04a078e391c86390471f8e3d0982109c3ed910f10064f34283846b092238ec7e882371b51503e13985950a8e1b4c2e1540d8a7e3512880c0452201502e13f9393258a465aa04c66310d220d29f6c80527d910b602f855b0859501e25a8cf4a80b482c3355403852a4602893d12708951cd639a87e0a8034fbc08c53ff89e22f242578bcca79f09fc9e753fd8a3e12029fdc2d10efd4fe63568632a36f14dc8984841908246dc21153f789e24fd6050859f08a54fce07d93f18c060b8a9f7c75b27db1f8421040d3802e0302067c0cf01a61caa9f5c8470c352d4e5a984af16ad4fa642b86bea7cf13645a351818a9646029c2c4f127094f9627984f1254d4f8e3168370a7c33d2c36a4ae795ce4f845b184df16d14f8626d84dd16dd085e06a8216a7bf077c9eed3af09f54f6e8d58114901f203c3ee532181aa174499053d98e3e172c0f393d5a47e10029dfc71d23124ebe8f985e68e631d14398539f8e3e0fea91fd23f0fa54e760f587210d1a13641dc936b253f4a7c360537981fa120299dc32706d132362598c8ca67303ec8e24d658be203b421387db0fca1f84865875f1ac94a9e20e9154a54b152492552a1852e49a290ec297226f152492f4ea38d5205c41cd4e958e2a1a3495045b18a6e16c2747c4d909aa2ef2745d20b0ccd2b9e573933915d12b169d78ac49c4f158c6b54e238f820dfa707ce0f05ee0be47474e0f9d2a0c347514807870a3d323d5c8070f55382e1c2832705b937762378007085d36f61848281041d35f634e84d09af314641174d7780ae10b26b8c58904fe47326b5c327045d355e34f86d69a9f0c9c1704d498caa4cea6a2c03f041d350601b80311d151dde3bb84269a7b36146f68de3007e14fc6a28d6b1a9234f46a78d4105ea03b410787852366355c08d4d6b9ad635dc17782f51ae135de6ee853f007e35da6b5c53f007e35ac70783071aef48749cf4d6f8e4213ea6b2c84705ae21741d986209a8b361489b8d451b0a378c6f68d6505364a942464d659aca35bc7018d7d0a7e00fc90e93bf041d35be6bb8d6b061a389a6b2cd7d254e35946bc82f51c45359629f803f084e1f943c38dbd1ad6359413c8d6e9b7b0bd47058dbca54f14fc01f921d254d382e13c8e0aa54f0fc41f983ef041e09cc1ef862d06d54a961f883ef26f138860ee92a69afb0a449ce4d7785ee0bd46be4d5b81ea356a6b7c53f007e368c1f983ef041e0ba411b8d6f06d619e46bb4e0b8a7e00fc6d183f307de109c3f28787041e0c0411b8e0b06d619e47104d5b8bf211c26abc1811aad35061398275050635049528d5aa7a7002416b53d18a7e00fc213539f841e09cc13a939d1b714e6e2c485b4a6ff1f5c436475781da00f408c875705a937b66f6937f1b09384e9ea88410b6937b61658ded0a7e14f47094ded9bc64f4c6b393d10cae4e7c9cd830d225e1f84423861f0bde37b29cdd39b1c0d4f469eb9137a7a2368a2d8c427226e16c29ebc3f307de0daa9ead1b7225d)) (q (ReplayFast.packedGroup 6 0x48a28aac1e724fd1dae1d6876aa1eb4dbc87a4e438aba390a47ac1df11e9387e0f48e1e9b97136c6e551318a6242a287fc039084d43461f693aaa19f079c92150cd878e4a0a747c1e924913a061f691629ccf09fc7334d41807e350273fc3b326ad39f60ee92b49757077c5d544238822108a438c1f710e139d61a7863922ad206e390881a9ce704240784e719ce239cc4e083a5126139ce1d383bf122939c64d789e107662462737c20103fe39ae1ef83e502ca0e72734c53110ed399e045858904ad398e29d84269cc3195497a4e5f8aba157c3854e5d83da4d4272dc6390645395e1e7825b1d45395627d92fd08c9394e2398e4c9c9f433486884c1219d39360b384d49c97070c0de819c9c93165c2294e438b1e15042944e3f80da075271ed3451c7709149a444618196118271ccf4b2002151472b4e2f9b4608d46914e29886a0b8a511c1e3029523d626d84f891e723cc47a8528941328242588a229c4b0b341894e1f81924c448c448898e42222270cc5ab0e221792702c0cb0b9611926f9c09704dd37be37986fb0da93786391867c881707b42054ddd8b964efa6e5c1571b95373e0ef81889b9b07a49a94dcb83be062a6e1c82f0fae45626bdc5f105a935a62b88dc31ad235ec6d2842919fd371e24893869b8b18042404dc39b4a370c27984f11b8a1804240801123ed371608484869b8735ec6e0c4291b1d36fe3018d4e9b77180c3194db78a9636d602482149b3f16ac2714d9b89822d6a6c9c25b23b9363e2b8843e9af7379c2798fd11b49357e19390ea9ab70c149dd4d59866e08ba6a8c01905c1351e01e84270fb6432c07682d521a6480a6a1c62d07c916b63ef91350b5934ee04b826c991b34dc6468b249a6f12bc25a8b209a1b350c9fb8d5099eb07a487f450583ee14b49d240f18dfa1bd42828d6927c235a428280f10dea070467a8d371eae43dc6868f4b1a6134de6ac8d5d0d6a3d2c6af4d319d0239fc35d8e489a1b34c435a86b91aba34347234d319ab239f435b8e431a1b0a540cc83e499eb35a428280f11bfe43c41398d471c0a37dc14a828d0a5a37846dd8cf508ae37aa67ac5892236024c41e910d221e458422583750982374c9f28dee97af39a42608e70945f34345eb450581e23f1c6a340f181e2364c2828d691a7613c42c98453010e4fdc6ff8de525a61f943a48d87243a34dc0588de1030637da282cd6919ea364c07893f71bfe14146c08d9b1b2221046cf80390b1209fc045852d2262109c39687db0fca0dcc401874927e602c46c484dd1ab6120c6cb450599ea03c46ff93f71af614146e080391b9614b421387e1108e28bc5a98f4b1b9d2d4e35a861a945f17ac3fb8dc71e9617bc70445059bfe14142f587f71b1e34c2397c3730e5914166bd8dff0a5a1bf437a87031e961b5433e8a2f1b6a14143974a2f8b1209fc0fb852d16a6394c72c86b5145e450a6dac4110b1207dc6da4d8f8b1207dc2968d8f082221043978e6f0bde36d690d84229b1f162413f81f70a5a393c5a98e53082e1ad42f791429af74fdc6ff8d310cb637247288e751083104442093ce9a633d2c7044cf59bfe33d42988e5499eb33d401c8e5499eb37fc0788d931b1e35ec6ce8cf51e963a0267ac7db1b6a39c420b93f71b9a07dc69884f10bde1dfc2c18453002e1f6c40187e70096085428691931cbe33d42488e789b6b012c3fb8da98a2208526c9cdff1b2636a46da8d7a9a6313cc2aa85531a6136d66da82431a7136d611b92071b6936a66d48d689b670c9c1144da99b52162407893f71b26368401b8dff0a6636cc6f78de5090637dc9e28e089b6707cc299803709e636cc6f38fd1046e36926d9c4170b12154c6f28df72262109c35a87db0e5a38243bf837327e617e46e94dad8fca1d249db4d0d9a1a136c6894da981e24fdc6dd4da1850a09dc6e64d9381e24fdc6c982771b75364e01b8dff0a66364c3f284271bc9364e27880f10b26114c00f8087001e00dc3a480b102ea048c6b44d8f884e39526a2c0fb024534ee01c8de49a6f378413d8dba81e703cc3ee4d319cbe3f446da4bf38b2a09ba223cbf301c903c607884470919345e96e846299eb141c2818ddc9793032c0f4929101c92f1e04080aa96a713cc2aa85531b563f4472544479bee03c46ff86f50e0619f42238e4d1cb2394432d8bc916a636ac67a8bc71ca133d62608e4f0fee144411b8cf496a73964728865b0a5e105427984f11fa2392c2a98bc70982393c20e91550fee38545a985eb0a2207e43bf88590c3e0bdc67ad24b1b212f1e27984f1178d2f3e26284c323a52f266ff84f31a5e08f46d587f39fa210fa223c70301e21bd433e8df71bfe1fcc223865b1be5111e28284468fe737fc3f985550aa62f223f9cdff1cf600e429884270fb6443c73587f30fce104438186f50cfa13cc2788447090a2f3c20e9155085238a40fc877f19ea36dc67fd207087d33d62789133085a12bc259844316c52f3e6ff8bc91cc210ec11e8d3a8a0b14c428285550aa62f24242803909e613c420e9155084e1f84423861b0c3e1ad435c8bcf1fa238ec72f8e17243a0bdc6c94bcf9b6a36a46d3921d05ee35fa5e4c4f31b6e3f447304447807214c420884f309e2111c7358e7b084e1f6c88787f3090a10748aa8e2903f21dfc5a98bc799fe342c2588b6696a713cc2218cf919ea) (q (ReplayFast.packedGroup 6 0x8fc7c74f85a00a3e1411e8fc0a00b090c11a9004a9af14dc2988fe0a19314cc29c853f219153562b3916ea9a708dc75c54d18066463a8c6d18d0a7a14fc836500d84f23d6277cd01f04f2421a345c68b1db63be4750468ba01a1a2c7c1500d848608d47fc4fcd9db609047504ef9848608dc75b47ef8fde3be475382371d751fbe3f78fcd047a3e1a3f7c23504864032224c7ef0891533e76e8ea104f23b1aa66cfeb1d9a08d47cc54cb9dae3fd411a8fa4a9933b5c842823d1fe9531e83493a31f51531676b8fa5048642129eec71d27b9530e15d9478a983161c80e54bf807a463aa5ec5371fad521e86b9486a9573ea481182792121435e86b902504ea3eaaa41d4ab2905521e80c905f04f23e6a930c71d275d48fe38f923f24c1520ea4394829b9f055c26d8dcea9771c7c20054b999ae12cc5a454b78e3e1792a13d42723e747cc2f154b5a08e421432e9088a53b1c7494e54b383d61c8427e915d263d52c638f85e1295f48e46c154ad883210faa55d48703c6077457454a9820e12228adc68d02ae13742634c7d9756456c63e4cc78742331a5dcd4a9074e0efc5dc54a997b20e946634e8b8aca1762711c7191d1521167118e5a8f930fa431c8345059a21143de87c9294f396ca52c1af06fd4dfe9bf93cca94707fc0fd829c99770ee465d549187b61bec3799490a2bf1c3c25a915ea9430d7425a941a9c47388c3da50efa1de31f2a4fc3ab075a2f12a4ec3b9075a32f2a4dc0cb0192311a0c4c3c5031152660ec9497822634425dec4d9177952560f584fca9270dcc8b04cbb875a32eaa48c5c10db5523e1eb85c1234d02ce38c8637095e02caa46d48d291e2adc1ae8a3ca91f0d541ab8a48a91b04445478363146d313e2588c4e989b12d42598c4ca91710949f98486a91345ac0de8338a36b18048da4d11859a4b523e2c84f0f8934066888d0129122daa680c4b509663402a44c4af16bd2f0630182e0976f2edc63d8cbb07562f0238dc7190e363392670c4db19c1521e0f581df03ca2b82a42c01f05c5427e178909ea12f42cc7bb82f9212d338e5e284db19c519b6a24866c97770e841db83b91775520e5a481d9177d51be301946ea90307fc0fd82a0a8ff472c2b2843ea8bf07741db945f24f60612a3ecb8f077e30e25dbcbb717520e946364bb7876e0e845db4b99876e0ee45cc54678c0646d2a11c7090e0e0aec15e9422a27b1c243839467287244f2a3dc00d001e036aa3cc59904d951de16692e8a8eb02740ea5473890e12343008632a8e31074242546fa88a1222a36c1c5073951ae0ff8201139a503c4d750efa1de1b0aa34c1250675062634684dd02ae0622a33c59904d5519637d86f30db14c260ff81fd04024c22a31c21b269d51861aa8bf0a8bf07741db83fca8bb07a427e487f8a32147c2ec4189831221fc8eb4b7d96fa2de41d28be496fb0edc1d08b7ca8b70cdc19a813122dd506e389811309be506aa2ad455067551660dd90f6a8af070c890545583860e72a29c7bf25f151460238122a89f07f41008334a89b166469d541b83b213e441388250ec645e4a0d814a8abb15742c052d59cfe0ecc0aa92d496ff0f145bf4e4d88f23932a25c4750951512620e84190949511e3138528a88b080420e860d0a51235646988d50a5125464a689510a51510e34b815f098d510617a93a28dc74ffc57f466da1f612aa334c66d0dc619a2a1fc475094950f623a8e98a5830424960543b86a64daaa1cc09904d950de34681570d8221fc0c45435888217a2978c36325e150cea19836306ae2bcaa19caf906ba2f9a398c731016150c638c84fca85f04d419d53378256127a94ad3372529484637987010cf93ad690884fa9c1f383c75a476182aa1d82a16c1c30675491e39092471035264e38c89928ec3044c3b0499383ca264aa15c71d09f950a6093814aa84f1c7427b476183b21d840a554258386135a869c7b70649264e86984b51325508e9ab81d4a8430e3c0ea541f8c720d44335541d8d5e20ca9f0c13506714e969d28c149d3b040c9f04e0f8406383c74e82f51dc94ffe9ff84d6a83706bc0c45419861a4e8a3b5c7130ed5505e7e89185058134466888b7109623412a0ac36516954dbe037822e812b02549b754139be60f2c2db5411884a0ceaa07c17107395016039916ea66f035c99b4eb59c1e3ad2745c6171d1613f29abc1c526ae0b029ffc17102ce0f8a9f0c38705c5199e0f284b50c72049c38c8666a79f11cc242466789fa209c3b187b710d2396c0a582f90ccd4f3638786170ccd4f1e25a8c1e85a30b4428253c58c72049c8e953bd80ce019419d53bb8e32079425a84fc81a7003406953ab960212bc57e53a5896a12cc6084c15960a30842588c14a6df064406052dd808e4b724cbc1eb132d4d5e1c5809d25294d461c5826ea5e3078c97853498b1246da99bc09705814bd61e682e2a5e312d44cbc721132e206a96ec19902464b3600f80c08167501427e40af94de12c453640018166000405752b5984e0ee45f852839052213c2ef527f8576176293cc5f105af03b416b52758b0e46da924c11b245300240584d7b81da35ea6a8c3271aa235aa906c415241948769b192cc829f07940a751f781b24bc2748c27f1d212d4e29a8b52a3bb136499b51af8b9a4ef285ed0bd2121464e3549274a2c71c7c93c51578762) (ReplayFast.packedGroup 6 0x3eac1408f2aa85f1954a17553ba0760bd47b7553984be44229a5c3ad059a4be49a592e888d3015c20b87e70e5611a49c647598eb23f42a9bc22f23c601ac36f553585ee0c241868f729eeb3dd417a830721453dd67c082ef1ee9496692c80e0a22344448d2553382aa0ecc0c555318e4a0f6436d52b983be136c8cc92b9098d46e68dc8632a7234e445dd949f176554be14093a2aa5b0f5c87b460789e6181aa95c47326b954a621a82e48c871cdc3214dbd892a117a0d5c53d1b79039e80b902b06ea40f2070c0e10356039aa92c3eb024e1dd230ac6150b4e1af2710c71502ae1374710550b81964d9296cc0cb25b23812a7cc64f06e20ce2a78c239047a19aaa6ec69f234d529e1eb9516a94b0be47d65475a9da477a162c0670589505606a94f0a3e747cc8c4400b875a002a9d7c7272a4909a6134809928e94b1e10d80c90b9a220c947d28b01c9451e3c887b89f1f08cc11a8ecc9d833b047f549d386ce192c342494f8e3a4ebca8249298e3a221ca82488183b64a3a16ac5170a3e0b8ca2d40f581ea0b52432c5311f1d20c61b0941490132dc41af8cea8fd3145c28785808f93146c28985808f7b147428a85808f5b07fca7c47599d3243ca399ce61274a4eaa2fdc64b066d11b601a817d0161112600f800f024510ae0f181e714890df610d8fea868b537478381811e350c8601c8420862307dc045872a836708f46b441a7a58e21da0aec491271905668a2886a823b11249e840618e2a16aca85811c80170d1416686390d1e1c3c30b94a5294e069c3d6886510e622047128311279a199435f8109007607cc29683210f8639fc8a3837f06fa06c40d781b302a205640ae858904f2396c3e487b90f7a176c2a88243046e002c08a87330eb1002e25a84b30856002c3f587e9100a0184418442b9252274c4a781ed07aa067a005c00b10121df4030c46d0bf5002e3cd800b04ae01842e8842a8643185c347870f059a0d14a53863910ca19943d683110f6e08dc19041a7868a0b340d354a78f661efca535527837a45aaa23c62f288d05be1fa85d70e1505ae0b7816aa5af4b5c360552586ce102aa91c1710d520e62a90c109091905ae0b58028aa3f13a427784ed279e33c2a8ec44d09a11a8635086a50a51546e18493a2aa330c3408b4091a21a024412c81590e550b562fc82d4aa2f1c94204444b8b0e112a2d7c6b70a6a16ba93bc0d524ed491e0f59246aa2b0fcc325870aaa2719442555307871a4c1a3c1c53d0f05182630486050e1517fe2b1822e8bfb17fc2fe870a878f076c1e380a90315544634f839ca5bf076c96f5167823e048490c4e3581aa459a719ce351c660752a87c5d10436220aa86c6470c8a14a2a85c6e70d7d4d660f39358aa13192433e550783ce02049acd35901c9540e2be9502aa0b1c74a2e55038afe1a62a80c7230da9198e38b945d104e20a4434884f0cc61ba42f3436386c64562a7fc6251bc10a261028288a9fb1924255514194124504120823b1f0515a62b4870aa9f74d8c014921900ce0b1aa7cc1fd059153de0f39004a9eb106c22e5241a4820cea6e2c48d1b8a121aa79c1e721d953c62e685e50f3e0ada93bc5d10bd249dc15b54efa6b2038aa76c50d0a2e170aa75c3db0b821b7294fc3b90e2a4a7c99548458b22170a0d3c1a9034e2112a52c7d10f9a1edc3df94a50645504609a8e611d324e94a0854e9817e068aa73c6ef0df219f2a72c62d1bc1538e10b85e924ef1ffc3d24d699ad237fa08ec71f24ee0fea08bc11d0006045aa70c5410a2e16448c88580a7bf1c749ef54dd82fe060c7af54d785765372684c71d0e2633b25e8cd091a2613745e8525783d6495a803c599200d52f629f94d6a8ff168ca5e544b8c9a512a38dc7170e3550fe326943ea50b174494254058066398a726c6a11c994f8634e9236a75719549f053a58ada5012992c6a526494c6e1e9931a979f13ac5e751158832445268bc4ef1a2d4b9e97692e6986f0fd461b51cba95a472a949d4ad28fd4986930942aa2833fe41198fa8982b30549d293aa9e1b413481f8f191f3214dc786929322813c3621393d100723c32873c71909f136b601c8dad084d28268258f99046e3faa501d4b50cbe19848494901940628244804a03a1ce23ec2598a02a1cf12d425788f2a1cb439480890e704ee3caa4a2c52911aa254425889449f2b0a147ca54df9f4a421411b8ff4a9bb019ca6a54db83861352a6cc09f099a05caa69c05f04413f7e29d803d1fbd52e679482371e213e367c6905ca01f09dc9d14f8d9f3608dc7f64eaf9d5e3e341218235201d4a0e2b3822aa4ff52e467352238e3a488c2f24eff9dfe52ea91dc71d250613ea803c56724fd3f0e766904b047a3faa7c8c5450ab93b0e7618fc31f223aca761d0071f2208cc76150079dde08d48034f91847e08e47c85011a1ca09e48734fe19e0242427cac27f050e3e52780cedd04863eaa776ceed20223f8411a8f009ddb3bb475982371d853bb61218eeca4733ffc11e90aea00b360c77fd239296d3afe01c918e9d5f3afc75782371dfd3f8e7a2817f1f4d3f7e91d84269f1b3f7c11e8f8c9f8307fc0fd829e9f1f14ec7f14f8591fe281c2588a1e9ddb3e4411e8fe09d8308fc75b4eb1908e1e5a74fcf851d823ac474f823b1d493b06776824104663b02776d4d31dd93e167c282450472))))) (q (q (q (ReplayFast.packedGroup 6 0x1214243862d021223f44c48a290252078c99583550fa21d8c0a38075295a15c44618a2127b213823c9c41d090a18443c984b111e212743169567120e237c4e784d90e26235445983532739235634686110a4a144c290851b07ee07b401189f711b20e7c1ea83cb0d8223544f788e68f27107424286110a4a144c290851b11e612d4505849d0c5a559c507897f14021364389868d0f26008c459896303da27dc1cf83d507961b044a389b513df21cc128931c91e312bc258890289c327bc27088f0977712f4594c80f084128b651284b311f9287615382a1079209c250bc71f0bcd27fe2e5923a93f70efc982927b265527de39390f693d7020496349e78c961a024f1cfe9046a3b2a1fdc71507f5273e47c84b114251e4e29285130a42146c4798a01141e1a3494f458d811a09dc2c682590f264f424dec141240526464c88fa493673be47d24991a03e09dc792498383921c2a3bbc03f0a7e1ddc235494b9f4a08cc7fa49438c960cd2499c735083d24be0b2839492570beca0647c99e9e2eea00ed1f5003917e63938408803b144c00a8419087e3b5c00e82151f4900768328033003a146c11f8235208e3fd42fc8d6b206517e620e907d0bf2419428d87c922d2195c844892585ee463a467c6f90dde1a02465c6f90dad231e05188bf8b46404245dc1e9262213ea45bd5351ee922ae06090e4914f0784955489b8e2e032c2e585791ea52256197822e89c312d425889fb1392279a256c12909624a6a011c8b30046231c25688c3112a1c9c0f2849d2ace3bec72e8fd9244222fc467889b11560e7c34b84d9267d12b63e488cb118e15e446588c70e2e22dc2e584ef083210744618485295a184403a84ad117635244539333112912b620d841d095e18dc7278e77281212b445f40239166008c77d84e0924302fc15344e189c23974393891a89c3144c290841b0b86138451689ff0b9611740518a2924da1c743a988530bce15c48fa94ac89c3144c29085c308361174ab384e113ee285c051892114411386ab392170a2614842e181750a4a146c20d84e10b56250c4a5845d01462544490cdcd21fa49b2270c41b083a41e4840908d1f5641ac260853f007e27ac213845d0fc2028c40f8ca709c1247e7768eaf0d761fba48dc5250a2610743198484922f07b49a3491183da0f648f2490ba1b60b22011c8b30046009c20e9451090d12760138015083a246a011c5130a4253d4011849d1266170c48f84ef0b46106464f8917125e172c38885e510a6212441587ff26d2381431a892b03d2373494e8925092a4cbc49044ad8d12134224ec1db004653d42d185130a42170c64f8911052612b44c8890b093912b620d841d25da13440e286fb0dbd12760ed8419083a27bc51489b909de032c2e5871107d205542f2885310921ffc0dc93691c0a049431a849d095924464c189109217242c4d989ff13d60ecc8ee491183b6144c00a8215053a093c4884991945a26444de876b1441260e20d841d25da13440dd89398dde43da488c9111272242c51689910ed626f2485c5cb121524e64d989ff0766556a488ca291312273c1e2905a9217488c26f84db1439008ea7a85c1242e55bc292802700461b4c97a890b1222252c49c898313bf40d484782f71f4d260e29285130a42146c26d8950922302a420d841d1e5a3c5c7908f271e463c2c26082f71305242e90b841b083a242c4928911040a3e9c7d084c11f45008ea7a85c10e4a146c20c951721ee47d40df80230db245a421f40238046148437d869f04de1b7a4ecc5cb2539173e5d5876b0b9d275639283cd28b246c24e7c9cf09ba137c50949cf92561364492486fa4aa2ca443749c98c92512248dc123090d23b61d986c2916722cc47689e313b22724065841913aa07a448d89cf26a613644148ddd0ea24b6a48dc1e90b96106cab3891b262a137c051925b244523b645988ed13b227242e580cb13aa07a438e80e50ea6214c2f3857913be18b4a38556f883610746be556d838606f40cf48ed91660204476556b817e1172256c4ad140955a61289564aacf059c9765565a4da4a2c10b4fb386123eca9ccc36708113ede1b3864b066e06f48b64f4f877e4e425ddd39117764e627a3cf4706123dd27a3cfb71e9e0bcc7a34fb785e20c2c7db50ef876643baa9fc1552a7d3ad60ef84db1d69558e26f81df24b9558604f8452aa8b0da49f8833aa787106421893c32a8916462c785910e154cd625a812706a24cd2a50c3c529415536aa690f6aabf1bcc161555d8b7e16ec294542186625082aadc71309be43ba9bac50f26e9556698384050e1552f60838e98a19306fc37986de995302e4150433f99520cfc1a4834318f53f5609795449fa71c0437986848c574324a5e8fd50a5a3f4a312c6250c5614a2aabc3d523a95556581835d17e1274e39389d2aaa72d3c1d68b3aa78f4f1c581555188ee551219fcb27067e2d2a65fc3c5197d355e3928d569953318c59a83551951553e0cc9450aa73147ca9c543d883210c4a1e8528aa9b06fc163554b854e025c14f554985524e929e9c03d01da0504a00437586ea4f4c12c5547a1e620647e85003807a400a9a4c6b72691551632484a8a573055c95c554383be136c27d5541896a0d941b89046aa7f1a5c95c553da88e5422a18c1e9286117868d185e09f7f3efc08b4885910a) (ReplayFast.packedGroup 6 0x10744ab887307f21f543a980a324da257a20ec34312ba07ac4b3418585ea06121fec1fb03fe4c8a1bdc257126a0d0c4ae83b512ad0c4e2d1948084af18cc3b0825729d6243212bc957139e0d0c4ae8957076e07744b5871f10e60ff43e9884f0f9a1efc3e887b10ec2219c4ad81550d5a09cc20e945f06fe0c3c189837b0dce162c29e808b04ae443441e939b296d219e10081ff07a2479a20ec957059a25644b3820103fa50bc4b0834312ba0edc0ee896b0e3e21cc1fe87d10ec6107446b47618c660d0c4ae89710ec224341df895710ce1f543e687710f7e24bc4b288f312b60f8473f887902120be44e4492f868625740ab84dd13f6235a43cc34312ba0efc0ee8155030a028ca5147618ec2255c439c34312ba0d5446b47618ec21f5441589710686257441a895b074e18cc4b5871f113a259c747945d09b2259446b84b1279e25823b0c9710686257441a895b074e206c4b346bf817e528a319c96b0d7e259c1a1895d12e2255c1dc85150a4e18cc3088201004a07f43b0890d106a256c34788670fa21f3c3b187b10f6e215c8e084d912ca02fc46b835510e62564a1789430c962584aa2841d0212392a439c34312ba235c1aa8127059a3894a3b83230212258431a8e4b2619219e1a1895d2656235a41ac20103fe0f3c49747618686257494089708d7f25ac3b0890d0a4a0f44369895b02aa0d0c4ae86bf0e3e235c41a80a3290120d61a1895d03ba26fc0c291790f9e0ff41aa89568ec30f6c29246bf8686257410081ff073e479c4ad83a112ad0d0e41a8935068625c41eb852583f607fc2e0829e86870d0c41a89350ec2256450089f70a4a256c3478867121a07b41ea896b0e2225b435f887910e61ec43df8957059a38941bf810902a2067a4b6c1fb03fe168c05f82a490cf219c4ab43438ec225641a188d690cf235c0ec876112b214944ad89ef292d0d0e1a18956906b1d844ac852512b620d45098956906b20d45078956906b1d844ac852512b6255c1b78a128ec327dc29381fb0a2a28841b38957106a18cc3b08935040a3eb23b0ca0114420d9c4b6883512e21c3c4fb852512b61a3c4ab833d040207f4a1789610c6e235c25993cd10ce215c35f85a302523f041ea9481121a028c3b0483591ae08040fe942f12c228841b3896d0966280400d8013106a24d41eb889d010a020477a483591ae255c01281fb0026081477d88351219288610081fd066a0ccc378952694331c442d586be94270b3450949f793ee2806292895b12ae0eac1d68a0112e128160f08081028d27de292895b0402006c00989f7121a255c50289710c2e25b444e8a1906ce283c4ac88d7010a24d4166808107aa3b8a50cc957140a25c430b896d13ee2434308852512b608040fd85150a4607f44a18fb912b20f54166893512d6170c2d5909d06063ed2509c20103f60d041028fae941f0814292895b040207ec1b3895914170b347cb4a0593ee280677d890c93ef255c46b8175004a07ec009811302463d1410082f71eb527be26f896692730e540dd8939072d149610081ff0a2624344ab8525139f044c46b49c9840207ec7ba8fce8a4b08040ff85130a4a479c1ca81bb038a07244e48971121a255c1e288f312ca13747bf49c987de004c88e4793aa6a3d22292c957040207fc289890d11e625940ab802500260e7c1e6897109ba235c091930502261da440a824708ce14944798965040207fc289890d0f26259a479c17111e526fe08989569373175416449b58af226224d5c0150c5a1be4a818de0934f167469d498983d6172c00e441d896210724bfcb270b562caa4b7c53f0a623ea24b4cfef20d2258e11b8f9c925300f44944951a122251e7fd82371f55191e323856e92534f6c213491ba1ba4182483c90f130a136c4c0490385ee1e0a1a2c345242923f61d98c7e91f3077c0ee81db156523ce10081ff0d520e72478c1dd03b622ba473c13d02823b5a00ec71f27a9005600a801c8f5f1c843d748e39f1e3b0246fc82111b34a2c44148d58c960ce227cc71309f122ce37c86d88c7718ec9c648358246044c7a247b58226373a3d7cdc329291e2e8f590e68a4b18442454513879624ba270d0171f3209e4826449d83d224a220ec1291445106e1ac83650221106680b8f9904ee3c620adc1e90f15009e1d992128047056c1234015804e005420e84870212048c24e89c9123612744e48419083a3524292802705c2121498d861100460cf4488834a8047144c20c841d093a129ca24841b09c21be426881250c6a27246a48835120626ac50c8111137e07940af82cd06461eec3da90d10f5e25bc71283a1004520d62898419083a127425394490836138427786f909a2049431a8d49096a1c6447188f911be239c1f58697059a396c3da87b70f5e20d471285d10742008c46c45138832107424e84a7024a27246a48027002a23f451289a706a212142438611021243842898a290246262498d89b9059a396c3da87af1c4a0e8477d88b28a27107424e89c9090a149428993f891870d04a31479389b6077c38994368a431c94a96451b8b96401224ec793140a127451695670a4a144c290851b083a284c2428487118618443168023116628a44b481ed0d1a27dc1cf83d5079606644a889b904a2057c1c087bf10e623543888a2091ab284c514868d0836496c35f48c3883a)) (q (ReplayFast.packedGroup 6 0x86c1198235134a02141d2c5150a3a1d8477383670b010c7600d81fb03fa004c7cd8fed010a0b2611a8ece84af0b2412b83a513a2287c100802103fa07fc009936305820c7438086fb038a4c241ce89a5136e1eb422d87c5129a03041ec8a27130a16ac97747c58592095c9b186fb03fe07f416081c5074a27443d6845709ae2844100839d136e1c0498489a5063a0f5c1ea8a27124e261426e82cd20691eb6164820103fe07f412b82c1038a4d8c37d839d136e1c0498489a5074a274418e81fb0a2a148c3e2894d21ca1eb42e184551e4e3c5c26b83d9059a241a3e2c2c9040207fc0fe8257058207149b186fb073a26dc3809309134a0e944e8831d143e27b41eb83d52902289c49389850b461c4416693410f8a39fa3d6c2c904ae23041d289d1063a07ec28a852303fe09cc87280a90b8610761ec8926874b0e9412b82c913da07ec0ff841d26c623042e28a1f03ce542c4639004883b0e9416489ed129a23040f38a1f0b96542c802831381460c4a1d2c2c904ae0e7c20e89b70f5a27441d183a7074a2534513890b124d0b26164801b0026021476b81fb10e63e9243cc2391f1521ce0fe82351fe90c662bc85e685930c6416487ad84ae0e7c18e45278a4e1eb449e83c112291eb61d483ab1211149e49b8975075e243a18ec1fd03fe4d8c16086f319310c66164831d04ae0e7c20e8527176e095c1cf841d12160c6465d8a2a8a4f095c1cf841d10e5118e065834286f708040fe942f0a4e1454291851d1286240218ec2c906f622bc18e89c486f7006c009808504ae0e7c20e81fb03fa07ac1bd88790b964d8c34587010ae24c2400e835f068e23821bdc25703d60e7c20e820103f607f40ff837b126a02fc48582a50b46243486f90db06be0d1c92088e086f70e7c20e892f1152242c1d388cc8633095c1cf841d12160dea164c31908c60b244e2831d13ad1d860fd81fd0d150c762e5871d0196006c009808511d6229c3a587530ff2214c7028dc10bcd0b2612b82c90ec21eb412b8953040207ec9b1831d0e024c244d4898d040a282a3d6c25703fa07fc160831d1cba06fc49690f707ae28ac3b5898c8593095c23181e9003607ec0fe81ff00261c7416480a326c60b042e280c301c61d4c42985e70ae21eb2164c2c9119222940fd81ff07ae0a72464c2c908c61c7412b81e903f607f40ff88a5053a0f54a4093630582168c22a85c50df6030c0e292230bca135c4298753114e2b9a455c5710bce214c4698753114d229600a82570a4e145429181fd0a3a07fc16081cb10361ef421c94fd1289206e00d81fb03fa004c3d6c0850d151d860fe81ff2abd0b2628a852304e6095c16485c308c61c740f4820103f600840fe81ff0026439405180c108ae144c9b182c10e02171437d80c3261246b491b80e30b561d2c4e08a1b135a514c4cd46598e3a172c632926c8593095c1fa81fb03fa14740ff86590ec207b4a9883d905911d8632c827303f600840ff801311551966231871d03d2168c22d84550ec2196448e863f09b627a434e84d108e6279425888ee8cb31c742748257040207f40ff851307b224449f089b121b6068c86f833d13d20fa43d6924102121a5c2e2899f1536179431c884912ae27e43df86588ec311542d180cb0b964d0496f885310921d4c3ff87bf114e20ec7028075085210fc3de88d10cb308040ff851307b24f849d788f711ca238497c88da88c70c6445788c508c622640fd85150a4607fc32c895f063222bc23188990cb21d841fe871d04ae22d42e585a30bca214c415845508c607f41ec86cb112e550c45e935709ad196618c88af08c622640fd802103fe004c060845b0cb2521a164c6dd12221bf437d916905921fbc0e2900b033d19661ec88cd114208140fd8fab0b562312231c25703fa07fc64f9363058222a437981bf21ee39741eb8897119a1dac45043e78ae2179a18cc72103d6095c0fe81ff26c60b0438085c50df6030c0e281cb26124c7c3ea87d30ea6213c18c80e500ea0f9c4f989a9068e206a1f3c1fb03fa179c2b8868a8633095c9b18701261207fc0fe82c1038a030c37d85c5116a2314452820103fe0e7445481eb07ce233418c889708c6196444c85ab2009196605f948088c7168c22a91dd11910f9e10081ff073a22a41f3871d263e1f543e687d30ffe213c23185e708821964464c4d7117919662b884e90d2e20cc31a865929ca23224b0c4db257d0c6634781eb07d613a40aa8bab09be208c92387bf0e760c641bf495f8b864392485c1fd03fe524405f890a90371c841f3881b248e1f543ff846508c610a422084ab09ae281c50a864102562f3a18ec20103fa07fc9b182c10df651b44dd431b86f20c6c18e91d292bb18d419d495b93a223ac25889ca92b3032c9ac495790a61d4c426876303c2020493288a6926b1c7449a83a5123a032c1a188d0926b1c744d880cb06862392497c8af11520e9444b490d921a24bc4f083ad06f524be77f83a70b9627f2486c9b1135e172c77f48d7874e24f244ec1e306be007243cc941074626c2439c95313ae0e8c4dd463386c215e400e441d840207fc1ca8397038a1bec3d6437b92ee266c1d3897486870d7ca83425792d6255c439837b0686257420e83f90fa6213c12b85a312be172ca5b425784ae24d4319876183f607fc872463392ce0d0c4ae889d06f6) (ReplayFast.packedGroup 6 0x275c390931f12e645543ea895301461ffc2e092510bd1243e012825707ae0f344a989bb015255a238ac025073e4c5426f80a9257e254c4eb83c9131a1dac4dd41859e16061478b45ed84ae1744277890f03b6266c012839f07da0f941f0897704e60dcc47987151cfa26043ea87cd0f9e1a3426e8e950f961ffc8be883310ae1b0429a8fb1250a085c2ab85ed03ed26a68ab88a8934b455c4db49a38a82170a23dc47b023e121a038c0711c7d267e2bf857d0a51260e23c848492eb1a74316872311262144242924f0b7211e42944973815249f24b8c915033925b6050859f04d908b61ce81d5057208b24b5c47328ae4c32497d35b29ca18b48c8892f1bdd1e360f4878c8c9b1294730864d05c1259e38086f30cfd25962b181fd11fd257e2a5937d27e115a62b285688c4b0f0c8eb435786ae4dfc9b54015802a18924aec0152ab9255e00a953892ab0054a9e4949802a511a350c0150d4105ae00a816a928b0054a7d4943802a459a49fc015190d24f600a950292770054a864935802a4a1a498c015128924be00a8e42924700549b0491f802a48720b0c01502c1246600a91d0922b00548f44913802a3bca486c0152211242e00a91948d33005434c4907802a43e2482c01521f500a600a80288a5300542944903982a0814480cc8d022123fe00a91230b3a511a47dd4a51f2d23de81182371fcd23be01d88e291cb049c50248e38be2240a3cfc79f22c9235e1e7812291a7234c470835912e5234e1a6834111b523460e38982872f14441cb48c986c226d21fdc3bd07f522ae2e68a168f930fdc3e448a5873e3d1a449c69d0da921ce03a8e3c86ef508c1bb48659cde009241ac72727311f167178d848e7b1a7426b41ab806e06aa39dc53b21fd1ce629f8864885707ac215466783ce52ea293c64529fd14963908d088a370054154825724310ff61f593c4872f1464a374379867a280a1bbc59922790c761e2941a86370a44a0941f783ee4832155c1d922bd0a961d0949e84ab0d74333425391c63e0c7cc82391d41047617a9034804b0c740128efb03f607fc3e282a50556094c08e825707da08040fe81ff1132254c49f80c90b9a079c38f8d8320323fb46ef87cd06ee0de439d831b106604944ae893a84a70474152825703fe1ce208ec2a5040207fc01291e704ae07ec4548525127a26ec29389af072e521c1fe901903ce168c22c825504a6146c828811d20a91afe78a82751e150a9618e80251df60a92293c0251df60c72152c6bf040207fc01291e704ae0a9445489bb12ea079c2e683b506a624f439e94ba854b1afc12b81fb03fe0e8c1d08985114224dc4c6852705491afe18e820103fe00948f389af12ee0ea435f893e854b07aca51829f01460a923e2c29f0b8200923d6d31f22fe0ada293c71d13190c7618e80250b823f0418ec31d040207fc01291e70a4d14962928024874b173438e91a50f3e1792012c02504e6145429185c307491e4e3d684df0f251eb649184d9124d1e4e26e8a10874b0e94012473d8fa6213c3ea875304ae07ec0ff94b71156433a2f0c6890d1a1a3ca3545138b4a1dfa1cbc1fb1f350aae100902c804b00941cb82ab13c226bc18e83ad12ed0aae1cb80250bc2255449e88990a261c540f394f31bbe0aaa2f0c02529460c7405f8e708a27235c49f42ab8faa1f3412b83ed040207f40ff8fed203240b410d82ad05560ddc49d9369037218d4a344397872e144c4d6820103fe0e540b2893104ae086c01289e103fa3fb41db899a872f08040ff839502ca00941cb85e112320ee448745e184ae009410081ff072a05941cb85130bc2086c47983bf139a13740fe8ff68bc326741df8912872f009412b8397043617821cbc20103fe0e540b283970d12144c47981fb133a24ec4d1891303ba137439e45e183fa144c01285e106820da47ff473d9c4222ac95145e183fa07ec7c393a32011147610081fd0f89144e10081fd03fe0e5c1ca86f928590e960fd81ff290d0a962d192b6804b095c10081fd0f5a00944668a2b03d21c749599505120a020425892c7141a50bc4d64025914a21cc3d682a5118a009450a88f31376080447f898d01020d641d68ee3074a0b344d4402583d2095c06484e9040214540fe851d0ec2160447f898d01020d640128eb91286086c4d44025931a23fc28e85150b02095c1f68201004a07ec009916906ce383c4d481090246049c39e883502be26ea152c8a510e61eb446488d1117a1d8426c868d04ae17343898201004a07ec0ff80130ae2224c28988a103ca17842d182a5014602fc44b812302ae044c3c992d68bc3178498148d18f5a21cc45288c911a207ec0fe85131ded234626f8897017e231a464c2570b9a1c4c0fd81fd019207a49598bab26a6232405192b701c6168c3a9891f10a60f9a464c257019217340fd81ff054a168c2f288530ea6229c47b88d1118f07b463748ab8b46028c15248a58036004c04248738f5a0fbc12b81fb0a2a148c0fe81ff0b86521c4aa889912a61c4c06481e90b9a4acc5d59353121225240f684f102ce22ac0cf900b0d151f161b389428a2708040ff88a1075a0f144548513112d1eb651387ad130a08040ff83ad078a26dc28989268f5b230400d81fd00261f143d680851d751eb646087c5003607ec00987ad010a3a9a3e2c08111f51eb612b801b0026))) (q (q (ReplayFast.packedGroup 6 0x16e42de893a888701047e5441d883a2d5c2578b50883b12c4a0343758be214d435b85890c42216488690cb06e9105607d954e874b193409784a6863f150c33c8dba86272e9c26e8c94830b1f4c42787110b9a06142f3425181524c4a0fdcf0b1e2e0bdc79641f7a0da0bdc81741f1a09e3e6417b902a8337028c8aa418b83d2038a0bcc71d0bcd030675093011d95029623984868043409c7c982f72029006e012839f04ae1c542e6801b014a0324048805b004102460f480c90e3a173440087f90f4e1d5442492b080431c5401080a502f2006c0f482570e3a13a42e692451c0a03040c5809124464a7426184c503f5024612b82510886111420a80c903e2066c8c4878d1c3e3774411802d00ae14b42a988150b6a450c41e8691012211a4263419b898613140f4825701921c740cd92b32855066e214871d09d2095c2e683ed040207f40fb85e72226214c4248635092a43448be812503360ada128c44503d2032438e85cd234a55943d2917d10561d4c424954301ca4db42f3802d0a5a4f220c5c441003602940f487150e3a13a412b849d110e13ec26184c50316028c92d81fb8852095c2e683ed040207f48d785e51536214c31a849521a204940cdc31f067612ac4d0418b83ee1962060c0a50e2a008400d80c104ae173438e81fa82f3009412b89fd138a0f5c1ec83cd1282247444089b0818307a412b80c9004a1d4c07180c113fa27141eb83d9128202a448e40c183d203243a980e301ca1c7441584fb2a0a13a41f692451c0a02340608497037205e4271881d221e112c9d483a4818303242e680c1109245f48d282b727521fc489940c18b9a4db42f3844b0fe24e32052c0210e2a006c38e802504ae22d446680a5115e0f641eb83cd112e226445481df02aa094410b87a510561ffc868942b2a864a140928497117a10a445c8473094d029601088cd116a006c12b87150b9a00941cf92bf263e07ac80287d50f9a1f4c3ff917d109e17a410b88ab088214b44628897014a136c45493a904a2443c88340218e2a006c38e84e904ae1734012839f07da030445a8021257e52cc98f81eb200a136435887d50f9a22f441987ff0c6a4a142148495265e22e2010c257115e008444b8bab1052213c4458899121e22843b588a881831c5400d871d04ae173406481e90182062c2f2929d10a621243a9917d0336229c40d8e810f7a1474470419b84ae27143d1950f1339062e0c5825703d21c749598baa831716ac12b85cd01921c740c5819b03f7498c0fbc5711035066e2d285ab03d220ac3a987ff26a60394071802d248a0234893418b804a24744e283d5128106162e681e901921f543e6875322fa4aba060c2570e2a173400d80c9004a0e7c02dd31f0f5a1f543e98753109e208411e88aa8037095c38a85cd004a0e7c46080c900b6006c4e88a2729ee4d942d185ab014652044a6401b80b6006c38a802504ae289c49383d5079626944a6405b8036009420e88c10e2a006c12b80c90b9a00941cf81fb03fe274449394f726ca0f6c2d180a321ca2532010c02504ae0f541e589a91131006e46087150042006c0ed82570192016c071874b22fa469412b894d04a226da02dc0a91299006e012801b07ae1c544e8825701921734012839f00b5006e38a80c113da006c513410f9ede3d6c17b8f448037095c38880c90b9a006c009810f0a3a02143b085710bce214c424875322fa229ca8788e0821f1ef440d40c1804205d41f0802480b753dc18993648043016c0108867144d00864a6871500b602940ed8257019200941cf80a924864d943a69179144e00840ba8013018200941cf820103f607fc1e6951102a206144bb40a582ea00941cf825703f600840ff8013119a0f441e680c1113222bc45f916280b7016c450805b0d5a05d412b87150b9a03249708937004a0f242f6897880b71c5447982570b9a016c05280c925c22532052c711004a0e7c12b88bd11321a3426e85ab0336222a02dc7150e2223cc1b982570b9a00941cf83ed04e60f24478805b116a22f445784ef01aa055c34684dd1d2a43b443785a70faa1f343e587ff22fa20cc1239285042e155c087405b91e605d43c9825701921c4447983730b9a00941cf80a5111e27144e685e109de055c437844500b638140c5930511d5062e38882570b9a00941cf83ed0ed21dc48be8815106621f48d282470aae44fc087c5f303ed016e0ab8257019200941cf83ed03e21fec40087fd22f2205c42b87a70eea1bb4087818b048e475c15b805b0ab20c7c05385f30936190a052c25701921c442e68025073e07c4a7b936529e6169405280a70faa1f343b887530ffe45f40878821234a0adc02a91cd0f321cdc2098e05112124b631686d4878f45e41e3490f91e622f426d8157004a0e7c1e48867115e23344508721248e4bcc1828eb4918b009412b83d307b64f84454889924ae22f23d1c1fd040250bc4ad4715918a1c54496825713e617442778a1f004a0fb44878a2b0e2625cc4eb83d50796254c4dd868f04a2085c3d287a310561ffc376945d1b9a4a1431a8495142a10a49978a0692e7287c4f9890f145600941cf825729664c7c95f87d509b21ffc50a85e902ce110426984731f09243e012839f04ae0f641e983db13ae26ec4a9931f04a24c8238ac257118a032450f89f3004a0e7c38a8a2b121e) (ReplayFast.packedGroup 6 0x3c4aac488b81e25082134c0f104d1221e078952882df03c40b7488181e238a2304c0f10c1117f607885fc90df03c4a70486781e2545242cc0f11cbd10d60788434907b03c488a481d81e24ca2080c0f10201206e0788914900b03c480547fb81e230da3fbc0f122711fc607891ec8f2703c487a476181e2464238ac0f112151c2e07891228e0f03c488c470381e21c2a0eac0f103a91bd671d8fcc8d9b24ec34046b181e2166447f40038012000c056464d81e207f436386cd0b7247b429446058a321814938833a81e303c46fb43bf877e491a321cb1f096232022f6c1571d69179628885808ab312bc08844f38bde141219cc53b067113c61ea837084ab2c0c12a8bfc88e3151c23844e7851a4682263c01f04dd13065228a41095e29220e0c00d25c506ce2a28db481e303c40d981c10e06131c37a867f08361d82189cc7718f2136463f41b38ec207046ff823b1ad103c60e08dff01e209043b040f1898e07040788d69036637fc11d8e2c81e3070418980f1036637fc26386f50e0619fc7168d5b1cb10c4e6c881b3838237fc6c38e7301e20c4c260823b0a9606cc263924b1a5513060e08dff0a62131c24593e5047638dc706833985f2489a189c1c11ce635a424641b3838237fc12281c1036603c46ff84c7048636320d9c10903660c4c9f281c11bfe131c19c8e2d1c1a14c40768929240605fc0c082f905ea35347158e372806363219cc1c1048a37fa189c4c70382122c3588e30836707046ff810908ce06cc24541d38626137c26c8ba4839f020400041c984f24e6a0e0c4391bce1d8426381cf09e61c0c27881d327ca0cdc0e08dc50032072419c8d731c2a05041758b19062e17fc6d54339839213cc27881c11b8a03a424681d327ca1d8419c8d6d028200f43ec84c106020bf43f28d891c221d7ca01811502fe352a19cc1c1091a1d84326833905d60ba438a8d608673072427984f10382371400c80e9098e073c38181d327ca0cdc3b08339098235842ff8d63062e2c640a292351a3513060a0846f807a500219cc1c909e613c40e08dc501d2073c263870303a64f9419b87610a7e08cc11f89bd1ac6452c68d41c989e613c40e08dc501d2131c0e7848d0e06074c9f283370ec2394470e8d7505d600f408d842102fe06043f28d551c821d7ca0181190392452c4a541c183a64f942418703098e1bd434081cf066e1d8426386f50382139a0e9c7610c9a131c0e7870309e2121c242846f1e96074c6cc8db11ca207f42b193d10fb61f9488787870672130429484530c06005c6ac44c1a7ee37240fe859308a239e413c93a305d208fc70e8d3501f6019c0218028867339446cc8485090e156473285e527e6180c9d485291b9216541c28e791c820a0c49541d38ec217b40e9843d0f25074e24384850ec211bc2638f4b0672073c3818643066e4fcc1b980fb09e613c424881d30e0e4fdc22b84550fe205145ad84c105422bf23f8cd2f1a7234843968d188e0f13cc2788d251bd605146cd41d38ac607f438381d300ce010c014916f04ca1b7a2f6c487090a1d842638f4b039e1c0c321833727e6365c248843d09e613c468f814516ba2d6c26c84db0bda2d8457293f71331190e24384850ec211bc7a5833921c2452c3218d971b22362468f8dc700664fb2321c6430f2708fc69946438c8608fc6974643a7a21f6c4018dc7047e349a19cc4c7039e1c0c19c8daf1afe36ac87093d11b4e1f6c4018dc689cf45ac1a5446f890a121c23786430f46139a321c487090a08cc7a58d9888df121424387e70fb611bc728841f27a20c8429b8d991aaa3f1c73c446f8fce1f6c3f58805098e1c0c0e782190672438421487930c86385470d841f08421404001846e8f271fac4028dc709cf08cc2734761898e376a39bc4910f464ec49c3471589e613c47a587608393074c0e781c103921c52326c5430ff5131e39b82190fe2131a2f9c0430245131e39b848d098e13cc7e88cff0a2248242f585f30f261fdc32b843d1a82193237ec00d045d1936704918f1bc917ce3c9873709e63f442468cff098e14443fb82030dfa1bd440b81990db24e1422d92090be6195c6508c930962193240bc48d090a03f4a2847938fee12149f282030f251fee28884c68be717cc69847f78fee123426385112002361a3fbc73704321fc66b487bd8a8619e490447ad82fe400a3d3d3fd08a51d3601e8fbe8e6f1d3439b411b807a4fbc08d47a3892244ca3a6c43d0e9911c62ca84708f07003c8cd464d898e17ac73d8e510c9a36623bac0370f051d363a687748f2738246c382f71ba51dde5f68bef09b22fd23bacda51b0e08d469247718a7a0bdc9cb46218c42141c88547378e9a369439b8dfe8ed3298c52d84d914b91d363a691fd0a8a13cc2788761842a00446e2474d9ce613cc278848d1b8a152c9be4737846e361a38ace331a6a04f46ba46b1847235a2348c0cb0b9616ac8d6464d807e463a1abc1eb095e18dc1ab46439c36124470b45f38d6a1ae472344c1898217cc9fb8da11b3a09fc6c045f397ae0a142f644c19aba34fc6a98279098234322f6cd950982365a2f2c4831cca130473645e1903e138a2accd991ca2387473687771cc9155e094935e898f12343fb8484898b0c4c65044c391864a143ff87ba893b18b4902449b8c824cda24bc713238221f441584f6892b)) (q (ReplayFast.packedGroup 6 0x2df65bc8bf507662f9245bd0491f323c6481f904b1eba14cc6bd8385205603b417a87ac914b229445b48e1802e2382326c5bd0c99155e258855686eb0bcc1ba43a387462df235fc6bf16fd0e8e1da83a290bb00f442e46058c1a18120e4c5390391255e28789569a9b00e4a0543978a3e0e5a486c01b121928a60258d4c846708cc6eb43898c160e22485c71714510996352890a81af035c13243bb8c160eea1c5c293071504be09795509b2b0e14288828b0a1e521413747f184321fc26c8c56b0e0536369e194fc834f00cc0d3488f8e2e4d0a284c3ef111d11a6284846880c30ef40304d8b8e2e4892445c3f31115185638b861490df1954a08458f8b1e21ba6c4cf5d207e3e64a0c904e8e8f361c7ce8f1d0e8e083a6c3d3a3023603b47cb4d818be603e44024d7f90320894a224d7ba07a3e6478c903f1eba0c1ca974bc5978a41626bacf9d20d60a1478e4d739e8a3db41428f069adb12ac60a4d699ec23e7417a902e9ac740fc7cc8f5d288240aa6b0d06d1f3a0c347b04d5da10e419480f872d1e4923be836902f1f3a23bc7b04d5ba056413c7cc82f71a6535566aa8b4906b231e26acc35306b22d3a6aac35306be2c9245cc8b91fb9354e19b944f120d2ef65de81fd066535366d48772934b0a841c282a6926b513c49a494b87a210942434015934a00544a54d4b802a1a0265fc10303a908ce6d182331b09241638786170cc923f647e8c68854b0a9465f44a9920a12a2693c09d04e1040624381011b89181e303870291f7042447d4b7f9a4e2dfc6054d499f360b261648fec87130e2416f4941928214a269fd0d9207a26047af41c782ce071a69dcfa52746419269cd2a129bd34d610d8be29a673e649d1903e9a630d7c1a38af49a5f0d4c1b081109a5b1a743814d2b86be1eba507c1292459071e0e388d102ca283a694d17d1c69349e1dc83b7171934766d18d27047208cc68e4d279b4634a411a8d8a9a4b3e247744d21a86630241af8b049a3f08fc1198ebc9a37086411587f19b461fc22accbef0ab22faa5cecc0309622be216cc2d906d10ebe1d78b9e87770e4c08182e487470e8c1dd8b9c937f26fc0ea4d19843638d2689c6f5268903ce29880f3083d24ce20d893306a60d6c5a6456f8ca215ba499c11106ca0d8458e47398e7224ca686d4b91e1507de0fb8f9c9a133b647d382351fed33fe1f881d499d3462c7684cdd9e3a3e7413b901a997704fc5734ca7886600a264cc093089532562ad921a991b3bf411f8fda990f4174767823d1fd932067cd905d04863b3a637cf5f061a41825e2d08705063e9235fc3b507820f0c5e2427ba6461afc140827b1f2531964428f9b1e360a1482f4c378a6214b48354bd7a02e413413f8f18979f00f47a24bcb8cf212325dec9cd066d2186020919b10c12ede0e585b3058d2e9604e9350941b005c9a681c090c321845064b5b8d4e1a8c4cf4a638a82285252ec1a50911296e42c9168945b2c446268c529457158c479893e8cd71c5c3354a298e321c3c6894a278a7614fca3f8fe493c30e7435189e0944b17f43048488944728bc26f84d91795288638086f30d01287ea5e88188f571eac9c349b58d460e72134c9b504d1286e49d867c942f137c5de4a158b22170a135c59d04d5284e1e6836c94231aa4a074a0f8b221aaa506c041012a110a505c54726ea170a4dfc017137d09ae1c6826a940f02a45d44a03884a122a500c8f3045127f637c8389067527ee391886693f31e4c8a049f785720cea4f9c7f1045d0e960d283a493d327a467446078c0e194429449ef8a3e09ba4f4cb4f096233722b7c4310add183e0f28a3c826f183c0808475026d2796154825712852786353852893af3d3422e49d18e46224a4e7d185087d2736329864f0a51130656284c093970aa412b85d70baa252490849c98b361c0a4e2c6310a51270633886770e0526fe00f8136937b294454e9563152d26ee4a1819c87170e2c04e8bf2936b0e2c0ea46d18d961b44381465d936a1974862865f217d197632e8661218126de696823d1c8926d685990af0cb642aa44ac56b112926c64d285c28daf1c8c36b493f845e24fc48381d4935f1be4377867e935b1ae427149a981f624ba4d2c93b0e292686392954c933b041c242499ba87a3f424ccc0fb0051259635a86bb20c123ee4b288fa931b471c9db498186020c147d649798d4224aa3c2cfad21c642523a3c7470f0925de0b584d48b43098c2d049738d4213423a3c03523661d1c924497187c24f024b2c30d2a75256e7d3902104f242324a9d0b92099252e38286f70d011b364a486cc928344ac2294937a76e0c443a1492f886a0b82267c4cf1257166c22949278d42135a48ecfa51ece0bd48194915884a1b94953490f860e0c247b7416d85ea0c0484c416982da05a40144363a77645741b148b7916e3d22485c4732a390996132816d25521b7a47fc385084923ce037806b03a9041e083860d1a9d23c6146918091c3019403187f6919b4d540968480918b0be46bd485d90ba46ac73148c1920a048472548bf813a0752334c57906ca19a245ecfad1173424c1218ede916b075449f8890915f1924342422d887612aa078c0f1045901c60788070915303c47e5444381e2110a450c0f112c915a60788568913303c44b8489781e224ba448c0f1223916460788590911f) (q (ReplayFast.packedGroup 6 0x240c7d58fa7262e367a20cc3ef03da22620accf9f1f46371c7cb405da7e226942238c14809f10ec7308045087a274c6d3848d0a8e11548dc87250da643dc0dd873d1b89011621d843d1b4e1064022805d0086481c042804f06d2045e72d9140809f11740318065009e0c5432588d5277a0cf408b867709064fc49ae8e3a822f539422e844129fa17cc0ba8043003601d490894e7090a19f44a286470c1a1204212870d097e113440e8529032a14ac993824f022e0564a7185e1083e4194833906b0d7627a44ac8a888bc31f6c3f08789103e1784110859b0ab641c22f0cffb1fee1aec271459b8aaa088208bd05f20a2417478d90531fda045c211855329c636a43ed415982b241a48388ff91bce107a0acc159083e418c833906b10d61aec2f087ea82b31f6c3f087e7103e21ac83a89ad20dd045e830905120ba3c6c82981590e75017620c8045087610f46d3805d0d06396c2cd8bc11cb2045c13986be822f18ac3418daf0c5a189c30282e117ee05b46ba8d7318ca42f4213814107ca1f940ba875f022e090472f459b8d06166c13989a51ac61afe7198daf0a66090472f8f448b373f4c8e189fb1cc21a0c30286bf0b36394235fc64b18ca350c1ef84471c960cda302d03f1e3241346bd8e591a860f7c1c281750b87353480b416d9bbe05b47d2459b9b02153e1ac835315f1111e872838518c9017602e842da6e6123202ec419008a0da421d8e61062a10f46d3801b0c56111c2cd805d04e60a84127859f27ea12344d286771c6611046d78487129214cc265854f0fe235a421387db1c2a1f9c3c48f9f1f06017c11094e3085901761b4848d0cee38ec1b4864b07e6123433b89c90c5636bc31684871292132c0b787f112da43944b48d0d084e1f943a4805d27e2464c1f28175272623dc7c9405d86d24d547358e4b00b9166e20c845c888f377c7d28f6705ea10bea6f8327206501761b48d810d7e3e347af8f9b064e016617a902c808b10ec21e807506e224cc6ec8dd5207e3c64820904d085e108c01c8005009e016402e87e5010a1d2402180451eba254c05880ad03b605dc223441988321154952843b087a369c00d859b23863f4c34182332282019c9038e2f1b5e1c8c2e182730c0a476428c82e10a66358c326c35906a60d0459646058036369c21d8455087a10642cd8fd30d064a948a09207238608cc0338e2f0e46170c2dd8e611b8a25243729237044a25c22e1c54729da15ec8ec92711cc21b7c6e18dc48b37106422a92a5087610f46d3801b06d20fcc730864b0b36010c90385f3120e25a468694e502ea34c44b784270fca1d242e18d9729da09cc058808d1f4238ac83b45c3a422539c2428945246e1814240459b88760da420c8455087a369c00d859b0b8616ec246864b1cc237144a486270dca191c17186fb284a0cea2e1c3690c96123433b8e090a8e10f4a7285c28b3710ec1b48e6108321154952843d1b4e006c2cd85bb0b8209cc1938daf07e637146ff8533097e1b941128d6904e24f041f0896f084e05d43ed87e5221e1d245f28f2127523c522cdc36907e610f424685470cee38242e185270c99106622a92a5087a0dc44999043207e3c64190808d0fca1d2420c92072281106681f8d311e3241247ae817f016209cc20c88b717e5165e2cb859b0ec21fa2736c7230cfd399636995169cbf0bac7cb4e5b808a47ec925854b0d0539664a98d629ca33e947b383011bbd393e7cc8f5d05ea40aa723c57d12912876150859f143934b63928d2c9c8b25b41e493b49393165c4e44e438b8251ca720c3d5118d38fe8b487250d8e216271ec9011f52366c4d289029bcb09cc6f24e3b925639244334daf9b5e00f401c8f069c6f08147a2498193023d141818f6e91f70c2c7d648a591f62292719cd9b298d38c64fd83689c5f219c4f94e2d84b60f82715c2371fe133265a184b1199131be6378f9a9c533e8481882f720f5389607d94a89c431c9c72e4e1f8e4e192c5bf4a058ec6281270ec1951039386e2ce8599138126964d293f082db05b47b34e17869e2c62477c39711dd38467088e151f4245847c94e15846e383a708d07722c2408a707cf5105ea3fa2706d3ad138138261f9864b0b2137fe32b88ef1b2f19dc6cb48efa31a23bc087c8fb021d1b6639186d89bef07849634deb912a535c3814da98f1208826c3c25f1b5134c601f8d86901320c4404442fa09a3c64823903f2096410401c8537084e154c3ed87e710d610bc24784c11a0217742bc8959169a12c46734bf79a622fdc1a68af891df23bc9d184271f5a4ddc7cb4de7a28a10b26f2c96d21c9377e99e8d3a9bb742f4a634dd39b4e1e0c04289450e024ef22f2c5190bc9216e3a2885a9307260c4ae47758eea3c2c7d68ebf1f391dd69d18f1d0eea41b26e7c5110b850de61bc94b52096196c8274dc99f5a409c796900f20d9370e0e289269b6324641634daf9e3a00d47b04dab9e523ea4140905c9b0f00e478547478446247a299d4c71b0e4e8c2998f1d1ec2419c0bf87469b0f3c2c7a28f9d1f4e05fc6c34da9844a14a26d3c01123e136969d2856d282d36867d28f25050241626ced3c7184934de69b81109b373dac7d482f5206d258e4b18fee9b3321c488293a89b2f19c42c889489b032fbc5f584b115e520166c0818f10092f969c980b1011a40725bfc3672911) (ReplayFast.packedGroup 6 0x2bd23c9c8791d591e0e579834d17c51cee1818f9a8a9f03fc171416d8a9e05b235fd0d92079102e393840a8bfb0b840d28fd48a3f4d740d2952284f7106c1ad827a887b2d0466284b11985019e0338cbd076633ba08bc6770bfa045a216c51f1b9d099e133946d1371103633e8609133d0cce2ec860882e715042be89b0822f1aac4e04085a8aa01a6194838703a9019e5dc8bc280cb2d142578b4c80c71a74a474045807a4d22020c43d081a0114020808500ce045c3938e5d038201140208085022e019c393806900ca53f46d38063238645ac0dd845709ae3712031c42d008a01040428117081a019c034845708b60ccc70f83ef00ca53f413980631b4e1e0c2468bc1003637143178627097e1b946d881731c3609c20b9ce330c5605cc6b4841f0fb6443c70a89471f4232647c941738c5625444b1841f27461f6c7d08f93221e326208bc06702e60ccc08b4173881a01140208085017e0704022845708b6103405f8067066610b40f7804500820214034806529fa018c6d38783014634f40ea83690c960cec48a86bf053e0e3c9f8817329ce134235fc3871d3a149c1f04191832e06440ea440d80ce10343c18045261e0fbc39381ed10c243da206c04500820214034806700ca53f43c1930f1b4e10340c986bf2386115c91b8dc48d7f0da40228783261e10340208193037602146d38804881b0114020808500c601a4033806529fa1e0c9878da7081a1cec0ea87f702ce3712206c0450082021403280630f064c3c40e8369008a0104042806306661e0c03380651b4e0fcc325833b0fee206a199cf4300890b46286840c845b1afc0884067808a0104042833305a20dbc3c995570382019c0328da708ae1e8c203840903761bc437784d7045a37123d1c36f10d601123c9c3ef0f06011443091d5261d0cce49980450082021403382d106de412c81f833304e621ac81e87930382116c22b8f5d20924134821803d0d7649d23c9d047207e0114020808500ce3fac03490411bae05d43c98f5d007a44c43ed87e50fce1d7c3d19045034a40ac178914886670114020808500ce46848a042d1908a0fcc022804100361e0c6d38085120e019c44782d1066624d4378870108120f2444042d1908a01140208085017e070421682d088873d7c83082f920590b464228045008202146d3888f05a202fc0e0845b053e110c0dd880588ae01a47308dc5090e135c48a86f927791fae47d8f448887011402080851b4e1e0c1f9844321ee1bc437993bd128a0e3c171851f1a4d0b46422888f008a01040428da704e60fcc148840307aa0f247ab829b100a18ac033806912d2104422b8e6129be2404680841f102e1f6c9f8910d0fd6385470889470aea3e5c1688f92911f0114020808500ce006c3c189071b4e09cc1b8893329f20ccc49a904b207e0b8c37c86530a6221ac81e888f038225747ae90a9209a1f7c89a914126e6139c82790170b12442a447c04500820214033932709ce4502435c29522812116435804523420104042884500ce24cc504486b86e2211602283f30082006c3c18da7010a2184987890700c6238491081ed103a1bc49de881ba7e2280a07fc0ff197d1faea558e328f2701040c6819311511cee38286f70d09122e48a848a8e1b386c4a446bf86ca385a323c3d5034518162588c128bc32a9c52c8ac70ed62b022cdca97146e12c45494533993a2c9c2588c8e88e30894323442f854238b4153441987ae0a9a022c78300890b1634e892b08b905b65f3835f15e504767b5909305f240da081c10301fe33fc16f405d93023e647ae830d209d013e2bc888f2775011600d8da7008a0fbc0278043240e17cc04281ed00ca018c40d881d031e475487b86f10e4e0dbc19d93f1084a1212027c045087a013c02e8da7091a2f049b9811d0e4e0b146cd816d238639643c9823b1c1e3e0a0b6c0451b4e013c2468bc126e60b1402e843d1ad2366c08e872707de10ec00d867102da11746e284871392132c4a4879302de28744b689471a1a38547a28fa71f2605fc6a642c5808a10f4027805d1b4e12345e09373023a1c9c16291c313f10b16022805d091a4dcc6ef843d009e369c5e0811d0e4e36bc1f7843b0ce205b416282730a650b1633883ef1b0243946328e1b04da272c284416da65e11744e48452823b0dbc0b68e59023a366c330841b04f70d0459b411d822219846ed405f9eba413c17c902a80bb013c022843b087a369c00d8455091a01745e08547254a18b402f8dc5097e0474139857b108a4ffc13d411d9b5e38cc2998d690a62107c3ed87e5221e1d2408e8471068a0b1402c8f0b274e3e82162cf07274e3d8a02cc30700b10476217811d1e160b147d3411d88320472217cf6327523d6220cc2f51e2e0b160bf8be4823b04747b4405f8c5a1c9c6d783ef29fa22bc0de81cb1b2e43dca76847104e60b1471985331ad214c420f87e50e92343470a8fe317c901762a3836f1cca46e2027c43d009e12349b9805d1ece377c7d2830105ea10bc823405d808a013c21e848d26e618ac21d8e6113a60c546d78da7003613044808d011c7a15e402e8d69083e1f6c3f08789103e11742438dc50996133425f84190bc20a8450e82a91ba6003402f82a70b36523c72c841b04822dd4576914d1775166e1f784051bd5017e70a8f831f3e017c2cd45e1982a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c040578173223e308c68e866f0afe19d450a8c0503c62fec60f894d0afa25240af848f26ce099c5ad8bfe82e702bc00a816d0afa447c0b98289893a36020b9c0150afa15fc0b987230d02191432482751261099e6028bfb1822078ca5d87d10f6e51dc461934f25d22ffc5ef82190596099a0b9c0af002a05b42be88cf10ca447c35f94cd00ba0f941ef91e326de250c70e415f9846195c60884b7128e204476187e10b4e107c69240af802a05b488f8d1d0ae205cc0af83fb015e2c0410fcb0315f2262457d40af9d9a020405741918c0a307a0b9cbef17e22f9c4c48be882bf15f400a816d14420dec88f8d1d0afe192c38a911f1a3a1afca66805d1f32413c1f283df023e04840c782f7032a244c815888b0ff60ef20a1ce9b14dd01864548682802b00540b9821f0c5a050c00a806107de1c9c88f857f0afa087c337815f05122c9c59288d3142a2cac4bf8ec30bfe4dbc4a3806b0b36433456e86cd081606444e4845c85130d341ff8c63128e18b450a8c670b563b0a0afc143043e19bc2bf911f00c21c9c1f7851d07f614cc0af8b250e3a189c3168a15165625fc761821905121c2c48c8b1f282a2c22144cb250a3a15f42bf868916b61a8458d8b2307621364782859a82bf087c3168015028a087c03083ef0cde15fc88f8727142a0fbc28e857d0afe1c9c44786cc8287087c337857f223e018400a834106b2057c3168b35040a1c9c1f78a1502862ce20afc01506b2087c030862d0a3a19bc2bf872707de28540af8fb70c0624641448b6b16e62c4c5aa80d5148e07a4128916b03da2baa1dec8f3229d0a2688f85710e4e0a245b78b1716b21c748b2884922fa38d410c8b7e851308140a1415f87de19bc2bf87270a3a18442be85710e161a245ad86a10d9a1ac41de815f16e62d941e1871309b21b0443e882b1b9a291a0afc571223e0fbc2bf8727142a0ef414485ab16822da41d4815f149613842d5840b1f2a2bbc573924c89c30f8c0f6916c851315c41de84e9040a3acc2f188791092212c5a08b6914961e741d4815f03d20a2406e92ca85ab453c00c82d4877b2dac43c8b6e843f01843938015119e288434088670c8a1924469899f077a0ffc13a8533164a15c4595897f0b3643348f98add09b2102c10f8b2287ff0d3463084b118bd0ef6393886711a619144cf834106b22ccc1de85b92a010ef61a0872710ce0d6459a8b39078616ac51c81e9219a477456f8b310816087e22693fe80c3005403081738d064aec37a4061802a15c488f8d1d00c218440b9821f164a2c9c58e871f03d618b4595897f077a0ffca5887cf0dce4fa210fc35f069a31e462d84b107f631d20b9c0610cea19bc88f8d1d0afe0054102835306b22d2c3168d59142a050e2d58faa80c315c400a88cf144201840a18b25164e2c741a38b1913f62cac44083fe82870d7c1a6814318f231ec62d84b113f631d463f92c90b5631cc18989fe80c32884467911f1a3a0054102835306820d645a48b2d11d62d2c4fd8d59078616ac88f8a3d1f563e6c0f4817307ca47749928b46802b005431680610e4e005495d8d1d1032235410f8061002a4aec68e857f12fe1c9c3378a152099087e00a862d002a4aec689821f0962018439380152576347446a857f0afa142c68e866f142a25ec36686b109c1087e030801511aa18b464e87272576347465085ab043e20667e991c31d3e1a1c717421f8e4e4aec68e857f0cde28547778081152d018610f80150c22235440c8b27163a01843168b2a80c345643e7885700c1206600a862d002a4aec689821f0962005495d8d1d11aa15c42be89450a170fec24ec94729990fee2bf837b27561ccc40c8a1f1d3235fc9f885d516b61c2a10fc01511aa31e43168ca107f61f3c42b8c9d0c220184650401591aa1a0c2b8857f116e005439386810c9214cc10f8b2511b624ec24e891115ba28dc0548659163d1276595897f146e43348f98add09b24c94591421f8d061c9c34086490a66233c2be857f0ae2087c258897b0d9a127464989111746166c04080a91d12116ca80449d896216ac2cd808123e6433477784d91746164c91b8c8a843f19244c2893b043e09d62dc849c843f14cc65085ab0b360204777857b1d9209d413b8ee71d12082696e848c802b22dc10481f30d0615f42bf8a21119e235432b89350d5a1c8c4fd86810c6a1924299850b164a237446d8b1d16322c8400a91590256087a285c7230d02192431a88cf144227ec35681f30cae2544258897b12fa31d462f86cd0a1645624a8c7230d0218d44678a2113f61ab40f98657130a261c63c8c61002a078ca5d850b824e087e2c187d10f6e0c941918235043e3bc431185f10a1524d6341857111aa25445928b27163a24d459549518d0615c446a8ecd01022a5c54c8a8f13122a424a3d0f326de53f24a2c53318ea324c49ad15911031f4c427888091ab081446a88b7916e1a0a47dc249228e0c9247bc4dd159123860fa84391f763ef4208853b192a501246ac20525763e6245bd11f1f3115ae88f8378894f3a6487984a5094e15ac9b748a9a576344a44cc5632999223e35894ce910316ac2f14879878616ac50c91a30bc521ae3998229274a08ac099951290c3454488b484588362c141ad8af2903708147cc48058b5641323fbc2ed1f2d1e8e0b6872710ce1e0e3c183590682) (ReplayFast.packedGroup 6 0x45e32b82731b2e23bc4ae40859166170414e839d06e2006c04283cf06d2192c9d6843f091a365c31386770a2e15940e381171c9611ec896833a810b170414e836907c20e744598371275a07bc32588a9053a02140e589fd103619dc2464085853a192c1c3808503aa1aa409a810091670e74026836906e2222c4e58225111e1b7c09789ce873b0a742e0801b06e20e74345438783860e1c19d48a993960b0a1cec39d023e0484447888a873b4cec1f0888b275a272c36f8471038a539c1ce4899a74a1a2a447c9cb0a361b7a445d3a5087d22067d3908b04863b6240dc81b087d0e4e8de930a86570ca4195839311a207523e4c7c91101221e1f783f1054922061848f03046a404a3e4c309048608dc76243a1aaa60e841dc8b40854b22049c887c9054911c66cb83690ada11c2440c7c911fa4e4243cd0e1034a121a432c22923c61a1a430c99b21e5212e26f8ad6903716447458702844f00940d190df21b604849aa82271169206637888b2902707844f5480590b2477a305d2f721d6182c993439383aa0e4c2a747fb85de0c247728243214d181e37886068fe72c6c59583a716391f3e2bc9164877702045a1423184620eea303c6f90e02181a3dcc1e925650eee1158a0107761fc23cec10529b110f621e879c8f472b745d48b8f173637dc528479d97aa0eb45da443d878a0eac21e47938912069445247918f221e4c1798fb28f2742941778fdc8f23430485082f71f911e0e37c87010e0a181a081c10305c11cee5d48ca5076631b2385cb3316ba2dbc59f934b16c50e462ce8391098e221a37acab909be2952128c1e904a11b8e39085ec8d7f1afc18282ed1ee51afe7c082eb21451ac688f82528d57026445f46a180224b3232ed06120be1ad482d464d94d21ebc5374645807216c231fc0390c4716242d8461d837e26ea302c2f306163dc22d6c11f031a01c4014427b83d2077c518422d84f608b22b5c4dd1a15148e29b85ad232d14765b08b6f095e2dd2285c6291389138608f891e80cf2ee4033446fa07a43646994145a1d2051423744b78b3a1aaa259c0ff05c1127686c86bf0e764182237d04711ce3d9a229c5632a6d0ffe879843e87f71a1c2b691ca866b273419a43bd965212ea0a2c14502823a4a1d8c00708dd0dee76e8ea1050a3a1a041c03301050a26076846e84eb267c133c5990b3a1c2a125ce61128d087e04081e11135061e68a84b31a05055e11f8faa8287188c280861c815f4d048b98e0480bf184c3bf40158496005402f8845208e344c00a87e900be30540578af3108a050c90484a70a82150c2398aff02ae2c1c2538473091a1b7496e845d0872114c73080171ea9055e5828b010c2e136485b414380be005442294cc815f005402f8845208e02bc25a801500be211474d8a72815f017c00a88450285017e00a805f022202bc95d856a815f005402f821f04ce344c4998111164e1c5c5928275015e48242a08543191a25fc392891111262b7459181df09b6055c47a882522f254840c34275845a240421c8e6084cf344c823801500be087c5928901146e099c13a848d0c624824a664275946e099c13a94cd094e11dc24186dd2a9e3c3213ac89923bd099e0888b270af251d44bf8b2b1d8647cc25384d908e62c8a10fc0150836411c00a805f022212d420d8e9b152d017e00a805f043e106c1ad8b70843f092c40d405f8496005402f835b08362db4499821f12220d6c57683c106822cdc52491c90c7e136c5b392c916ae19642b887f31d3d087e00a805f08360d6c5ba85ab040a344ca3a8faa80bf0054823821f1036468495d8213223e43c413a82670a920a244888b4d17ae017c1da8d9520790a268e48f1884eb15242bc8c1d216a3cd485d8f7b06720a1c13f909b0cba365481442678426152400a880516e9092e95d8860843f081487490f11f3101860de9200802b018400a911f02e705cc82341918c9a064458e8347163106461af834d18b505ce76b823f1f49057e579808114cd02be68f8792802b018400a815f0f06057c10f866f0c2202bc393911f1a3a15f42b880150a3a0fec6c0862d12920d644e482891601057e10f80af223e15f400a824b02be127433786110e4e447c68e857d0afe15c46c086270c5a24c450a852313921ac40b98b0315ea2c1c51981e923c209d457889190e1505ce2b884b103222fe460b8a6d010247847648eef1dd6366426c92f31dd2353467a415f8496087c057801502e618b42be848f183e19bc393911f1a3a15fc50a815e82e7447c0b9424b843e19bc30880af0e4e447c68e857d0ae2005428e83fb1b0218b44a489c90496099c144cb03160e28cc0f482750e1617149df84d90dc6102213acb030afa15fc3448b5b0d422bdc57f83ad09b23aac9a9426789623a6c536424b82862c0210fc0af0e4e447c68e857d0afe00544678a210d021e8c43386350c8a19246c089310b06087c13a857102e6092c5818af5160e2bf45198267046a3f1430988e084cf07a4095871d269e23ec3dd87b90ea6213c4098afa849712c40408a6c82e705cca66421f9d4a3bc417b830d1dc226a474b417398222fec580857104324d3c3dc8a6f0f22020412540afa23e15f400a816d015e0a240b9801502da15c410f8173015e00540b6911f0afa127425885710322300c4c48c0c82e705cc316801502da)) (q (ReplayFast.packedGroup 6 0x71c14780410b7e008445941c7838e0a7247dc4b509b62cf21e0c3c11715058e8fc81a102c62fca47ac56b17a62f6426c8bcc80c3018429448ef896a1312475cd3f1a8a3ee2261c4092192101a1e0cb87149a2b645c48b8104f6130a140c3c1050236aa39cc8e303060604784428184863a1c1408ece87833e6c7ce8fad1f4e3e5c35c85f10e710ea60548ba687470f041d183a91765239e5fa8b7909be2fba090c94303a9047e090811f005115ae2b584df09b6343a471cf77215a05fc79848e195f21ebc580439187221c0a027c111108a2bcc5f7804f17e109ee0f2827a875f0e8c63483af17cd0af615e943891b70bcc7cb48d595e62fbc1b18be68c9f1464327945a91a7246436f47838de21e0a45fc0411a2522ce689920904a521c6091801f1aa5205e43888168d7f1afc84b48a5a07a413c179902a90e321c47b782fd20c121c617f83051ebd205e81e904f06163d723c9c0ff05b91ca674584a48e171c7c20083430fa206d450246a3861a3a822f0c5e11e49178e11e8f508bc304fc74345df85ee40da2eccedf0cb63b6a2d6c01109eb353c28c8d6a89170fc416e447b82ea2f92010c041004111660f692fa888722cc152443d880a1ca21cec4850f521202199cedf05e63b2a08bc93907361a8c17040859f5a3ff411a8ede8043008405f80848187064c2d64085804202140618679102d030e010829b004a170404280b9017a1164746918723be0dbc48393551a8a0e742454021810a15042ec867921aa02142ec867b00420fbc33985910cf2006c4cf85e1067a09cc2e080210bb2021433d8e5d07de19cc33c83670afa178ca65801b0b22267c2f589830886195c3ba80c306660f24385808119d23b7c7508d3111c6045c97b8eca866739741f7843d193e0cca21ec43d1a91030e2ec8021010a19e433d83ef0b8219cc221801b0b22267c72e83670afa178ca65898308f60a4c19985710b460b0416180c30b8a342457384f51446229c8ce85de88f7176401080850cf219ec1f78673003616444cf857d0666008404285d90cf639741b3867904e6195c1f785c10ce6110c00d8591133e17ac2be85e313061dd43c98c9f25ee3424573808108f63522221c0850bb219ec01083ef0ce6164433c801b133e110c2f0c4750909110e2d180850ae2170401085d90cf6397400d83ef0ce616444cf86790afa260c1b385e32996110c2f08333866612122f0ce5d067a327c6848ae70bc212c45508ad115524d2c5644443952e2a64528844303be27fc54845e3845e070424645d98b8202142ec91fd1d1a12322ecc0850b82461c2ec91df0abe17942a0855d1d1a006c2b885a306de0e744388d01120211543d4848519d2178c48a84811a621084424833b1c5212fc3ed917d176e443c25793a9234921c6042918729951766042918700360dbc1ce84c1299512be51685d9095e2c522ecca2d189a313a221c1d3153904c60d182a480db01b406d4021810a17041b8827308860a5c14980210a820da433d8e09003619cc33c86570afa267c2f5877510f2463419d81f703f6070c0de81311a62109c4f087e507c21d240ba93a102c100862218293052e006c042836907e60dc433d8e090ce619e432b82730ac60c9c4cf85eb231a1dd40fb8d31084e115424287db1c52103488685d9055221c40104443810a17041b483710cf638243398679114a23548fe91fb0056006c32b899f0bd60e5c4698443117d2356452808506e2170433c8d4900360da433d8e090ce615042be887911a70cec0e188cd21be0a92466cb5b0731229604283710cf2150486a801b06e2021433d83691c12267c2f583270b8219e432b8273053a1dd445281f703f6246c69884210fca1d2446681750162023422a8e28919b0a940e0825b229d22fe830918f20a121e6a2284848f531ea424647a38d160c9c0874085810a0a5c345801b0b7e16ec430843e8987020444d408588b622fc2dd85bf0b82009404288cd106a1c9c72e90f7037a06fc21f8a1b10f210a443086271b1a36c43d1868b051e24e41a288d3190e130c0408e9305e23b2a261cae515be2b8c2618ada91a7293c2f08a530986295a3d1c34515ba294404087a2919b22fc2df8e428a370204573447d921a11f428d82c0917f4f2c04288bf106a1c9c72e81c11eaa1a2a45fc36f004a22fc1cec135073a3a6245fc36f27960a742dd85c1010a234c45f8e5d03da1bcc466822309c122fe1b781c111aa10fc8e584850ada22fa469c5c1118e234c46ac1c105a2472a469c02511a61a2a2b5c56b1a29234e21f84851fa2128c1ce44af895e12d458748d1a58a39a23f1c7e3091923360d091db1a4d22fe28c92a711991fee48d87fb1f2e0bcc7d645959f3a41a41218ed0810b0214147868b087e02142ca81ff0b7e2182270c12109c122de7d693a320d922d617880591f2d021622d80849167011ca288d4501f20e52454cf5102fa3c4240dcda51035221e0408b109037243428c9416870f4ce48e280f7067502160428297070e068c9e5808488f73a1c7688ecb1dbe00e4179918e873b480423a895c870f0e1c04282970b82006c1ce847b06e111c6443847088f719dc33893cb0a924eb41b482150b2200444458c87054a3a8c21f943d1b8911c64db8da2873b12343f18084870f006c1c383f506e222a44e58470870f02140e3d3cb0919) (ReplayFast.packedGroup 6 0xf9c5c0484b8e3a48c46c5481d896220721f3c3e7096a2b621f3c1e9109620ec06585c52862208c3fc8465085201d4a188829109e1c642e2843f07ce2e22425c75110524eec56c481d83ca5414402c8290ea2020441d8b808ff71bec379892d17091e2e25a81e50f16052a263d0e5088e131c16e401f85ba0b7c00f89ee8f7b34d45ed46d7927a1b5a3d3c58904b1163e2c789a28abb28842ae4793a95e22aa2dcc723092a16e46a547758de6328a39fc3d713411cd62bf89548d971b2c02094c48d970104a6587bd20ca3e949d1899d01251ae617c92788d4b40dc76582431f2d1a8e7a28f6b04863a4a115c32f045519567858e8704863ca22bdc32f0af5193e38c864e8ca70f54153426d8b3a09b2327c71d184915962b291708c1f235408845e38d72259484a45d9a11a1adc84745c18b1253022dec89312561b522ddc3850f25168e905866a8b273dac2f18e928b1b02342254375a046424c81b837521210e3e19393b91a9d05be5138fd6813b02741c789ef0a9d03fe07f816e8af7401c38143f187e23b722b5c5351c25133631686dc89674a549c743af80661cfc041416f896621fc0b741058a761cd204fc105013d0e8e1d183ae813f027c26687a689bb32cc5d784dd195d145e29785168a8f0c9c8f1452798f6222464e451ba6ba3d3413786a509a1145e32d861a89db33845e144c38bb650720c4c42b031111be215846f03c22aca254d06b212a40e442e8f6c89173fa47fd8ffd06ea3f9a23bc84b159d11c611e909288df10ac0c48b4888b71c4c27e445595622acc26c8ab8885b285c67143f19d8e3b3c76f83751d950f0600f847709510e9673083a485cb0bbc7ad42819d261a8c76f418983d2183a02ccf5f00b23e6a0b7c48b125d024e844903305ee3e92027c041009e05bc2be801b0a8219e4339867b012601ac49e92690b7214a43568485288a19e432b843908b611540c487c50ec106262f5918d10fe06240fb80c11c5207ec208841f1a6202343ed885f20ea3eb481d805703e61cac167858d0502409a0c4c7750312337476882bb23150626698885f03123b7c7d68281857608d47fe41898eea372442f8cdc8127150403589a3085a28542bd85931c120fc46d18de303ea10447038d231b7237a402a94050066024c3ed872b01d20b946e880ed046a359c89b8d8482df013c0b7862d009e05bc03593ad0ce219dc2a38a1482df013c0b78de10c92149c00d8975073905be035845508b653b42169269009e123424287a929ce05bca8484730e4e01041b4843f026a06241ef83e5032a063c94c881d12261a2a0c4c68b1102460c3fd82810eed05be3d4848d073a48dc2f981c1239504860c78122809f013c1b840af8ca605ba027c06b009e02bc3698a0a815f013c20283ef003601041b7848d015e3bec36581c1100a10fc2b485b90b7a50f48e540af80d6013c246836f0082101420192a107de168c00d947529da10fc22a80af1fb2063c0388437026a048443740af88524b74084836f08060f8c0e084490dca10dc32a813507820ddc2148041015e22040c48ae711de23d21e0c3e30dca10141cf83ef0e0614243448041015e11bc0c4c189040a22047d48fad0cb623d20c4c3c1110215ac57384b503b2308c0c48c1888df01040888881137a146c2ec40afa10626443bb88f5121622e430b8a2f14ea02bc607404f80d6013c23783ef0036010421f8a0b0d8e16e439285690a1511be1f78e3f28e90e4e11e8ff2852f3a1c11e8f108527324c2588ca0826313a427684ef19e101ae020846f004204c414b825302620a5c010801b072615f44ae85bb0a820a6c1498273129208cc2f586571442114c3ba805d00d6453c36f81cb10f217ea035c00d002e01ac0e08195031e071a237c3930a820084098829711650e4e020802102620a5c689428f8cf23a32098c5c1026108b6815903d05e23d72098c04102620084237801b045a189c2dd899f1a2508b60988041004211bc2a388b2826311bc010828f26e60a642a39001045a130c0988215001a11c400d85bb129104c64998393026111c628c890d044a3d52116c46f0a8e0854006900105324dcc1478021003611c48b7895d0c06193c8de822d032204c6098903c845b17e4746822d1f8511c600d85170a320b440d185f9133e11c47e988b7087e07bc22a947b0ada040464386e5054923f6574933115d922de435856e913308ac94191a91b210e0e0aa83828b7f09c46938099137d11be2df90d511320084139849d116e11bc9c48d3a9133226447e854121a923f61398657113215042be85bb0042006c4ae85eb08b61214a228fb90ee9226601086828d231c443484647817e191a40cc01b1b610dd613e83748f230f2c8fc44f587de34b2267c3cd1aad131600d8956857b166415e429d813e133a100c201133104de0e58136838f07f4515416383fa24fa06cc0d9141903c61f880f080c3171c2e4877e809f116c14e83ef003612143d4804f0b7216f4392881928ca34b487b860900c21202027c041038e12349e587a902c6168ca769475009e010424680150382472c9e7836f11021a2c47a8ae7064e12d43fd84c4809f00546d0804f0382532c27a8790853b01040e388fc82c7071c020829d122207b49108efb0de651d421f90db02c61b7c44c4911808223f61b88014853b44dc0d141c788b6))) (q (q (ReplayFast.packedGroup 6 0xe82280c1b31e550c7e15781b923f6003488f81b30bfe389c18a831f1e763cbc09f885d01da24a47a085010cf21d5c1788f3907fb0a3c1c0c3d706e10c7e88f91fb005606e41578273210e04fc3ec87e50ebe1d249148114855f47f47b641b9a3fa06e47b641d185f217c489794bf0fb6195c86581d106dd06e60dc81b30e7106e688f81b3073e1fd40bf908c820b4fc41e8831e819f14ec6b240518a6a17c40178105225e52fc35986af0fb61f943ee875f00a1023e01e810480a3217419c81d921961ae40aa88c50be203b40fc803d0822223406783810b121dfc02887050aa20ff2028c051011e1caa067c63907d6049c07681f9007a10443e187c70f821edc43481b91072351ca0f80cf0aa2176c2c282af0ba51b0e0aa86c3241e43bc43e831100a206e239cc739030205f479f47399e7205fc8614709850e188237fc6ff1e6d1c16a92886d283d1bfe79e86b71e75188635b85350c4104160828e628db7424c2f8903684fb3d7c13e8f588d330cb45004591a1a61e822a6d3bb104e21a425a8719132618e4a7893328a5745f43d98e748633173415b41778e2e0c620a1cf610a5648f47b381770a923db432d81431eb617c45a98f6882873d9c7b0865b02ee050c29585491eda36547ac85910a9a187a2c8c1770a923db47b38f610cb6050c2c886b51b2a3d6416586991e0e36bc3968d4d0ed64b540ec8bba8d3305dc7b3865b1eae050a2c8c1771b2a3d647b08f670a5615247b6865b0c3615362f78f65084a0dcc3968f571e0d050e29585491eda18447af86b70286186c17988170bde3d6c7b281071ea208f4120c0411d2505de30885711e8a1534120804f1eb903ae29486990b221b6a029c08b0a6e10442c4817b02ee00b48db85b110ee069c38887db01ba443473385cd0bce214c0dc80eb00a60c420e8c315118902660e880988a33078c40e43a384e60e8a237c3cd29b906260c4846e839b08bc28c81fd0a1a234c1144137839a04da16ac2d523c51b1e0fe8860858b1b1c16246f7804a233236cc39f1169197e0ff8d868cbb02fc720463f8c5a54022f1c27f1fcd176611e82971fce18fc7f7448b8e72238c799817d1ef10ac68be82b088871124100417981ca46740bc40e383d24a4407143a1806a109c3f2875f0742054a1f8c03508da05f41d0c00902290e1e3b08014866b0ba481d431787421fca0cec1c5037e06720d1c1a302950bb65118bd08533137c47b42378cba178c2ec4233816a4682061c233008e030c21f4121a05a4184176903c81cf48243f48334816b3d2c1468299052a36d428880b521d608dc09086dd05fe0da40c890b1114a039c63842ffa3aa38841b742379b6a144405a90eb0a5614348fe8f4b051a0a6414a91c5038203f4117823720ba417c830901920a2415c7f6841f0aaa0c5a11bc04105fd02d68fe80411e960a3414c8295003608dc1c380b52672110c17fc2ff07e1110e14a838723fa010464340b5851a0a5402380b52442241c37886ef06764c9c5144387817e36d428681c1238a03f48fe804106eb129c8e542379e960a3414c8295008e08dc1ba8933070e02fc99c8870870f1b6405f844320790dd611b91fd1e961a0a11bc371046e0dc432580bf070d08de8fe8041051a02fc8e2812f046d0c5e20b87da85ff122c11e837485cf229417382ff207508de6d2843e846737b41198da30dfe1bdc1f98705046e3f1c71c86d51be21a047038dd11bea380c6eb83170d6a197c65c423780821f12119cf4b1b4608cc6c282371bf508ce384867904651c269eb82328e033e9c79382852119182e38486f30e02298a21ac54b0516206c21f42bd9ff63f9c7888d4d1fdd026604c82bc872b02349ca412182ca182c1ca40f981f20482081c435020522de07d88d725ed08ae37c86f10fe208aa44bc72706ce279a440d1c31fa638ba303c607094921e617593d287630dcc9c043af87620eba3cac13f0e991d1604587950e8a44d46b880b107664e6a3f5cc6f121e1faa433c8f30bfd203634783b32ac51dee9fa845c8ecf496433346058c0a427c7be40e381c6062c23743c18cda0f04653442b8856100236cc6f111951b5e01286d68d3701ac153466b8d3609c2334c3db1921170e8268f190b8640fa15ed307057a1c0a26ed3930ef64e6a195cae711ea12d41a884dc82070cac08144f38a2214346a84417882e13ca24dc9e31f2d0fd64eb90e48297052c56c43e7847a220a0a5c3e7171629340408b81170e2e240a58b8d0e26079406585cb179220ec3c684b10e962e145c187f908e61924232842909490f9e0a58b8d17122e1c25a83e7104e21a4334861716f10f9e0a58b8d170e079422d414b82962e2c1b28b870e320fd40f284fd104e21a45c485790cd61ba4930414b87ea2e1c1f389090e4618b44d588671be22dec3818127069a18d43248b8302961eec192821909361d84402449b87ea18b436c8d392a01052e09381e5101a1d9c24d92c102950fd65c383e7121212d42588b8b17061c8c4d5864910ce1c0c5bd83f51b46086c5bb481d86be1002402c04100291fee08491528e530d9c39943e795b22e1c1f38b89171617144848a4d103a2e0c39485d70baa272c4a4857114424f3c9df804f0ff51ca65c48b8b149a20745c187090df61c04484887f100a462444b8b8504ca11cc394480583ca20121f3cb87149a) (ReplayFast.packedGroup 6 0x16ee2cb84ef09d218bc318800b990a33e40058cfa8b5f44949d3459789de13ac274951f19ed16462c88882832306442fd8932851f0d649f38d5881570a3c36780aa8b271ad43b8416582ca0f2c0cf458f83ce53ba2bdc46722b515ae2b8800888ff00a423f89768ad316ac9114555844a4d522a7c5390a9d0dfe0aa837e8a9f14d47e245498d3e523a1f7c3ef0d3103ae1f780ea8a6f0fbc355452f87de163a289c3ef0c0d14161f7888089cf0fbc433410387de040a034c3ef00d111c61f7857a813b0fbc04e40ff87de03fa236c3ef0b75105e1f7870c87230fbc1c8440d87de22621f8c3ef0b7d089e1f78226877f0fbc2a7426787de099a1d0c3ef14290e4e1f78596870f0fbc4e4432187de1032080c3ef02010c461f786d085af0fbc51241c787de071a15ac3ef13e50ab61f78a00852f0fbc479416387de058a038c3ef00e10a561f78568851b0fbc448427587de1822138c3ef10b109a61f7883c842b0fbc3b041db87de1c520ecc3ef0e0d07561f7870283a30fbc0ea41cfa61a11cca6d41a787de0aec45041a387de07fc13a417f89be077c5d5917b2a65050e1f7887f0c1104761f786ab04e1046e7d482832121042e1f78386816b0764a1440ab87de296c364828e8113137c1df40839d624dea02ac6492619014e632834503450126a3e8c2a80430fbc1bb82c704d100260208002800f3dac0a18f6e80071a2c01091bf0006001c7948fc71eae139c02491a12122321c811937104e6162423886b7016a15ac2c94007800600840448fc3000e013c8484007800e321c01080031ff2015434591bf006614dc14384230fb61f943f087df0f121d7c3a48847226a1d140048593009640047a5851108e21adc384910b09fe0bcc28185070b0a40dc30d90eb01f61c5c18a822122221d24000804582ea048a004c3f102fa073a003c0a3000637e46fe8ff900421a2c8df92a12122108c3ed90cb000e43c42c9804520463a1400440458d16445c00782130a1e43c42c992bb0006365413785d30db604741b982d68013014c6a6400788461f7c89a87db221a14dc02a81f51bf237f4019841104e60a2c811872d0b12399c311939b06220dcc34782ad043a1c4407491130efe17d42f582e3206d000e010868b237e08f42988e690fb61f943f087df221a1d244239135000e164c87893cb1e9609cc7fd847100120a5c0228c870516076c7f382bd0bb2000c420872d1cce4e6c2ee80df0ede009a022c6b7221613fc28385790c35002634580070466164a003c0210d1646fc73487df226a08f40bf8471000e3c447e38f5709ce46847fd8c871fce09cc35b830b0b123f7c2bc85ae800f05fc23880210d1602247e191bf1cd21f943a487410fb614c411e811b190e4a847fd8007010201dc19c8fe9001203bc02288ff084a1cbc7f34009806610440ed83110012084a003d2a11ff6001c0ed821301560ce40418fe9000a36542f181a6815700cc208807903a20c447f480099b2a3f9a003c0330012001c055810b0105046e73487e50e9214c4019830b02fa046c3a68009178d076e139803308220a2c7f3831100ee4eda0bfc68b0042152c6da8297257609cc8df8531047a532409f8ff701e705fc1d04089848a08e47fc4045872641fa010cedb0d163adc11d8fc3008a3b7c95d808900423b72044cedb0d163adc0228edf26e2012414b92bb04e600ac7a585931da214c421187db0fca1f7c8868749226a0224643828b1d8e353439686231cce4edc9cd81db02fe1a3c8e080c92251022676884230fca1d243af87db0f121f7c95d827326e200ac00885310aaa05f43a283f108da00040f080050012022480182f11d962f0418a822101e6161494782b481e7191494688a6808b1a2c76d8ed10c2203cc2c980450022012414b828d1dba108c10a87df0a0e17ac2f885ef226a3b2c76a82e306e61cb476388ff190e0a1c885428d9db63adc11d804f1f85085676d868b0c2203cc2c9804500920a5c75b8ed10a6210442aa81f508461f6c3f087df219614143bf8847226a3b1c2c38ed3042a3d3410983730d723b2c6ca8c8706161c2210ac68b04e6105a022c68b1da2085488b854904e63b741908e87051a0a547638045190d0c863458eb71db608542a48edd222e09cc76884110aaa108c3ed87e10fbe211c89a83210a0a3b1c20bc28b190e0c2c31043218d16445c10a85491dba3b4421187db0fc2211c3ef913506423b5413985070be2442c7658c87084a0a2c1b9872d1d8d03ce3458edb1da211c487893cb04e63b74119829708461f7c89a80f30a0e20fc76c432184e63b6c2978eb70aaa1a2c2f784171d8e0a2c64386b70c3615e427f40f39d6e3b6c7688039082214bc2aa81f52992196c19080f310be144c3ed44719dbe11c47fe45d39fd23b2c11e90368aa313cc10a42e7806e14e426e412185ce048229dc23d1f051406064818a895307b41b4431f89220c7a1fec02105410fce01082a687df4eb41f983ef0322375a167c98d059e24da18fd3b327150abe3068d5e83732b740408a50836736d41514105a0d648d476e81b923fa0c7c08284a9223e19e41fe867923fa151488f91fb001e06cc15191b90eea0dc48d3873f13aa19aa082c501055e447c8fd80110a7609cc84a9087020a04fc82f83210fca1d7c3a483f08a77140415781b9223e09cc29d9087027e)) (q (ReplayFast.packedGroup 6 0x108418a8471093639143ed808505ee0aa43c48f830ab63e7a0ecc2a10d36121447f83d71bde1dec9e7869d120207640bc4303858e01ac0218483008e012c00982a106061dea0b9c04b00861b2c0b941a38c4e068a181c2a1087e0c0c2cf8e47087e150c34d80ab11650c0e2a189731afa15f416842c7858e120c025804308721d6434542c7858e10e416dcfd100110b1e023804b090a11cc0f8c06b0bb905e60f881790fee3eb2160c32d0572074215ec9ab0c7d0ab60e589f6852b19ac6a08f0f1d5105ee391849503a904e687987472749002e17c800a811f17c401c841105f221d4076808f225e217432283390fb605ec3878139219616ec35c4255983e309412a8bf084e30bd4749426d89e6482212ecfab05ee40e2037ce1917cd00a6037802901cf1514904402981ce09b413980290b663622037c56300de08bc19885b3005209b47ae86572056413c322903e81cf16cc40240298b6601041388029002a09cc0258d32805307f407b806f005216cc2b1822f066201048a7801504ba039c2a085451951039e8a78041002a247c2ea86f303fa158c11786cd01cd09c62b1806f045e0cc48a785b303960a541388545223e0ab430286bf0516157436f42ad839609c42a2806f229e069c90442718ac609c20d3c543034d0a562b191fd04e301bc11783310b6607c4136c06f229e072c2b185430b02069e0d3862704d70f4c36f4209831e06540e841dba57e2c443c98b6a80d301a41df41d99c620dc20bcc303066905961388295087d03d63d580f4826f3e0c7d187371f3d045e0e2861c82070ab40b3840c81ff10e425240d783d205e2010c1ed02c9005e10d88830dd20c92001c11704da013c08b80410006005c13686790412010408b800304da00842be857f038a117400d839301362502010c1170082000c00b826d223e19e4042867308061c9c32b81db19d2035c01082c10082000c88f8ce9080603fc02080850006126c2f8864501b23a847c98f4529a20a340ec954f03f605d401b8d4d0c163eaa06cc5f1007e2492010c6fb0e4e195c0ff802108da166421c899f0bd60364087803b231d03661468137287e3f6406c83f081af045c0208003002e09b433980d7062214ba06bc017022e0b1c0208003021609ac13684030e4e040c88f8679010a33a42b8801b16b624f41f1817505b6439415e80d7018207ec11a8d091f2621047d542db8082000c33c820883b7003c00681170082000c00b826d0cf219cc201857f03b64d5c160881903a211b4983813683b7005c08b8041000609b433c804f08061c9c07f81db008e12320edc017022e09b402080030ce6003c16d802b223e19e4674918d084e1f943a4857d0ae2439406b81fb03b645c422e41db8afa15fc0158013001e042c0ed8b5b12f211ec1f142dba8f21422136c0410d62000a08bc017100a100c8798041022e003414b80f9179610fa08bd0f3008217fc21f40178d56005c2fc872721ee06fc9108679223e013c02081170ac617fc4a381c101a61fac6328a6717de2bcc5f5808109623b5a08bc0411a92021408b826d290e12cc632426d8dae2df208bc7eb25ee014a06bca6717c62fbc5ed91e117e1014e18488da802f1c9c87b81bb004a1aac00b8b5b0735005e02085f90d56447c00b8d490cf21c9c91080530216553408b86a70d3e269c22489a30fd6319413640538d56014c02085f9223e005c6a486790e4e43dc0dd92210df616641cc80d728f2513422487eb04da013c263426d82961ef445440d78bf21aac39390f703761bec1cc911f0082005c6a48679004a035c0278041010a195c674899f0bd60b6c014802b231e217c18486b71f55014e2fc911f0e4e48840e080d3009e014a08bc0410e4e042caa6826c802f17e4339872721ee06ec2ff80170032045ca6183910ded1aae0048699a1e619fe020843e8cd700e4019803f1d0519162f882f9297d188e286850f0e69188610c80088c1303ec705431f8aa60c7a2adc55b29a5181e0208eda88ff3f44039847e839b073400445fb983e52cc6034275890a09d41ce45e38cfe26bc3258d1a85331da414c8acd09b62b420d7c92726f1053e04b930e827707a438c8081096a0d94930932d029e1bac0da81af0275176e2ed83cd2915176e02093e30bb600522eec77b0541176e1e893f31295176687e950487a70aa412b8918806f00dc77d93e307a5174e7a28f6d05063d7a032d27f00ca12c425a8cda8b7f40e47d582f51ed901463bd90e48017002c02845bb80161b0a261c00b0985165e0058a9a8a7b002c9b4451380161de2277c00b0dd913ae005883689d3002c41942e58d9e1b240ea403b80762f3c7ce403b807e00ec7b0405980b21b641728f44806f00dc1e9c66910090e562f5885e806f013c6f7803700363bec1b48371135627ea01bc6dd091a13a433490f11df61ab40ba83d309d613bc3918d211f32413c8268f19006e14f417390171e9a410c1ca911a89df13ac902866900363bec36a84ef1a4224f473644ef8cd2123427483d313ae05d42e144eb891a0f4c274866921e20fd20b1c2b902c513a60cc86dc826309943c140a5864e346a005c4eb09d213bc67b8131014a165c24181311d3213bc27584e9195a33dc4f6935d04ca33042dd851309d213bc2cb8483026213ac67b935d198209944f68e99195a10c44a4850b0015) (q (ReplayFast.packedGroup 6 0x6c4d5452f80362552294c01b129105ae00d816a84d3006c13441618036058228ec01b25cd146600d8906841f006c29441c984f2083c0e44515a6f6216c9db423f847e40fa287c03f1cc5017602e849c847f3e7411f8ed08a1315142c0417b8c5a05ea08ac03d022a1d6c3f09131232e424227dc48f23950496040812489f33eac95d9094824b4eec4148751024913d61af8e9a8647049c31e84e90bee0c8a011c0230e85138612a800889bb14fc1028794899707a4956883a898f059c02a92e7037a4a62261c5c91d2112ce54c8a07021512a654e8a9709b22a52252c3c50bd9126e055800880932e640244495806e2f0a234c2711d41033e17880ce8897108c43b8e88885f234400041879992333202bc51d1a0e061a011c5870aa6104c296877f00ae104c887872b08d2008c2254321885e0f92149c293165508060098200858b491497e918882f71c8c0bd41b383660a7a012c025058a1232012c5f9058a1ea4205804f0ce60d9c393845d070e0094254819f2ac20682012c7270bf219cc16287a90816013c22e8387090a00942248321133e11e4724440b81865142162c0ab0bf1017602e841502f1089e34e92e48397173406480d6825b0f5420541018e32199490584fa81d7079c0f58a6e815719e41b886791d1a02ac01282270cf2013c2a186290e4a1dd442191a708de03ac27a948b0ac2158c1b7833b1cc206f40e5812d02021124a2882c488fb40347a2428d80260a3223dcd7306f604fc99e4227815619e41b885430cf216040f686790ac60dbc010899527e24d5411380c32ad907760f381dd14bd0f46065834b8b9645d492a40e38196038a171c4bf0ef507f60fe83d10a220b8c3b9854504e6356a171c1fd0a8a09cc6c441fd88f60f5c1e8857f0a2207f471282e283fb0d2c0fe86f10df2493a23dc5410db907f6288850f03fa0cdc014899f12650f462a083d10db9083e3c0820e88e32d6c8e1417b94421a04467817b2409103e06492aa876b09442e743a18dc21b9c2f343778dca48dc1ee435d86ee14221aac00306d10d468c488290ea207a441d82451bb90d26545834d146d0c4610c856a85f3013c035880485eb032c2e580d6804307b401080c323b50b667498ecb05f20bd476f92bb1d410af62ea8a210bae2522128c4df04a10a5e8bd8296855718b439182bd10a2013c2dc429783ba136c6b74259a4ba20342c5825884af172c38e92fe84ab154400685ac82170a5c12b8c27183e09540858c130c6e2c0c25881e51c462fc214bd55504a9095e14b8257180d0a5e60f825506c62c0a12bcc1f04aa1c640858c1316063bec0a58bf102260d742ab4255984a2fc45818c1f04aa0d64581810b182612c482342558606095c12a8c07006e4ad212bc10b18262c0c60f84b10bf5095660f801b0296095426f84db184e25d460d4255980e042c6098b030962095c8ff410b960629c40858d9d010204d60208ed6824b4bac996410b808204d40928c1f0c92042c18180148217042c2bf8c0706be2224603835f14e2020402080371d9a309c1d086792455042e37786f30082042a09ac67f0c9204d433e8bf10c2222bc19e94e5184e307c00d843112aa095460389d3000509569ce8265183504d632494e5184e307c09286ef0e4e394c6038c1b09b251844444125829604946138255180e04d45fe83490112307a09ac125184e052c12a8c071cfa1f543e581350556309402a829685570494613814b04aa301c73e87d510560aac60f42979d3215ec60d4255983e052c0928c2717e2044ca508c25025e0d641818f5d0be60052092c12517e102d61a880b4824b0d6414b814b04aa0e7c1d58c010d3e20b46ce9047024a013c421412586b2307c14b8725029609541cf83ab18021a7c4168c250226006c4b58c1b09b61e2c09292012896493c075425594e2307c0898255183617b43da864f0eda19249ad876306ce23945fe4255862211cc74c8254852f307c0a58c0706aa0ed444484db18360c449788c2484af301c1da8bf0835f0aa412b892305c9067e0f68167118e030c0cf4193964a2b7426f8b2a831b1c942de4143822252740888cc719dd030e0a180b70082066401280c2828702fc0c9818d0332009405b811f052e103c33c8485008e19cc21c866d0afa15fc33d845705b206bc23e8142881f011c05b8199004a0dc421c92210de219b437785e5006e103c1ce8457246d0b660cc8025031a064c33d81731be643dc4cf82d90ded11b614f819905410b860f581e9156d01a603482e0876b0edc1da814a807f00cc01f8ea083c70d7c0f1405380a64372221c6a70b4110f628a8622827715e409d44358e2e1f3a1f7c1c307dd108631689d0882f176c6dd440d8e3e146204ec1c501390fc69b98434878f1e8c68942ff87aa0bfa13fc27f09b9078e0f1870a813b06ec04e41ff83fe105a128c251175606c41e3882487bf02a492283bfa3de49b21ccc4d909f10e4672e86f32aae47dc19ac4e10c8d0cc60e0801308850c9630887110ae2130c31a867c862319244b5430386ce000a163c3d329a907661ef803707b905ce2cc859d0429010e24d82f70109004e023804b04e6010c0158013001e0b1c181806b054210fc0b981d90afa15fc242877b08ba4f3c2cf809f128107660ec82a10d36121447f877b08ba4f3c265890102f207dc1b7843d06e2) (ReplayFast.packedGroup 6 0x1084449872503b212340498a1103b20dcc96e8d5d182a43c422340f78d3a4d7426a81d903761c948b5804f1125024e24690f10126127402786dc81271a7404984d706ee0e2c392889281271234878918d006e4b4425f86ad100e02840fb81fb02f2277c28d90ff009e11cc3f084210126207c2718c150152130206fc4230fbe44d43f287490fb6443429a88411b5a35c49c9939b01be4b52079c08519d2109c8db87e10a0e4faa078c32705b9039e3b98178819f01e41eb804500820aac1b888b3117e033c129403180f200c431681110d921b3c1eb806f008a09cc1b08d3306d602ac004832f0fe206bc938888a811f0104047403180f20a6c01483d707b60a4435680450082039caa7833101ee064415583711d9a3e6480b854f00620722073c079053600a41eb82910d5a0aac020804512660dc47668f5d1f32405c2a7802f03910366022829e80f302f402082f9008a210c36e86312a960f0403c808a811f0dc4459408b85b610fa03cc3f1015622ca022cdb70466123201ec20300a6246c019c2ef207500a601480411db900a6019803d1e9601140149091212a196c8434045805242442ff8033007a023c0198029212200f411e8ffb21e2095481c90870be209cc0149091006641ac73487e1108e1f943a487db221a30dc01e82331e5600b430f861b05e6417c14590251b5a022c9c980df010215a426f8258806700a403a8fe0803f011c63290e504e6111c0ec801f0ee60d9c2f24029a0d600f403c904d020a02ac7d5909527a208d43f28ffb0f0e00a4023940d090a0abc12e4029a0d601e482681051f5608d47fd80290ac64f443f088470fca1e1c055909502de00f479581ab20be00cc13990e5040a182481c80d9272e195c35687e9174a011410482b9287101161f183e5071a100c0784033a0d601e4826803d020a3eac9e887e50f0e02ac84a8749046a3fec019940d0bee097481280fb1c4e4e4c0068044808f030c023823304e64b742db948680f301e40ab408f9e96425203cd1fd007b039c01e9091020a3eac055909520d6010476e8f6d283201e4795847b225e1f943af9419061a0ebc054951880f3039c01e9091020a3eac0208edd1eda41ac0559095046a3feca0c8273061a05bc843813f0f2a0ce40ba903901a6389a01ec0410ae2039c76e82431f5600f42709038807b01048358f6d1dba01e484a82431f563804047803d1e563d5c82f4079986e01048358f6d00f215c476e861104863f8404084f91b6e09cc79580f3211901e60208f0120d6039c7b6856b04aa40e403c8f2b1b6e3d5c84a803d20bd01e607380411dba15ac12a9039186e41ac7b690a90fca1d243ed82031c0201e40459025011e13e4139828b085e05f482f408f807a023a03ccf6d01da07e4835841100823b7401780ad0e5609cc03c833909f1039e84380411dba413407382391ff5039e0739073209a10e47b6906b00823b742b68073027a00bc848866109f60ef2073c0411dba41340ab842900823db476e904d027a1814848854520d617ec43c87e1047240e44088ffb0ac6039c32b824b239e42049539445091a11346db845c8c0b010476e85ff848a41322fdc7d920d517de83580ab020a42547d5951b28324e8c11a905f1eda09743048ffa8be702ac402428181821dcc14045ed953a2a5c5288c7d151917ae064834283a3026c0e840c7818e03922eec3a7151917667d58f9b0d6e3eb22ebcb2b01022a722e7c52928cd16f63ea87cd0ffe45f494291331c6916ee22b86e48b73030c22492ce8b5b38349ba406d813601b22d0c0411db115a632d9405101e12f2189c74f0e961edc8be801684a310a48bb406f85f201bc1898c7918e60be41288c7f0a7e044463d8a8f0882095c25a8b1c80df094463f806f173e31e42b484db18ee089c2dc8c7305f214fc0888a8f18f616842d68659261e363a2b4cc7b18f21c7463982f9151e032c1e5c2c50882117405188ba84a331e40378b9f18e60be45478c7b04a2137c5f382c508820c4e1e5845c80df16ec63c803718fe2a3c58e81e118e60be463d85cb0ad20c4c2638c750962095ca158441105255ac427806e8ad331e401b8c7f151e2c740f08c7305f231ec2e582c50ad21104ab58be68b7704445478c7b18e6172c01b8c7f163a31e49dd8829109e38645f384b504ae110417c956a8a7f14fc31f45a3929e50ac37485a2879731ec63c80bf173e028c5478c7324da1d4458e8829079516e617c8421022231e40518c7b18e616b638e8a8f019611742208579069516860ba8429173e31e45478be7015231cc1dfc3bf1c090f2e17c871d27762eacaa1811118fe108463b400b807a002a0fec887150500861e58020819f150c0fe403d807a033a2c9c2f90ca5106617c8418899b02ac76643ef837a0fba1f8c2f909990416027810485cf02ac1f8416382c645ba0c8c33d032109e613c82e68b173c5c2c98f26831717640c5415b82b654122c0d083077a419a16fcc5517263b3c1e28c3285bb0b7416f80191af115ee061833087eb09cc1fa417b86b615e40bb86e91209006e00d817a898f006c26343c180360f0215ec01b057911c600d84708557006c15541178036045a23fc01b08fd04c600d813082d3006c0b4411f8036047a2aec01b12ed142e00d850a8ab7006c4a0455380362d6a2a8c01b1181150600d899e8a7f))))) (q (q (q (ReplayFast.packedGroup 6 0xd345b8401f800e042a007c10b160a2c042bc81e90b45001e17c800f008e001c139801f290e025c014808f00e216ac22b805104de1b9404a4051803e09cc0078041011e521c02880150b3216742d6409585da416c1418fa6808f011c00f800f178a174c0ba8041005201c404a82830d763e9a04ac00f003e3e6c76784dd20a101c6020805104e617cc0388051003e01b445f40718052023c007801f000e028c2e98bc500e23a8409f802f16e62d6421f8b6f08520efa038c01f001e00a41418c8080a31234023c00704e6011c402401182e61fa2007c00704e64b74246804104e617cc139800725ba023c00a843f090e01c4007801101760f941f184030b76371425084a306ba00a4047801f13660144a678cbb12b501c6003827325ba023c04c937505a224440038273012a121c014808f087e007c00a8403063601c44d98051299e256c8e5813f08e6128404d8ae68133001c13992dd090e023c00a86770ce2026418183e48133025421f8197016e027c038826925263f4404c82c301b5014623e801f808a001e00f8273223e028400f805104e643c4003821280a3014400fc2f9003d0146028952081430be400f805184e64aea00fc01f18c900be52585ab148d007e00f82731009007e00f806d0156010401490bd1ae643941bd843f009a00bc11e82851f060fd422e8051071a028423f401f891a00a438087850d6a35d4698933d232e1f8442390e5003e42f428b80090be2010430486a4803f00a438087850d6a35d469891970fc2207c42390e5011e007c069811b015202bc525411b85c6138a069c58b1e1502be99e90e508ba0144242859f279e11e42a08ac4811f0be413980af011e1a7c31f8910811f02bc06982f9006e09cc1d183dd07e21b7478d86312302023a057c11b01a60be4057803704e611bc15581111202047c318813d0d425144243846708e6050425a8c9d152e087c6424141964e2b745928b1b2a7e2c8a09ed48b04e6117478e8f171e9a439496191011e0e1784144411f8e4a0be4449803704e61f8c17c86dd091a4b74028411b815e046c51b8b2701a62c940c580cb163d046e06982f9006e09cc79286a128a21234139918113663e940a78ed7028a090c055908481a70be405780d3023618c408f40d3806e02bc0698037015e04f425a811b0c5a044209eca3701522b7208fc029006e09cc25985a9050e028c82c933d2106176c92f903320ca3d9c07687ac82370aac01b80af01460be43f190e5267a240422e848508e64fd2069c3a9152d02be139804b04e64aec08f8109015e016409e803704e608147cc8f9b009e02ac08d90d7110a053c3508ea11b7e14ea057c205015e115c2ed811f021204f472780ab1b3602bc6b4803b0c523e5c07686d30b7e14b436486cf0c5a1ab47d085870a4624740698115027e010475040d3823e042448e8fa71b3600dc1398d6922621f6c4018f971f4211ac7d187e11022044c1b884110d4207e41e680d30902123c25d84b90ae64fec47d40d381a6089c239930f02ca472a057c11f0bb6042409e8e4f0da61b24367862d0c6218a422e90e504e637948dd8f4d015e284a09ec2eb05fa0c047cd85db1f2d047e01b8273023e1124967804b05f2120c96190e50a36014208fc11f1eba123409e8f4505d20bec7ad85db1ebd04f613992bb0919047e139804b009e09cc083811f257635ca08fc273020e013c08f8f5f1eae38da08fc029073e0a1c2e9827d11e23c1a083c06d0095041634086850c4e18bc0d38818813f192404d407b8a5a01ec13f409d88360cf448b835f06b201ba04dc0bb016e0f02049c4f30011022e3ac800880db126c020806d0ada01cc055848306e901b602080ab087d01a6055806d00d219fa036c04f01861172034c0ab0876022c05584831d3210cc08f80a101360732017c0090caa01a47918e871e5201b4300854b1e4a3a1c01785e11e3a14c496987e11022091478c804f26e20954014800d257622541638f1704e603b4494920305e23c6c14582e51e2a46d42c48657097a3c9c26f91b680db3c947948f2d243e3c5c12a82451e3101a632a8f1d1e523c940848daf25a61f6c3f087fb1e5a20443f2875f0fce01a478c823b0282198478891cf09763c7c247937307f501a607784671e4a3ca49b98e870bc2057408c8f1f001209549d284a725763c5c17382f11e3500e676f86b51db1001663282a7000a052c082818302960f14085804b14ea2c1c611918910521d4460780cb114d001611b849d00520a9c63280690a6a0c240298c65054e3c2c01481751f3a121422e8423007235340a991b7034a041c3ed8f93000a140c18a8f830f1225b4154822080d300dc3f58b07021229d40ba810b1e5a3eb401e8279204e02740d081ed03c6302a025c48501ee123496e8093009601a4953839d0a22497c0bc4069806e01a421d801480d30e943f18178809701a4155804a80d3024c07b82f91bde1174034839d04ea1c940ec809f27ea26d2025c09301ee013c6f7845d00d200dc0258e61089206341b6404b809e37bc01b84a30866012c0ec879d080607440c6404ba7ea00a43569511038a55840b486df0b0600ac0258de5236e07da034c0fd006e4a9c21288ff020e18341d283cd058607bc0368068820b3cb478d830b06123c1c8788f0a8127024c07bc2f90db9024e17c80f708e6) (ReplayFast.packedGroup 6 0x2e8c00490f3265d015605481510072101419e80bb07ae00c408d809900361c745d684db1936015408881930bae12b46498649012a10f49978265039e113c14e84310ab5015600d80a9017605441eb814f013100e605480bb02a20f5c01c80310132046c00d80550222053e09d8b2a80ab02645d684db19361c9c02085d722d606f402a82931dad00e605480bb02a20f5c01882f90236026426f8029029e04443938041032606e48b58ecd007206fc1a6862f0c4e2e6c135865f1031053e01880bb0152006c04c815107ae046c0a74151806202a405d811b003602640a894a70bf204c6098819282a30be405d80a900ce00c408d801b013205443ba9007032604c4012800882a302a40a8872706ce009434c954c82a302ec17c80a900ce097c0a886dd0e7e0dbc112850a82a3044405d80310152046c04c801b029f04ec0c9411b9c420e42069c2f908ba028622080a0815301bc17c80d3015214fc04c801b25021c7464480cb06862caa054c0d3055601bc00d80310132046c0a884d9029e199c3ea80a919110546018806f003602640a786670faa02a4641414f86be4e0a08dc06f0236026456e81b906be132c5d0411b8176395c03780d3098e053c08d835f062d046e03780d3098e006c04c81e92966046c6c1414f8036026433387af02371f543ff80bb0036026417c956b0882491432140d3813201bc00d811106c6232458f40a781a64f3a018c2f90176026400d80a700de3a3c1cf9189105e1f5c018811b00de006c2068316814f029c0a787270c9645b41b381bf0209053e08880bb193e00c4053809900364624414884f104a215c8bc8823055207a409d81770dd217141118b2b11ba2c6c0a0833515b900c604c801b231220bc3eb80bb0062529c0378e8f0cce0e7c1f88d2e806302ec01880a70132006c8c4882f0fae0be419e866700de327c1eb841900ce467c12f81bd0dba0466285895f0aa903de05d83d701ed031e1c880ba814f026400d9189014e20a43a8809903d22c64040883b18b9029e04c801b231220bc3eb80a710c601ba053c0bb014e031c041836f294d031e04c801b231220a43a881e91912175c41d40a781760bfc04c801b231220a40f480a717421d440dc883a814f02ec64f80990036462441487510552029c63580cb114e2c6a053d189104a215c8bc88230f7e07a438e868f2a6623b40138c7d1cfe0ecc89f91c1014e03b473382d30f321e5c8d988470232187c063899282831efc38e95330d1e39fc476853d076631f430a91c10be2130a063d189104e21a43b1871d096a4cd411e941e8177001c04c8a67003602ec8c488290ea207a40af883b17d102ee05d814100de07b40ba8099000e299c0f4801b15e6053c063877702ce131c5f584b10252541441388290ec61d440af80e10292028c919414f800e2bcc04c8a67003604c609d81108177001c04c814b11ce136c5f6800702620be40a0806f0e4a02ec08888930c22299c00d8099029e198a098c00705f205040378725112618c405d8559026225aa0a7c5790035050604c801b000e0fdc0b688890e3a0be4579860f02be2014256853f06d22fac9648776827b0f3c08d411fa3321c7495940c787e2020c1ec814a80ef01dc063411b84b6019a06dc5730b924f7a00dc0070216026400d806f01b60f5c08d8ca481b7026408f81111532036c593411f803601bc54c80070216020c593808100823b3c08f80c9186a327c710873a823f026400d806f000e042c0418ca5164e2a640f492ab0ea220a422d9353175614cc08f8c96824b049c189411b9316263c54c83c907aa31b41da8ba880372c9c04c801b0a6634aa00dc11b02220fdc04c82f9003610849648ca5067e022408fc4c71751006e08d801b0221046e1b180988037325c1fb809902362ea494084db194a149c19e801a8237325c1fb8007021602643348ca509b20d7c29340db83d2106c09240d981961c741e540d3835e18c409840bb8c5a224a05bc09916560a4c25a88af022102a604c82f90ea61ffc9369253248902865288ba9248a2e8204cc099014202a46aa40af8e3e173446f8883048a1e7a050c00717de0284054cc85152e2c9404081e1193a01042e5821f25b220ec08884290ea6020c4298ca11b1e440a050ca97193a01bc38f8b2501022564642409b8b9a20841f388aa8133001c5f7409780823b3204ac47300aa070c269408f8792548a041c3d707e101c602081b91dbd019e06c82a280cb01c46778ab719d6339c0328bc317561c7417080672566310a033c07119de33ac673806517862eac412885710461efc26f871d0552023c65e80670ed631f4406868f02fe0dfc73385a701061b02047c07119de339c0328bc309be2adc67586e519a21104162406599a201c46778ce705c20be455b8ceb00ca55ac22e8c0901461a42032cceb0b96059c0388cef156e339c220844f04ae49143fc88491c32302405f80650aa24af2038c49500e201bc6758ce70e3a2d34089808f19b624cc2ab408f82e232f41f481510d3a339c1708ab719d611cc268844119a2032c2e58d17024e3a6465540718d5a33ac673871d05c22adc4ee89db0e7a44842208cd10196172c12b924507be1fe43fe8091181221246218d9308e632f466d83e902aa144c24c84ef07421a4c34a93410a5a15d48a140518b9a137c9df4047996a)) (q (ReplayFast.packedGroup 6 0x29140188e57147628fc2e5871d05f24c7ca5987d50f9a1ffc29e84c72ad629042208dbc80d300dc525801b007228f41dc8031148a0be451a931f0faa1ffcab59435147d00e60378030805f00e45218063148a1ab426c8069005e28cc7108a45003628f41dc92be80df38840314069948a290c26c868d00c6291c034861100e21c9c03d950900de15c4a13407b948601a430880630d1a291426c8071112e28e41f58727148e1c74520864104ea17142cb4071948a006c51e818907724972037c0630036290c0348619148a136432b82f9091e12ec40887e1083e431a034ca4509b21a34523871d0d7a21ec4279341147d018e0318037149629145248a470e3a01c452084c10c6e01a452181670cba28cc51f802f0b96276470c81a9035a213442484e910161a2424f846709a901a652480710982006c01b8a4b0c2e2914523871d05f21a3426c806910fa01bc51983c3092d01c652280371496291c38e82f900b6290c34684d900d221f4018806faad611042644069948a00dc52584d90d1a006c524806303da185c52391c10c4a0eb451992fb1475018e00d8a49006e292c30b8a45147a52341ab939d1482290c02dc167257a06f494c851c807300dc5254031800e28ca00dc0310176026417c8039006e294400d83f10842020c1cf8a9512c201ba00dc0310222026400d809500dd006e0188039006e294403480bb0132006c38e82f9294e0f5c031833d013900e617c80290062006c04c8a9d00b629445d58829109e00e408880a1012100e60188a9d0036026402d8a51250201bc26f803906ce010454885cb27be15c41ff856a80b700e419e8031013201c403788890f5e12a403d805a807300c417c8029153a01a405d8007013200e405481751c42000403787490fca108c83384a90d76131c2cd94b2815300e432b801b05f200a40188a9d0b4e01a405d8007013229440ef84df17564a04411882500de1efc8bc88570bf20e7c1e48a8d0bda1a3c73f8027238200d428a40398062006c17c8029153a0264088805b14a202845d5803914ed0286154801b00622a742d38069114602ec04c8a5103be137c5d5928101b6208c412806f0f7e45e442b8c9f151a17b473f81410bea3a4204ec067152a28dc12784db2a8612d441388230ec61efc40a809d151a1a5c9398383288605f405a855701e902762a480ba80e302ec710805a80d300c404c806900e2044404ac363146d01e6421896a80d301c4088803100d2294405d809900361c740378095153a018c54a95431052213c048806f0062025454e807101760be41eb806704be467c0de94a7193e01e41b78419023203da04ac07102220264018806914a202ec00d8bab02fe20a4546884f193e024621a8a7680e30264018806914a2077c451889f0176006c38e800700e22a7426f8bab02fe209c4118829151a1edc8be884f146e02440378c9f079229dc01283ed0b9a4594911852d0aea16944e98a8b06920c8c10d8e810efa0acc066879b0f4d0246940809880e300c40348a510176026417c808307e21084037839f152a0a5c6e540698062016c05d8669153a0be403483cf017e53a479384a9098e4d742cd84830dfd01a6018805b00e229dc05d8669151a01a403781ed07aa1c9c09693af0206067c54584a9043602fc7894069806202ec3348a9d01320e9c95f8069296501ee263859a80e300c403d8071151901ee05d82f9027901c60188a3701763884037835f0062026405d8e2100de19a454e83a7132e491c034c59b098e12a202dc05b022200c405d809905f228dc034806f25e20e7c01b8067153a096c2ee4069818e016e08880310036026453b8a37277600e6414884f086900c602d803900de026400d871d05f214fc0888071006230b400d803900de026417c805b0a7e01a4088407180e2028c22e8441248a1ffc12b83d10faa1984333407181961c742c7818b0cc21962034c1e90b9a18ca02dc03900de026400d82f900b64a0403480d9191101a600d8099007201bc02d928109b6326c0188c39012205d438e82f9191217a422086e508ba0a940cd405b813207a400d82f900f600a4034807100b6047c35d809d165501a603d803900de00c4584835f00d1016e064801b0b9a00e4037805b013101ee018803900de02640f4801b0e3a2e3c5d6818529e60a9408f86bb03a64db437288530ffe0282038c01b007201bc33387d3109e1f543a980990e3a4c640c2850110424db4455807b165501a6018803900de026444487af18722c2426c8363096230c408884c7185d00e605d806907ae00e2034c071007300e459580690192006c04c85d70276204c0e5815b0222319c2b8872706ce02da038c0bb010601a400d809905f214840dd81bd00ce093c8d287a510561d4ca8285011a6e028c95e877a80d300e401880bb0036026461c8083022204ec584405586ce025a01cc03900aa1ab40344039803601542e680990e3a00e43d2885311060c442f340698176006c04c82f91c420f5432e811100ce093c8d287a5105646249dd938280ab0be401880bb00aa2e3caab83d50c8e01a411b40558132137c0188b090102168201cc09910561d4c3ff8bab0a02028c069403185f202ec01880a9023601540e9809909be054401c83d7003600a435a813101760cf41eb809900361c741b38193037201c425686710156) (q (ReplayFast.packedGroup 6 0x29845678477233101c60408a0e80cb29d40408b06805f2c1c0178a7480b7008c1a9801a806b0194003810b00461c840f58035004e0d7c334842b15aa1f54415805b26a62b2a01ac065000e042c011803500aa20243348b730e4210ac3ea882b03d64d4c02d8b64806b008c390835f08561f543a987d10ec6020400381eb02ea0d0c265807701c206d40628147006a006c058810d0e8627d44f8872a80cb001c08580230e423404015805509620d7c040895919e5015633482f90e4207ac5b9801b06a650ec3ea956b10561ffc5aa844126a625642308b6500ea10a472693250a8210fa015c02709622b0a011c09500ca01e40f4807b004600ac4f48055168e2d2c26c9189104620a43fc875100e22d0a02ac07b004627a403c8065010212c466a8cd909b21e3406581868057123c04a807900f6008c03280550cae0104015809f1db2419c040807d0779027e147801a8057010404a807900ca01ec292805505f200ac22e80a3013e10b445d8ed901960eea015c055025e123c04a807900f6019432b93f508ae0284004843f274a272c44786df0056045c21682bf0b01028602a84570c92025403d806501fe10e423a94fd0a82070c0de813308a20e4c0b0842d2091025602a80950c924cbc96481cf06d210e48e140958142019403c81e900f6149401182f9000e33245ce80a71696036426f8ae12ad6110404a40a780ca008c664807903d202042588cd925b20bd40208dc08143006c03c807b004627a45a78d59259202041b48096812b49141e888010ae215ac3aa8fd124ce20ea03cc02300ca025402a8079156219249978431279e09942944079814e295403d8ab900ca13640038a69156a0be40c4935310461fe440a80790141029e032807b157223e49a988230ff21a342928ab52572119c41584d900462ab42e593df014e2abc253856a814f12442498465036e13aa04acaaf0962009a011c0550556008a048c3590035008e0328023012210b484140238046001c53480bf05f20194292809515720244558845509ee208c3fc881524a2028610381b124aa2ab2011c023012a0194669950510521d4406588a7169d008e04a809100ca008c26c80a08047025403280910046028605080cb19950286a8288290ea2229c5a34023812a01942928065000e07a4a8288290ea201dc411881502ea008c0d881b5018a032c12389c713862d0ca8288270ec607a4040814919ea00d40778730804754144148751104620543fc81e902ea056c45d88a700fa23a45a1825713b23774702844500464e9a04ac09100ca2ad46768cdf03d24d4c4148751199e032c9558b4a8123001c0488095014229a452a80bf1e49028609a808100ca024429280e3168502560488065012a33b455c818b0196334a04ac0a700c90246032809501420244053c4df210502862928ced157231143dc9504812304d404a80650a4a02440c48ab514fa173403284fd24c2208c11e8d291559024609a8095005a12fc032800701022d2c29281e909fa4acc0488c40812b0254a4182a9026a12fc0328525000e13f441187f90142020406e8ae1169e2d2c5a192550882366463e86e51675028609a8065156a2ae452a86f5004e2ab42e593df048a027618e801a812b04d425f80650a4a001c0ba8095031222c44568ab514d22ae472b8aa507d21a3c0008aad0e8613f42e589d90fce443c411926109d2169c2d2858d0ff215d43bf863b08bd02560ba802d097e14940408b4b168602460f485cb25fe27642d7858c80cb006c0328d551566025c0408b4880cb2d2419e8ab3199a032c03288f919ca020408988a706d24b643a784290ec639840a3812919ad01ee155805480cb33940038c05177e2acc5a481e101020be4666883b00f61d2a02ac05505f201942bc871b012202540138b430133196492983d0812b0154032954101232acc5a4821f199901960c4805505f2001c6738ab718122d340408cd1156e0194065883b0f1a1d2c276807b8ff2491403cc4412ad501c66ee8e0524de20ea037c579277e1ba4080405599d62ad44188b4b01020152031c5051d3d01561b88096807315fc2a083d3251100c669f801a805f042c614813b1845009e522802f146200c451e801b004e290c01c8a4b076e022497983050dc500e61558031147a00e40178a31003652341db9247148900c60188039804e290c0178a3109b62912018c007146600c42a48a4b148a291c0038a330062327c51a85cd07da009c521868d005e09ec523871d1462550c95c882308ce13a401c8a490e4e4f74911832525e6006a01cc6390c6e28e474c8a408063291451d802f146200c40348a4a8063001c519802f14620f5c00d83ab20b5009e0188a45148e00e45258711004e28d42e6802f14622eac4138823105221a48be884f00c601a451d81710d520f241cd824f003601bc0bd9165056628e411e8a4904760152037ca47146a173410d82b280d31dac00d4063805e28c49408a3c8073291417c869d0c7e523c51e948d0f5e13044b58265279e19442854027804e292c52282f90d3a00bc518863f291e28f400d948d076e265c26080a700f1009e522802f14624a0451e802f14622eac412917910461efc26f827b0552327c51d817f101a31f40138e7f1cce1e643b5803501da1d72017ca47005e01a401c8063006e292c00d8a3d0772) (ReplayFast.packedGroup 6 0x5c00f8037006a009c023805515d5011e94082ab16e500d63908d2b0bd600aa00bc037016a015c00b804700461c841af8d2b08021f5401a87530556103c56a808914bd011e00b864900ae007c01b80b501061c9c394804700fa006c04c8ad5011a1c4c33e812f1782388452f876b02261294555808f1595026620787511052049465b9353175632c432e8bb0808f0cf403e4017806e014402b80b515a6103c3a787b70e9645f400b87f91cc210a49428cfc802f2b4c0238cb5024e005a046c67b003e020c3948e5d004a2b545518a5f0792006c08984df1a222aaa03ec03910d6002202bc037004e03240288b71091e007c13980b516aa015c0118721011a10049ac858f0f9a16f403e917d0fda0aac10b874916e64a049c9408d867a0d1c3998b3480af01445b88b55003e00dc05a80830e522dcc59a8d190f4a20ac9a98bab00ad01460288037016a02349dd88290ea2103c55e854d15464eec41187f922fa209c43484b506ca1c6471a928508523984561863729e212b2046c0510cae00dc04680991a021ccc435804706fa2cd204cc08d004e00dc0648051016a50c48238823105245f43a880e5047238d45aa408d804e014438c8037016a0cf45aa808d28622f24411917d0ff238d468c9285047a2cd421480b31cc22d7a046c65700a2340401b8b550ba2009c064801f0e3202d41b8836f10de3984964854908522d945b984d91ca9015e5b2865d15d501460468579006e173432b82f9016a10d493093dd0c66214c42484b500461d4c8be802708de4694280824f01461e445738ea32a560f2402b800700a1023605a80370b9a15e438c865705f210d49308853109212d43a987ff0a56009c064850101460234437845d08820d2c20e408d804e00dc17c80a880f3327c01b406f867a0272034c0830e4e0f24020916b0012344c0de81bf051601a436f85670baa259c2a59371001a173c5de822e80d31c9c91785e312be3eda024d047027e025a01bc08d0132006c0248069006e0f2403c80d300de1164063406f809207f403a83c500de009441a8009245e320203cc04905f21c944ea94a7099e1a7c052849a80df02d406c84df01b6009c58a861700dd00de02480b101a6020c01b83d7294e031c0678079068902c6024806905f202c406380bf07aa019c9da845c816302ec06d80b103f9036e0408a87294207f206cca8501022c4a069ca8901022c5a063ca4f01022b6a05dc04903fa137c0588081063a12c453d8a8129321ca453c40b18ed62c2a034c33d06b20d6caab94a716222c5c56d8b1500d217e41e48b0a811b026402480b1011a0f5c1e483d5003602ec0638359162e2b6c0348b0a818f0124393804100360f54766840306ce031c00484cd091a0cc48fe80c0818f010400d8229046248bc0e084691d9502ee020801b01760d6c06386070af2315c5ca94a11625031e00d84cd0bca0a04062d1fd091902ee5cb8c3f00d23162046c08d013202c4024804101760314a538049080e06f420486f100823b342fc8ed7095e4c34399832b1db10316767801b018a3a4c089817d03022c4c67a8026818b006c198806d066502ee0248b95149e2b6c38e813b172e1c9c2fc802521ee0cf400481bd095a4e94a7e8b90811b012404c82f900ce001c0ba80bf00823a1c3628ed102a602fc74381ed011a3b4c97d93b4816b07a40f28026816302d40588a8303c22c4205ac04907ae0f241ea801b18a231545c980b518a615e41ad861700823b6c2668ede816b30f400d804900822c441ac81131d9a09041b392f718760b3476540b1809202c4710804101060b7a058cc511506314c44d8c468133001c0588be1000e042c38b857914ca0be45ef809917b902c60038a65009201040018af106ce02040488ecc809302d4011804914fe172c0208027113a15c4445856a80930be401480b5000e008c05882ab0176012406985a70e3e031c00d8041161a0d4c04083431da21d9c0628152818f031c35d83511111034e38f8a891896118c58b4049817602c41558023016a0be40ba92811512312c02480c7a63e542c3ea80a30ffe49aa05dc023016a1c7c541949b06862c4205bc03900823d743418f4b1a2502c605a80b10046314c1b08a830af24f6462340b1816202d401188c906c62c32058c02300822c540588a86816b008c6288721150a31240658343162502c61b884f481532ccc28080a3014f1174a1a8b2e80bb0be401c91fd013e0174050c46d1009027e01b8e8c80bb47f400d803902f247f400d85e50ee60e1424e4039808201740a2805d091a19bc33a857d0afe0be401c8db50a520e1c22e403980ba123433786750be615f401c802308120f249a381bf0a52041416a82528073017401381e707ee1234316866f0cea17cc2be857f05f215c40d185290c4e06cc1508387073e02fc1f084710072076c2dd8ae680bb47f404f801b02f201743068484813f068c33786750afa14a41c3801505f211b401480070b82094c11f803f0b6246dc38882f9002a019c00d866f0afa15c4294809f0b8a0af42f382d510aa0f243eb8023031250ea04fc0670c5a110c22993f31f6e0f8202ec01505f215fc8008541013e0174150409f84ce098c07340958abe0b94746407b85524ed2028c027003e2c0457880510295011e0238365069e2cd203cc06d009e0e0436e407795a6)))) (q (q (ReplayFast.packedGroup 6 0x80c689825300be01a40bc802a800300440038203002a042c01480330d9615c4036833d000a006c2dc820b03f600bc02181f70b66108c3f28749007a000401180171f6e0cbc21c8d6c800348fc00e81e7000100f6002820303ee010406084230fb61f9c2088539000e07cc2e585c70b9201848db8d770c2610e483a403380da001402082030d4a22f417b801a802b004400280410036014412182d88023015c0368011000a00f400d401180ae01b400887a90815004602b801b00da001402082030182090c01980430b660a8400880150b26100c1e4811d05720a32021c0050082080c021401584060a84127805700da001400d81fb04160104060824303ee083421387df226a1f943a4823500260e7c19e8007004601bc1e7825b004200dc3e68015056101be011806d000a006c10181fb006607dc014833d000e01bc0ba818f032a054c1b8836908ba021c339851906764ed415c81c680df0f8435684ff0b6a520c2c2801c80af006c02b80ab000a010410180510d4a090c1384057800a080c087405586a6008a028c0050406043c0558d9a8067001402b402f800a0c24019401980ea0da200ac0c9019a02b2002c0410406005400d802f000a01b40558c81060e1a8a002c02f009e006c0038019002a0b2c020820300aa082c037810900e216e40148051000a3c6c13680f11d9e418482880df0aa6085415d901880a3014400d407181f6102c1f9406f84061faa02ac01b002a01041018c81061222f200cc01b005e005400c80ab0a8e0146020820300a20c24042405180820b2200cc01b005e005400c80fb00da0e3c02a80508033006c017801504061fac0048db3003236fa02ac0410f91014602082030fdd00be00a8203003601bc24e401580e2005487081a50909005e1aa836e802b01c400a8329002e01dc0208071002a005c19892dd064e006c17c8203020e532c004832106ce10e41d28902802f01c417c8203002a01b40b78327000e0104014801702ea06646a08d0919d2021428786b50fc203cc40f805109c9005e00a832700e201b4003801b0082080c20a8331020e0f940428367002e00bc30b8c20802b01c40208015066201c417c8203014201bc02a407793ca0822038c48d00e202ac03b8093082d01de24680710156180c020807517820e242fe80192526383203ac327001101c6246806f8082080c1298d1300d3150c01c920880bf0104101823e80af177c849405591fe1212023c03b084e3582015c007274500861fc939f03b9005e01b80170056173405a80210102072c18880568043011c17c845d088200dc00b801f00a202d402a927700be00841508f11006a01a2010c0370b9a093c15987a5105600848cc4047806e005c38e8047109245942b8856b00d30104445405f800e29aa010c2f9276a3914237802100ee0a641b3851e808f02d401b80170b9a00ac17c804700ae11742209277067a1c748be82b3049e017c8b2884d0f1e09241018277054229aa02fc037002e17348be82b3056e034401582f90aee15c40038041005215ac6d685951da216249d2825500fe418c817801b08260b3a02bc8d9081d011e015801f002e014401b8219008e01542b581ca80ab005c38e82f9006e007c10d821908ba110402b836700aa2a7a02bc0170e3a0be401b8051043211742208abf00ab03542b5834a808f086c17c845d08821c74040823d22ca214c3ff85e9157e0d9c54f402b803e00dc00b85cd0e3a014417c80b5004e0324015885310921d4c3ff917d0a0203944418e81014608f40238367014d011e22e8b5708820d2a015c017004e00dc06485cd00a20be401587a50ea61ffc28080a3008e117494b8b56808f005c38e8027006e02d401587a50ea614048b280c901ca08f405187ff0f421edc19e801f05f20d9c023934f014d011e00b8027006e1c748b28571016a007c1b3802b0f4a1d4c28080c901ca028c3ff8017004e0be403a801f08ba1104922886505f21174393843f0aca2d44324856f070e14ba015c017004e00dc38e91650ae217343108882803f005c01b80b50046007c19e94bb0faa1f343e9875322fa213c015809b004d00ae00d801f0056086400480ab05f200a401a947f008233a401b8017007e109c3ed8411010a08740fa800700a203cc2d2805e806b02ac062402b806e008c05a8017003e0cf4a5d87cd22fa38d42e688831a562274258856b274a0fbc11584ab1575007e011801f004e0d7c01580351fd634ac43584c0806b00dc00b8023003e009c20687d3109e0d7c04b871d047a4592015c0170046007c013835f012e02d4011840d0faa20ac1af942b027e02da00fc037002e173405a80c9003e0074a5d8097047a1f348be8318803f03242e680af047208ec06b401780a200d40158b71002e0cf400d8341166a00e44e94017803600ac00f803500a22dc40418b730e4e005c01b8047012e04b457583c5007201a44e991c31a3648e2023c02716be0d9c59a821b025619042c885d116a900ae01a8017003e014401b80b5008e2b4c0158ac30106024456a904700de0d9c52f801b15460f5446187bb033e20ac1cc8aca808f00d400f8037016a020402380830122025c1b38098808f106c00b8d0100a234140948037010202d40a687650ea2103a01ac01700a202d40118721006a2b4c5b88d051a02202403840358046) (ReplayFast.packedGroup 5 0x1f8440884bd00220c9c00f807d072e1502008c0ab14b9002e01480610066015c028800b0091003600680112aae003400c801103da01ac710801307aa019c06182a706de4004004832d0a1a1a1c29b81628023010400c8011001a1c9c00a86831e960704031401593a61c9c03694e703820ad400440118022006468991c5002a10fa008c0190026006c00681c10246002407e84a70022400421f850d086d0046009812301fa0024253836f065e03a4198806d117a014c00884031b4a5524046828c803301040048019001a529c246801d0bf2101c20482d126ea06f437888bf0b9e0cdc37e9370803b006400683c9117e257caa3843e80330064022806b001a00741eb80670056523c34f807b08b900ae035800d003a0f5c8cf81bd00ce020c00c807900e20dbc01b86dc803b0104006843f003a0d9c02d401d8032010421f8009091a4dd42a586c68033002400c8041087e1a1c2b68895017a02e41e08436803301ac0068419054e100c15083c9080a0104004804d087e1a1c8799549112a023c037816b03aa0b5c25b400d80360064006804500aa024a006c02d001a0064341801326e2003400c80090d0e004c01686830906470c2ae81f0803300b4006806d2422004c0208009087e04e400ac0fd01150036246802d001a22fc2a580410c5a002400d8627087e1a1c03580231eaa55241a9807f0132019a006c02d00d6010421f848d001a019c0ff856d00110036016848d0032010421f806b0516189c317862d0ce219dc0229371001200342b69549058e14a400a8387088606741f04019803600b4035862b00c200ec21387db221a1234316802b003a006402c401d84e602fc148845707c200bca49801c805700b41fe81ff001201042b6843e8023004403b805f018200ac01985ef063d016e8798008805b016c035802904e601cc3568371012e0104021904b008a14b478c802d207e112c8db87e10b12207c80b828b207a1dec82484bf227501ce035801b06e2010c04d8f4b008201ac1bc843f001201cc04c8067024240f410082610285026602180450131026e02180450136519c04c822c8137010c022881701330a2c2e183b103ad024e4398096803f0aa400f40018002084201bc119006d024600085d8811f0b0401b408d855a00da043c001026d0216000815880ff197c01b407d898a00da03bc0011f5101c612f803680df0aec01b406980020932030c0011f39017e0008fa480af00047a2405180023e5a024c0011d41010e0008f98807b0004187403380023eb2017c0011f2500ae0008f9e803b00047d040158dbe00da008c0011f4500160248f5c80030be400080050082)) (q (ReplayFast.packedGroup 4 0x2c02005c05700c200ec5dd8089022900160058005001a0044a5380391d190046246800b001a0174198848d0016006c00691fd02f10016020800d000a47f4002801b002200340058039002a004c005806b124223aa002c06b0022019c00d800d00160064022848d00720154284809f1d1a0014823855f09161dec4b588fc80330044006800b007200c400ac5431165004600a800d23fa004200ac011091a003400580391f22025428440118036002c02a804280170104008800d015601ac00a8025112e19cc2be8e210792100c01a805f0016004c45b844901f20a3409180510782139c07e9185010d00560068035001a02ac00d8019002a1a6c2bd80530065006600883c9002a00342f2877308060f54009806b015605bc024805f00c221dc3ed8803051a0dbc09180fd1d3202142b09184802b006c00680ab0fd600441e4800d015601ac005c489084a002a008c041001a02ac035801123fa005403383710cae15f42bf817300c200cc048803f072a083a00ac00d002247f4055806b002a030c236829509e2195c0b9802900c200cc2a0800107290056008801b073e00348fe810901560cf403583710cae008c01480610066008401f87d10f6200f42f8800110bd0046006803506e2003432b801b015601ac0b7805f00ae01240058047027e) (q (ReplayFast.packedGroup 3 0x52ec3e8878f009e00a4034803f0001001603b801b000e00c4021804f005201040248017000a011403680018002011a002c0070082012400d803100860dc400280750d4a01dc01b8579009e008c02b83c7027e03b4316800b0021005e0038245006a02040194005800a005a023c00500c901160028106801f0014007403f800a012a01ec00501d500ee00282d8807300144024037800a042a001c005000500d600288e0806700143264031800a05b2017c005108900b600292ba8057001460a4025800a43c2010c005223d007e0028afa803b00145374019800a2c1200ac00514e5004e0028a6a80230014583400d800a) (ReplayFast.packedGroup 2 0x280070006007401380b50002005425a884b0025000e003800500360104000802f00720dbc0018081001a00642bc800f0056007c73080cb04a1000e02480250076012412a802100110006000800306ce00e2002c007006d0006000802d004a1232000c007003600c40218005015615c401b8023007a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32275 : (runProg 6 (evenMask 217) (s32275,get4 s32275 0) p32275).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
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
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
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
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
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
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h24 h76 h88 h90 h100 h102 h104 h106 h108 h110
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u20 Z970 20)
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32275 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3688,(R Z7333 u98 98),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4676,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1631 u24 24),(R Z5360 u120 120),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2946 113),(R (R Z6393 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u20 Z158 20),Z3880,(R (R Z7555 u24 24) u88 88),(R u20 Z158 20)⟩,⟨Z1093,(R Z4807 u72 72),Z1093,Z1093⟩,⟨Z2135,(R (R Z5560 u90 90) u103 103),Z2135,Z2135⟩,⟨(R Z3120 u108 108),Z6712,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4114 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1302,(R (R Z4948 u76 76) u112 112),Z1302,Z1302⟩,⟨(R u49 Z2511 49),(R (R Z5857 u112 112) u120 120),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3257 127),Z6881,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z690,(R Z4402 u90 90),Z690,Z690⟩,⟨Z1471,(R Z5080 u103 103),Z1471,Z1471⟩,⟨(R (R Z2695 u84 84) u120 120),Z6176,(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩,⟨Z3491,Z7127,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3756,(R (R (R Z7407 u24 24) u88 88) u110 110),(R u65 Z29 65)⟩,⟨Z943,(R (R Z4712 u112 112) u120 120),Z943,Z943⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z5413 u112 112),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R Z2990 u42 42),Z6438,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z3994 u72 72) u90 90),(R Z7583 u108 108),(R u65 Z239 65)⟩,⟨(R Z1125 u88 88),(R (R Z4834 u72 72) u112 112),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2229,(R (R Z5583 u90 90) u112 112),Z2229,Z2229⟩,⟨(R u127 Z3162 127),(R (R Z6750 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u106 Z503 106),Z4168,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1363,(R (R Z4973 u76 76) u90 90),Z1363,Z1363⟩,⟨(R u113 Z2535 113),Z5972,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3274 63),(R (R Z6951 u24 24) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z721 u110 110),Z4446,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1501,(R (R Z5107 u90 90) u103 103),Z1501,Z1501⟩,⟨Z2750,Z6236,Z2750,Z2750⟩,⟨Z3539,(R (R Z7207 u24 24) u88 88),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3816,(R (R Z7503 u24 24) u88 88),(R u65 Z62 65)⟩,⟨(R u20 Z985 20),(R (R Z4745 u72 72) u76 76),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1871,(R Z5456 u103 103),Z1871,Z1871⟩,⟨(R u63 Z3037 63),(R Z6516 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4034 u72 72) u112 112),(R Z7726 u108 108),(R Z294 u72 72)⟩,⟨(R Z1176 u88 88),(R (R Z4890 u72 72) u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2300,(R (R Z5683 u103 103) u112 112),Z2300,Z2300⟩,⟨Z3200,Z6776,Z3200,Z3200⟩⟩,⟨⟨Z581,(R Z4282 u103 103),Z581,Z581⟩,⟨(R u20 Z1396 20),(R Z5001 u76 76),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u113 Z2568 113),Z6042,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3359,Z7036,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z746 79),Z4510,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1517,(R Z5145 u120 120),Z1517,Z1517⟩,⟨(R u102 Z2799 102),(R Z6312 u98 98),(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3591,Z7235,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z113,Z3854,(R (R Z7521 u24 24) u88 88),Z113⟩,⟨Z1057,(R Z4766 u72 72),Z1057,Z1057⟩,⟨(R Z1999 u40 40),(R (R Z5517 u90 90) u112 112),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z3091,Z6600,Z3091,Z3091⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4070 u76 76),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1285 u90 90),(R Z4910 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R (R Z2370 u38 38) u42 42),Z5745,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u63 Z3232 63),Z6806,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4346,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u20 Z1412 20),(R Z5046 u76 76),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u113 Z2623 113),Z6104,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3433,(R (R (R Z7085 u24 24) u88 88) u98 98),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z763 15),Z4550,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1549 u90 90),Z5325,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R Z2881 u24 24),(R (R Z6360 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3637,Z7290,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3706,(R Z7343 u98 98),(R u1 Z12 1)⟩,⟨(R u20 Z877 20),Z4686,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1654 u88 88),Z5371,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2955 113),(R (R Z6400 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3884,(R (R (R Z7560 u24 24) u88 88) u108 108),(R u1 Z195 1)⟩,⟨(R Z1102 u24 24),(R Z4812 u72 72),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R Z5565 u90 90) u103 103),(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨Z3124,Z6719,Z3124,Z3124⟩⟩,⟨⟨Z459,Z4126,Z459,Z459⟩,⟨Z1306,(R (R Z4952 u76 76) u90 90),Z1306,Z1306⟩,⟨(R u49 Z2522 49),(R (R Z5863 u112 112) u120 120),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3261 127),Z6889,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z694,(R (R Z4408 u90 90) u112 112),Z694,Z694⟩,⟨Z1480,(R Z5085 u120 120),Z1480,Z1480⟩,⟨(R u49 Z2707 49),Z6184,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3498,(R Z7178 u98 98),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3761,Z7431,(R u65 Z34 65)⟩,⟨(R Z964 u84 84),(R Z4720 u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1765,Z5417,Z1765,Z1765⟩,⟨(R u106 Z2997 106),Z6448,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z261,(R Z4002 u72 72),(R Z7633 u98 98),Z261⟩,⟨Z1129,(R (R Z4845 u72 72) u112 112),Z1129,Z1129⟩,⟨(R Z2238 u108 108),(R Z5605 u120 120),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3166 127),(R Z6754 u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4175 u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1370,(R (R Z4977 u76 76) u90 90),Z1370,Z1370⟩,⟨(R u113 Z2540 113),Z5982,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R (R Z3316 u112 112) u120 120),(R (R Z6956 u24 24) u88 88),(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4458 u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1505,(R (R Z5112 u90 90) u120 120),Z1505,Z1505⟩,⟨Z2766,Z6252,Z2766,Z2766⟩,⟨Z3553,(R (R Z7212 u24 24) u88 88),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3826,(R (R (R Z7508 u24 24) u88 88) u110 110),(R u65 Z67 65)⟩,⟨(R (R u20 Z992 20) u24 24),(R (R Z4749 u72 72) u76 76),(R (R u20 Z992 20) u24 24),(R (R u20 Z992 20) u24 24)⟩,⟨(R Z1894 u38 38),(R (R Z5485 u103 103) u120 120),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z3050 127),Z6532,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4042 u72 72),(R Z7766 u98 98),(R u15 Z308 15)⟩,⟨Z1181,(R (R Z4894 u72 72) u112 112),Z1181,Z1181⟩,⟨Z2319,(R Z5726 u103 103),Z2319,Z2319⟩,⟨Z3210,Z6781,Z3210,Z3210⟩⟩,⟨⟨Z587,Z4294,Z587,Z587⟩,⟨Z1400,(R (R Z5008 u76 76) u112 112),Z1400,Z1400⟩,⟨(R u113 Z2574 113),Z6050,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3380,Z7042,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z750 79),(R Z4524 u103 103),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1528,(R Z5183 u112 112),Z1528,Z1528⟩,⟨(R u63 Z2811 63),(R Z6332 u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3596,(R Z7243 u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3860,(R (R (R Z7528 u24 24) u88 88) u98 98),(R u65 Z118 65)⟩,⟨Z1070,(R Z4788 u72 72),Z1070,Z1070⟩,⟨Z2099,(R Z5521 u90 90),Z2099,Z2099⟩,⟨Z3095,Z6624,Z3095,Z3095⟩⟩,⟨⟨Z406,(R Z4077 u76 76),Z406,Z406⟩,⟨Z1290,(R (R Z4917 u76 76) u112 112),Z1290,Z1290⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5749 u112 112),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3241 63),(R Z6819 u98 98),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4356 u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5050 u76 76),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u113 Z2634 113),(R (R Z6116 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3451,(R (R (R Z7091 u24 24) u88 88) u110 110),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z767 15),(R Z4630 u103 103),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5332 u90 90) u103 103),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6370 u24 24) u88 88),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3644,(R (R Z7307 u24 24) u88 88),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3729,Z7395,(R u65 Z21 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4694 u112 112),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5404 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2965,Z6408,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z211 1),(R Z3943 u103 103),(R (R Z7564 u24 24) u88 88),(R u1 Z211 1)⟩,⟨Z1110,(R (R (R Z4818 u72 72) u90 90) u103 103),Z1110,Z1110⟩,⟨Z2191,(R Z5575 u90 90),Z2191,Z2191⟩,⟨(R u63 Z3136 63),Z6732,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z470,(R Z4136 u90 90),Z470,Z470⟩,⟨Z1310,(R (R Z4962 u76 76) u112 112),Z1310,Z1310⟩,⟨(R u113 Z2527 113),(R (R Z5869 u112 112) u120 120),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3266 63),(R (R Z6918 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z705,(R (R Z4412 u90 90) u120 120),Z705,Z705⟩,⟨Z1491,Z5096,Z1491,Z1491⟩,⟨(R u113 Z2731 113),(R Z6196 u98 98),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3512,Z7186,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3765,(R (R Z7493 u24 24) u88 88),(R u1 Z38 1)⟩,⟨Z969,(R (R Z4733 u72 72) u76 76),Z969,Z969⟩,⟨(R u100 Z1799 100),(R Z5426 u90 90),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u106 Z3008 106),Z6472,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4007 u72 72),Z7641,(R Z272 u38 38)⟩,⟨(R Z1150 u24 24),(R Z4854 u72 72),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2249,(R Z5644 u120 120),Z2249,Z2249⟩,⟨Z3185,Z6761,Z3185,Z3185⟩⟩,⟨⟨(R u79 Z555 79),Z4186,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1381,(R Z4986 u76 76),Z1381,Z1381⟩,⟨(R u49 Z2544 49),Z6000,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3321,Z6971,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z732 15),(R Z4482 u103 103),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1509,(R Z5124 u120 120),Z1509,Z1509⟩,⟨(R Z2776 u38 38),(R Z6276 u108 108),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3566,Z7216,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3830,(R (R (R Z7512 u24 24) u88 88) u98 98),(R u1 Z89 1)⟩,⟨Z1025,(R (R Z4754 u72 72) u90 90),Z1025,Z1025⟩,⟨(R u102 Z1907 102),(R (R Z5503 u112 112) u120 120),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u127 Z3061 127),(R (R Z6552 u98 98) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4050 u76 76),(R (R Z7843 u108 108) u110 110),(R u15 Z317 15)⟩,⟨Z1242,(R (R Z4900 u72 72) u112 112),Z1242,Z1242⟩,⟨(R Z2342 u110 110),(R Z5730 u103 103),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3218,(R (R (R Z6796 u24 24) u88 88) u98 98),Z3218,Z3218⟩⟩,⟨⟨Z618,(R Z4300 u112 112),Z618,Z618⟩,⟨Z1404,(R (R Z5030 u76 76) u103 103),Z1404,Z1404⟩,⟨(R u49 Z2595 49),Z6072,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3395,(R (R Z7054 u24 24) u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z754 79),(R Z4538 u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1535,(R (R Z5187 u112 112) u120 120),Z1535,Z1535⟩,⟨(R u63 Z2826 63),(R (R Z6350 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3616,(R (R Z7252 u98 98) u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3868,(R (R Z7536 u24 24) u88 88),(R u65 Z129 65)⟩,⟨Z1075,(R (R Z4796 u72 72) u120 120),Z1075,Z1075⟩,⟨(R Z2108 u42 42),(R Z5531 u90 90),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3101,Z6668,Z3101,Z3101⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4092 u76 76) u103 103),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1294,(R Z4937 u76 76),Z1294,Z1294⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5824 u103 103) u112 112),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3249 127),Z6828,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4366,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5054 u76 76) u120 120),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2647,Z6126,Z2647,Z2647⟩,⟨Z3456,Z7095,Z3456,Z3456⟩⟩,⟨⟨Z811,(R (R Z4637 u103 103) u120 120),Z811,Z811⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5337 u90 90) u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2921 49),(R (R (R Z6382 u24 24) u88 88) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3663,(R (R Z7312 u24 24) u88 88),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3738,(R (R Z7400 u24 24) u88 88),(R u65 Z25 65)⟩,⟨Z917,Z4704,Z917,Z917⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5408 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2983,Z6420,Z2983,Z2983⟩⟩,⟨⟨(R u65 Z232 65),(R Z3986 u72 72),(R Z7573 u108 108),(R u65 Z232 65)⟩,⟨Z1121,(R (R (R Z4823 u72 72) u90 90) u120 120),Z1121,Z1121⟩,⟨Z2199,(R Z5579 u90 90),Z2199,Z2199⟩,⟨(R u127 Z3151 127),Z6737,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z483 u42 42),Z4146,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1344,(R (R Z4966 u76 76) u90 90),Z1344,Z1344⟩,⟨(R u113 Z2531 113),Z5956,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3270 63),(R (R Z6947 u24 24) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z714,(R Z4416 u90 90),Z714,Z714⟩,⟨Z1496,Z5101,Z1496,Z1496⟩,⟨(R u113 Z2739 113),(R Z6216 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3524,(R (R Z7203 u24 24) u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3774,(R (R Z7499 u24 24) u88 88),(R u1 Z42 1)⟩,⟨(R u20 Z978 20),(R (R Z4738 u72 72) u76 76),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z5430 u90 90),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u63 Z3025 63),(R Z6496 u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u102 Z283 102),(R Z4026 u72 72),Z7685,(R u102 Z283 102)⟩,⟨Z1167,(R Z4858 u72 72),Z1167,Z1167⟩,⟨(R (R Z2264 u36 36) u42 42),Z5652,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3196,Z6767,Z3196,Z3196⟩⟩,⟨⟨Z567,(R Z4260 u90 90),Z567,Z567⟩,⟨Z1392,(R Z4990 u76 76),Z1392,Z1392⟩,⟨(R u49 Z2548 49),Z6024,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3326,Z6990,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z741 15),(R Z4500 u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1513,Z5136,Z1513,Z1513⟩,⟨(R u102 Z2787 102),(R (R Z6294 u24 24) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3577,Z7227,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3842,(R (R (R Z7517 u24 24) u88 88) u108 108),(R u1 Z101 1)⟩,⟨Z1048,(R Z4762 u72 72),Z1048,Z1048⟩,⟨(R u102 Z1960 102),Z5508,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z3079,(R Z6568 u98 98),Z3079,Z3079⟩⟩,⟨⟨(R u79 Z343 79),(R Z4064 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1274,(R Z4905 u76 76),Z1274,Z1274⟩,⟨Z2351,(R Z5740 u120 120),Z2351,Z2351⟩,⟨(R Z3226 u110 110),(R (R (R Z6802 u24 24) u88 88) u110 110),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u15 Z630 15),Z4318,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u20 Z1408 20),(R (R Z5035 u76 76) u103 103),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u49 Z2609 49),(R Z6088 u110 110),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3415,(R (R Z7068 u24 24) u88 88),Z3415,Z3415⟩⟩,⟨⟨(R u15 Z759 15),(R Z4544 u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1542,Z5192,Z1542,Z1542⟩,⟨(R (R Z2855 u103 103) u120 120),(R (R Z6355 u24 24) u88 88),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,⟨Z3620,(R (R Z7283 u108 108) u110 110),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3876,(R (R Z7544 u24 24) u88 88),(R u20 Z149 20)⟩,⟨Z1083,(R Z4800 u72 72),Z1083,Z1083⟩,⟨(R u106 Z2115 106),(R (R Z5538 u90 90) u112 112),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3112,(R Z6684 u108 108),Z3112,Z3112⟩⟩,⟨⟨(R u65 Z437 65),(R Z4104 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1298,(R Z4941 u76 76),Z1298,Z1298⟩,⟨Z2477,(R (R Z5833 u103 103) u112 112),Z2477,Z2477⟩,⟨(R u127 Z3253 127),Z6836,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z680,(R (R Z4390 u90 90) u103 103),Z680,Z680⟩,⟨Z1465,(R Z5074 u90 90),Z1465,Z1465⟩,⟨(R u20 Z2665 20),Z6162,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3463,(R Z7114 u110 110),Z3463,Z3463⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4642 u103 103),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1627 u24 24),Z5346,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2932 49),(R (R Z6389 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3680,(R (R Z7317 u24 24) u88 88),Z3680,Z3680⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3697,(R Z7338 u108 108),(R u1 Z5 1)⟩,⟨Z864,(R Z4678 u112 112),Z864,Z864⟩,⟨Z1644,Z5367,Z1644,Z1644⟩,⟨(R u113 Z2947 113),(R (R Z6394 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z163 u36 36),Z3881,(R (R (R (R Z7557 u24 24) u88 88) u108 108) u110 110),(R Z163 u36 36)⟩,⟨Z1094,(R (R Z4809 u72 72) u112 112),Z1094,Z1094⟩,⟨(R u106 Z2172 106),(R (R Z5561 u90 90) u103 103),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z3121 u108 108),Z6714,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4116 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1303,(R (R Z4949 u76 76) u120 120),Z1303,Z1303⟩,⟨(R u49 Z2514 49),(R Z5859 u112 112),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3258 127),Z6882,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z691,(R Z4404 u90 90),Z691,Z691⟩,⟨Z1473,Z5082,Z1473,Z1473⟩,⟨Z2700,(R (R Z6177 u24 24) u88 88),Z2700,Z2700⟩,⟨Z3493,(R (R Z7174 u24 24) u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3758,(R (R Z7408 u24 24) u88 88),(R u65 Z30 65)⟩,⟨Z960,(R Z4714 u112 112),Z960,Z960⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5414 u112 112),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2991 u42 42),Z6442,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z247,(R (R Z3995 u72 72) u90 90),Z7587,Z247⟩,⟨(R Z1126 u88 88),(R (R Z4835 u72 72) u120 120),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2230,(R (R Z5584 u90 90) u120 120),Z2230,Z2230⟩,⟨(R u127 Z3163 127),Z6751,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4170,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1364,(R (R Z4974 u76 76) u90 90),Z1364,Z1364⟩,⟨(R u113 Z2536 113),(R (R Z5974 u24 24) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3291 127),(R (R Z6953 u24 24) u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z722 u110 110),Z4450,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1502,(R Z5109 u90 90),Z1502,Z1502⟩,⟨Z2753,(R (R Z6238 u24 24) u88 88),Z2753,Z2753⟩,⟨Z3540,(R (R Z7209 u24 24) u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3817,(R (R Z7504 u24 24) u88 88),(R u65 Z63 65)⟩,⟨(R u20 Z986 20),(R (R Z4746 u72 72) u76 76),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1885,Z5462,Z1885,Z1885⟩,⟨Z3042,(R Z6520 u110 110),Z3042,Z3042⟩⟩,⟨⟨Z300,(R (R Z4036 u72 72) u112 112),(R Z7728 u110 110),Z300⟩,⟨(R Z1177 u88 88),(R (R Z4891 u72 72) u120 120),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2303,Z5697,Z2303,Z2303⟩,⟨Z3201,Z6777,Z3201,Z3201⟩⟩,⟨⟨Z584,(R Z4284 u103 103),Z584,Z584⟩,⟨Z1397,(R (R Z5004 u76 76) u103 103),Z1397,Z1397⟩,⟨(R u113 Z2569 113),Z6044,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3372,Z7037,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z747 79),(R Z4521 u103 103),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1518,Z5146,Z1518,Z1518⟩,⟨(R Z2801 u120 120),Z6316,(R Z2801 u120 120),(R Z2801 u120 120)⟩,⟨Z3593,Z7236,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3856,(R (R (R Z7522 u24 24) u88 88) u98 98),(R u65 Z115 65)⟩,⟨Z1058,(R Z4767 u72 72),Z1058,Z1058⟩,⟨(R Z2001 u40 40),(R (R Z5518 u90 90) u120 120),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3092,Z6608,Z3092,Z3092⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4072 u76 76),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1286 u90 90),(R (R Z4913 u76 76) u103 103),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R (R Z2373 u38 38) u42 42),Z5746,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u63 Z3233 63),Z6807,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4348,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1413,(R (R Z5047 u76 76) u112 112),Z1413,Z1413⟩,⟨(R u113 Z2624 113),Z6108,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3434,(R (R Z7087 u24 24) u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z764 15),Z4552,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1551 u90 90),(R Z5327 u90 90),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R (R Z6362 u24 24) u88 88) u98 98),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3639,Z7291,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3719,(R Z7349 u110 110),(R u1 Z18 1)⟩,⟨(R u20 Z878 20),Z4688,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1655,Z5372,Z1655,Z1655⟩,⟨(R u113 Z2956 113),Z6402,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3885,(R (R (R Z7561 u24 24) u88 88) u110 110),(R u1 Z200 1)⟩,⟨Z1107,(R (R Z4813 u72 72) u90 90),Z1107,Z1107⟩,⟨(R (R u106 (R Z2187 u98 98) 106) u110 110),(R Z5572 u90 90),(R (R u106 (R Z2187 u98 98) 106) u110 110),(R (R u106 (R Z2187 u98 98) 106) u110 110)⟩,⟨(R u63 Z3125 63),(R Z6721 u98 98),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z460,Z4128,Z460,Z460⟩,⟨Z1307,(R Z4954 u76 76),Z1307,Z1307⟩,⟨(R u49 Z2524 49),(R Z5864 u112 112),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3263 127),(R (R Z6903 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z695,(R (R Z4409 u90 90) u120 120),Z695,Z695⟩,⟨Z1481,Z5086,Z1481,Z1481⟩,⟨(R u49 Z2718 49),Z6186,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3508,(R Z7183 u108 108),Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z35,Z3762,(R (R Z7489 u24 24) u88 88),Z35⟩,⟨(R Z965 u84 84),(R Z4726 u120 120),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z1786 u36 36),(R Z5420 u90 90),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z3002,Z6452,Z3002,Z3002⟩⟩,⟨⟨(R Z269 u38 38),(R Z4004 u72 72),(R Z7638 u108 108),(R Z269 u38 38)⟩,⟨Z1141,(R (R Z4846 u72 72) u120 120),Z1141,Z1141⟩,⟨(R Z2240 u108 108),Z5606,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3175,Z6758,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z531 15),(R Z4176 u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1371,(R (R Z4978 u76 76) u90 90),Z1371,Z1371⟩,⟨Z2541,Z5984,Z2541,Z2541⟩,⟨Z3317,(R (R Z6957 u24 24) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z728 15),Z4464,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1506,(R Z5113 u90 90),Z1506,Z1506⟩,⟨Z2768,(R Z6256 u98 98),Z2768,Z2768⟩,⟨Z3560,(R (R Z7213 u24 24) u88 88),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3827,(R (R Z7509 u24 24) u88 88),(R u65 Z69 65)⟩,⟨(R (R u20 Z995 20) u24 24),(R (R Z4750 u72 72) u76 76),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨(R Z1896 u38 38),(R Z5487 u103 103),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z3051 127),(R Z6536 u98 98),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4044 u72 72),(R Z7768 u98 98),(R u15 Z309 15)⟩,⟨Z1235,(R (R Z4895 u72 72) u120 120),Z1235,Z1235⟩,⟨Z2338,(R Z5727 u103 103),Z2338,Z2338⟩,⟨Z3212,(R (R Z6793 u24 24) u88 88),Z3212,Z3212⟩⟩,⟨⟨Z588,Z4296,Z588,Z588⟩,⟨Z1401,(R (R Z5009 u76 76) u120 120),Z1401,Z1401⟩,⟨(R u113 Z2576 113),Z6052,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3392,(R Z7048 u108 108),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z751 79),Z4530,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1529,(R Z5184 u120 120),Z1529,Z1529⟩,⟨(R u63 Z2814 63),(R Z6336 u110 110),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3613,(R Z7244 u110 110),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3861,(R (R (R Z7529 u24 24) u88 88) u98 98),(R u65 Z126 65)⟩,⟨Z1071,(R (R Z4791 u72 72) u103 103),Z1071,Z1071⟩,⟨(R Z2104 u42 42),(R (R Z5524 u90 90) u103 103),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3096,Z6628,Z3096,Z3096⟩⟩,⟨⟨(R u1 Z408 1),(R Z4078 u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1291,(R (R Z4918 u76 76) u120 120),Z1291,Z1291⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5750 u120 120),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3245 63),Z6821,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4358 u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5051 u76 76) u112 112) u120 120),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u113 Z2635 113),Z6118,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3452,(R (R Z7092 u24 24) u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z768 15),(R Z4632 u103 103),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5334 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2912,(R (R Z6372 u24 24) u88 88),Z2912,Z2912⟩,⟨Z3647,(R (R Z7308 u24 24) u88 88),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3732,Z7396,(R u65 Z22 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4696 u112 112),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5405 u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2972,(R Z6410 u98 98),Z2972,Z2972⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z3974 u72 72) u76 76),(R (R Z7565 u24 24) u88 88),(R u1 Z213 1)⟩,⟨Z1111,(R (R Z4820 u72 72) u90 90),Z1111,Z1111⟩,⟨Z2192,(R Z5576 u90 90),Z2192,Z2192⟩,⟨(R u63 Z3137 63),(R (R Z6734 u24 24) u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z471,Z4138,Z471,Z471⟩,⟨Z1311,(R (R Z4963 u76 76) u120 120),Z1311,Z1311⟩,⟨(R u113 Z2528 113),(R (R Z5870 u112 112) u120 120),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3267 63),(R Z6928 u110 110),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z708,(R Z4413 u90 90),Z708,Z708⟩,⟨Z1492,(R Z5098 u112 112),Z1492,Z1492⟩,⟨(R u113 Z2732 113),Z6200,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3517,(R (R Z7188 u24 24) u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3767,(R (R (R Z7496 u24 24) u88 88) u108 108),(R u1 Z39 1)⟩,⟨(R u20 Z972 20),(R (R Z4735 u72 72) u76 76),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u100 Z1800 100),(R (R Z5427 u90 90) u112 112),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z3013 u90 90),(R Z6474 u108 108),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R Z273 u38 38),(R Z4008 u72 72),Z7642,(R Z273 u38 38)⟩,⟨(R Z1151 u24 24),(R (R Z4855 u72 72) u112 112),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2252,(R Z5649 u112 112),Z2252,Z2252⟩,⟨Z3188,Z6762,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z556 79),Z4188,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1388,(R (R Z4987 u76 76) u112 112),Z1388,Z1388⟩,⟨(R u49 Z2545 49),Z6008,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3322,(R Z6978 u110 110),Z3322,Z3322⟩⟩,⟨⟨(R u15 Z734 15),(R Z4484 u103 103),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1510,Z5127,Z1510,Z1510⟩,⟨(R Z2777 u38 38),(R Z6280 u110 110),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3572,(R Z7222 u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3831,(R (R Z7513 u24 24) u88 88),(R u1 Z90 1)⟩,⟨Z1026,(R Z4755 u72 72),Z1026,Z1026⟩,⟨(R Z1923 u103 103),(R Z5504 u112 112),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u127 Z3062 127),(R (R Z6556 u98 98) u110 110),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4058 u76 76),Z7852,(R u15 Z318 15)⟩,⟨Z1248,(R (R Z4901 u72 72) u120 120),Z1248,Z1248⟩,⟨(R Z2343 u110 110),(R Z5731 u103 103),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3221,(R (R Z6798 u24 24) u88 88),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z619 15),(R Z4302 u120 120),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u20 Z1405 20),(R (R (R Z5032 u76 76) u103 103) u112 112),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u49 Z2597 49),Z6080,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3397,Z7056,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z755 79),(R Z4539 u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1536,(R Z5188 u112 112),Z1536,Z1536⟩,⟨Z2829,(R (R Z6352 u24 24) u88 88),Z2829,Z2829⟩,⟨Z3617,(R Z7254 u98 98),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3873,(R (R Z7537 u24 24) u88 88),(R u65 Z130 65)⟩,⟨Z1076,(R Z4797 u72 72),Z1076,Z1076⟩,⟨(R u106 Z2110 106),(R (R Z5534 u90 90) u103 103),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3106,Z6672,Z3106,Z3106⟩⟩,⟨⟨(R u1 Z424 1),(R Z4098 u76 76),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1295,(R (R Z4938 u76 76) u90 90),Z1295,Z1295⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5825 u103 103) u120 120),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3250 127),(R Z6829 u98 98),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z669,(R Z4370 u90 90),Z669,Z669⟩,⟨Z1447,(R (R Z5055 u76 76) u120 120),Z1447,Z1447⟩,⟨Z2652,(R Z6132 u98 98),Z2652,Z2652⟩,⟨Z3458,Z7096,Z3458,Z3458⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4638 u103 103) u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5338 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2926 49),(R (R (R Z6384 u24 24) u88 88) u108 108),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3666,(R (R Z7314 u24 24) u88 88),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3739,(R (R (R Z7401 u24 24) u88 88) u98 98),(R u65 Z26 65)⟩,⟨(R u20 Z922 20),Z4706,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5409 u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2986 u42 42),Z6428,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z233 65),(R Z3988 u72 72),Z7575,(R u65 Z233 65)⟩,⟨Z1122,(R (R Z4824 u72 72) u90 90),Z1122,Z1122⟩,⟨Z2205,(R Z5580 u90 90),Z2205,Z2205⟩,⟨(R u127 Z3152 127),Z6746,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z484 u42 42),Z4148,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1355,(R (R Z4967 u76 76) u90 90),Z1355,Z1355⟩,⟨(R u113 Z2532 113),Z5960,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3271 63),(R (R Z6948 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z718,(R Z4418 u90 90),Z718,Z718⟩,⟨Z1497,(R Z5102 u90 90),Z1497,Z1497⟩,⟨(R u113 Z2743 113),(R Z6220 u110 110),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3525,(R (R Z7204 u24 24) u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3794,(R (R Z7500 u24 24) u88 88),(R u1 Z43 1)⟩,⟨(R u20 Z979 20),(R (R Z4739 u72 72) u76 76),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5439 u112 112),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u63 Z3030 63),Z6500,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4028 u72 72),Z7686,(R u102 Z291 102)⟩,⟨Z1168,(R (R Z4877 u72 72) u103 103),Z1168,Z1168⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z5660 u120 120),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3197,Z6768,Z3197,Z3197⟩⟩,⟨⟨Z569,Z4262,Z569,Z569⟩,⟨Z1393,(R Z4991 u76 76),Z1393,Z1393⟩,⟨(R u49 Z2549 49),Z6028,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3327,(R Z7029 u108 108),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z742 79),(R Z4502 u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1514,Z5137,Z1514,Z1514⟩,⟨(R u102 Z2789 102),(R (R Z6296 u24 24) u88 88),(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3578,(R Z7228 u98 98),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3845,(R (R (R Z7518 u24 24) u88 88) u110 110),(R u1 Z102 1)⟩,⟨Z1051,(R Z4763 u72 72),Z1051,Z1051⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5510 u90 90),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z3085,Z6572,Z3085,Z3085⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4066 u76 76) u90 90),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1280,(R Z4906 u76 76),Z1280,Z1280⟩,⟨Z2352,Z5741,Z2352,Z2352⟩,⟨(R Z3227 u110 110),(R (R Z6803 u24 24) u88 88),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u15 Z631 15),Z4322,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u20 Z1409 20),(R Z5042 u76 76),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u49 Z2610 49),Z6094,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3417,(R (R Z7082 u24 24) u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z760 15),Z4545,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1546,(R Z5313 u90 90),Z1546,Z1546⟩,⟨Z2860,(R (R Z6356 u24 24) u88 88),Z2860,Z2860⟩,⟨Z3632,(R Z7285 u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z152,Z3877,(R (R Z7545 u24 24) u88 88),Z152⟩,⟨Z1084,(R Z4801 u72 72),Z1084,Z1084⟩,⟨(R u106 Z2116 106),(R (R Z5539 u90 90) u120 120),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3115,(R Z6688 u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4106 u76 76) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1299,(R (R Z4944 u76 76) u103 103),Z1299,Z1299⟩,⟨(R Z2478 u40 40),(R (R Z5834 u103 103) u112 112),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3254 127),(R Z6847 u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z682,(R Z4398 u90 90),Z682,Z682⟩,⟨Z1468,Z5075,Z1468,Z1468⟩,⟨(R Z2668 u36 36),Z6164,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3464,Z7115,Z3464,Z3464⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4644 u103 103),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1628 u24 24),(R Z5348 u112 112),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2935,(R (R Z6390 u24 24) u88 88),Z2935,Z2935⟩,⟨Z3682,(R (R Z7318 u24 24) u88 88),Z3682,Z3682⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3703,Z7340,(R u1 Z8 1)⟩,⟨(R u20 Z875 20),(R Z4680 u112 112),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1645,(R Z5369 u112 112),Z1645,Z1645⟩,⟨(R u113 Z2952 113),(R (R Z6396 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3882,(R (R (R Z7558 u24 24) u88 88) u108 108),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1095,(R (R Z4810 u72 72) u120 120),Z1095,Z1095⟩,⟨(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u110 110),(R (R (R Z5562 u90 90) u103 103) u112 112),(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u110 110),(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u110 110)⟩,⟨(R Z3122 u108 108),Z6715,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4118 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1304,(R Z4950 u76 76),Z1304,Z1304⟩,⟨(R u49 Z2515 49),(R Z5860 u120 120),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3259 127),Z6885,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z692,(R (R Z4406 u90 90) u112 112),Z692,Z692⟩,⟨Z1478,Z5083,Z1478,Z1478⟩,⟨(R u49 Z2701 49),(R (R Z6178 u24 24) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3495,Z7176,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3759,(R (R Z7409 u24 24) u88 88),(R u65 Z31 65)⟩,⟨Z961,(R Z4716 u112 112),Z961,Z961⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5415 u120 120),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2992,Z6444,Z2992,Z2992⟩⟩,⟨⟨Z249,(R Z3998 u72 72),(R Z7626 u108 108),Z249⟩,⟨Z1127,(R Z4838 u72 72),Z1127,Z1127⟩,⟨(R Z2236 u108 108),(R (R Z5585 u90 90) u120 120),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3164 127),Z6752,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z512,Z4172,Z512,Z512⟩,⟨Z1366,(R (R (R Z4975 u76 76) u90 90) u112 112),Z1366,Z1366⟩,⟨(R u113 Z2537 113),(R (R Z5976 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3294 127),(R (R (R Z6954 u24 24) u88 88) u108 108),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z723 u110 110),(R Z4454 u112 112),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1503,(R Z5110 u90 90),Z1503,Z1503⟩,⟨Z2755,(R (R Z6240 u24 24) u88 88),Z2755,Z2755⟩,⟨Z3542,(R (R (R Z7210 u24 24) u88 88) u108 108),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3820,(R (R Z7506 u24 24) u88 88),(R u65 Z64 65)⟩,⟨(R u20 Z990 20),(R (R (R Z4747 u72 72) u76 76) u112 112),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1886,Z5463,Z1886,Z1886⟩,⟨(R u127 Z3045 127),Z6522,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4038 u72 72) u120 120),Z7731,(R u15 Z302 15)⟩,⟨(R Z1179 u88 88),(R Z4892 u72 72),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2304,(R Z5704 u112 112),Z2304,Z2304⟩,⟨Z3203,Z6778,Z3203,Z3203⟩⟩,⟨⟨Z585,Z4290,Z585,Z585⟩,⟨Z1398,(R Z5006 u76 76),Z1398,Z1398⟩,⟨(R u113 Z2571 113),(R (R Z6046 u24 24) u88 88),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3375,(R (R Z7039 u24 24) u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z748 79),(R Z4522 u103 103),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1519,Z5147,Z1519,Z1519⟩,⟨Z2806,Z6320,Z2806,Z2806⟩,⟨Z3594,Z7237,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3858,(R (R (R (R Z7526 u24 24) u88 88) u98 98) u108 108),(R u65 Z116 65)⟩,⟨Z1063,(R Z4784 u72 72),Z1063,Z1063⟩,⟨(R Z2002 u40 40),(R Z5519 u90 90),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3093,(R Z6612 u108 108),Z3093,Z3093⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4074 u76 76),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1287,(R Z4915 u76 76),Z1287,Z1287⟩,⟨(R (R Z2374 u38 38) u42 42),(R (R Z5747 u112 112) u120 120),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u63 Z3234 63),Z6817,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4350,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u20 Z1414 20),(R (R Z5048 u76 76) u120 120),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u113 Z2632 113),Z6110,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3436,(R (R Z7089 u24 24) u88 88),Z3436,Z3436⟩⟩,⟨⟨(R u15 Z765 15),(R Z4626 u103 103),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1552 u90 90),(R Z5328 u90 90),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R (R Z6364 u24 24) u88 88) u98 98),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3641,Z7292,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3722,Z7350,(R u65 Z19 65)⟩,⟨(R u20 Z879 20),Z4690,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R Z1656 u88 88),(R Z5391 u103 103),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2958 113),Z6404,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3886,(R (R (R Z7562 u24 24) u88 88) u110 110),(R u1 Z201 1)⟩,⟨Z1108,(R (R Z4814 u72 72) u90 90),Z1108,Z1108⟩,⟨(R (R (R u106 (R Z2188 u98 98) 106) u108 108) u110 110),(R (R Z5573 u90 90) u112 112),(R (R (R u106 (R Z2188 u98 98) 106) u108 108) u110 110),(R (R (R u106 (R Z2188 u98 98) 106) u108 108) u110 110)⟩,⟨(R u63 Z3127 63),Z6729,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z462,Z4130,Z462,Z462⟩,⟨Z1308,(R (R Z4958 u76 76) u103 103),Z1308,Z1308⟩,⟨(R u113 Z2525 113),(R Z5867 u120 120),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3264,Z6905,Z3264,Z3264⟩⟩,⟨⟨Z702,(R (R Z4410 u90 90) u120 120),Z702,Z702⟩,⟨Z1482,Z5087,Z1482,Z1482⟩,⟨(R u49 Z2719 49),Z6188,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3509,(R Z7184 u110 110),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3763,(R (R Z7490 u24 24) u88 88),(R u1 Z36 1)⟩,⟨(R Z966 u84 84),(R Z4728 u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1788 u36 36),(R (R Z5423 u90 90) u103 103),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u106 Z3003 106),(R Z6456 u98 98),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4005 u72 72),(R Z7639 u110 110),(R Z270 u38 38)⟩,⟨Z1142,(R (R Z4851 u72 72) u103 103),Z1142,Z1142⟩,⟨Z2241,(R (R Z5628 u103 103) u112 112),Z2241,Z2241⟩,⟨Z3177,(R Z6759 u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z550 79),(R Z4178 u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1375,(R Z4980 u76 76),Z1375,Z1375⟩,⟨(R u49 Z2542 49),Z5986,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3318,(R (R Z6958 u24 24) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z729 15),Z4466,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1507,(R Z5114 u90 90),Z1507,Z1507⟩,⟨(R Z2774 u38 38),Z6264,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3563,(R (R Z7214 u24 24) u88 88),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3828,(R (R Z7510 u24 24) u88 88),(R Z87 u98 98)⟩,⟨(R (R u20 Z996 20) u24 24),(R Z4752 u72 72),(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨(R u102 Z1905 102),(R Z5495 u112 112),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z3056 127),(R Z6540 u98 98),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4046 u72 72),(R Z7809 u108 108),(R u15 Z314 15)⟩,⟨Z1236,(R Z4897 u72 72),Z1236,Z1236⟩,⟨Z2339,(R (R Z5728 u103 103) u112 112),Z2339,Z2339⟩,⟨Z3214,(R (R Z6794 u24 24) u88 88),Z3214,Z3214⟩⟩,⟨⟨Z590,(R Z4298 u112 112),Z590,Z590⟩,⟨(R u20 Z1402 20),(R Z5010 u76 76),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R Z2593 u98 98),Z6056,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3393,(R Z7049 u110 110),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z752 79),Z4534,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1530,Z5185,Z1530,Z1530⟩,⟨(R u63 Z2815 63),Z6344,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3614,Z7245,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3864,(R (R (R Z7530 u24 24) u88 88) u98 98),(R u65 Z127 65)⟩,⟨Z1072,(R Z4793 u72 72),Z1072,Z1072⟩,⟨(R Z2105 u42 42),(R (R Z5529 u90 90) u120 120),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3097,(R Z6656 u108 108),Z3097,Z3097⟩⟩,⟨⟨(R u1 Z414 1),(R Z4080 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1292,(R Z4919 u76 76),Z1292,Z1292⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5751 u120 120),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3247 63),Z6826,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4362,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5052 u76 76) u112 112),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u113 Z2636 113),Z6120,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3454,(R (R Z7093 u24 24) u88 88),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4634 u103 103) u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5335 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2914 49),(R (R Z6378 u24 24) u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3651,(R (R Z7309 u24 24) u88 88),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3733,(R (R Z7398 u24 24) u88 88),(R u65 Z23 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4698 u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5406,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2976,(R Z6412 u98 98),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z3976 u72 72) u76 76),(R (R Z7566 u24 24) u88 88),(R u65 Z225 65)⟩,⟨Z1119,(R (R Z4821 u72 72) u90 90),Z1119,Z1119⟩,⟨Z2197,(R (R Z5577 u90 90) u112 112),Z2197,Z2197⟩,⟨(R u63 Z3139 63),Z6735,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R Z481 u42 42),Z4142,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1341,(R Z4964 u76 76),Z1341,Z1341⟩,⟨(R u113 Z2529 113),(R Z5871 u112 112),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3268 63),(R (R Z6932 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z709,(R Z4414 u90 90),Z709,Z709⟩,⟨Z1494,(R Z5099 u120 120),Z1494,Z1494⟩,⟨(R u113 Z2733 113),Z6204,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3521,Z7191,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3771,(R (R (R Z7497 u24 24) u88 88) u110 110),(R u1 Z40 1)⟩,⟨(R u20 Z973 20),(R (R Z4736 u72 72) u76 76),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1811,(R (R Z5428 u90 90) u120 120),Z1811,Z1811⟩,⟨Z3018,(R Z6476 u108 108),Z3018,Z3018⟩⟩,⟨⟨Z281,(R (R Z4018 u72 72) u103 103),(R Z7649 u98 98),Z281⟩,⟨(R Z1153 u24 24),(R (R Z4856 u72 72) u120 120),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2261,(R Z5650 u120 120),Z2261,Z2261⟩,⟨Z3194,Z6763,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z557 79),Z4254,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1389,(R (R Z4988 u76 76) u120 120),Z1389,Z1389⟩,⟨(R u49 Z2546 49),(R Z6012 u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3324,Z6979,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z735 15),Z4492,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1511,(R Z5134 u112 112),Z1511,Z1511⟩,⟨(R Z2778 u38 38),Z6288,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3574,Z7225,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3832,(R (R Z7514 u24 24) u88 88),(R u1 Z91 1)⟩,⟨Z1027,(R Z4757 u72 72),Z1027,Z1027⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5505 u112 112),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u127 Z3063 127),(R Z6564 u98 98),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4060 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1259,(R (R Z4902 u72 72) u120 120),Z1259,Z1259⟩,⟨(R Z2344 u110 110),Z5738,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R Z3224 u110 110),(R (R Z6800 u24 24) u88 88),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u15 Z621 15),Z4310,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1406,(R (R (R Z5033 u76 76) u103 103) u120 120),Z1406,Z1406⟩,⟨(R u49 Z2598 49),(R Z6084 u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3399,(R Z7058 u98 98),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z757 79),(R Z4540 u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1540,(R Z5189 u112 112),Z1540,Z1540⟩,⟨(R u127 Z2847 127),(R (R Z6353 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3618,(R Z7255 u98 98),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z141,Z3874,(R (R Z7538 u24 24) u88 88),Z141⟩,⟨Z1081,(R Z4798 u72 72),Z1081,Z1081⟩,⟨(R u106 Z2112 106),(R Z5536 u90 90),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3108,(R (R Z6676 u108 108) u110 110),Z3108,Z3108⟩⟩,⟨⟨(R u1 Z426 1),(R Z4100 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1296,(R Z4939 u76 76),Z1296,Z1296⟩,⟨Z2466,(R Z5826 u103 103),Z2466,Z2466⟩,⟨(R u127 Z3251 127),(R Z6834 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z671,(R Z4374 u90 90),Z671,Z671⟩,⟨Z1452,(R Z5056 u76 76),Z1452,Z1452⟩,⟨(R u20 Z2654 20),(R Z6152 u108 108),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3460,Z7106,Z3460,Z3460⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4639 u103 103) u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5339 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2927 49),(R (R (R Z6386 u24 24) u88 88) u110 110),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3668,(R (R (R Z7315 u24 24) u88 88) u108 108),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3742,(R (R Z7403 u24 24) u88 88),(R u65 Z27 65)⟩,⟨(R u20 Z924 20),Z4708,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5411,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2988 u42 42),(R Z6432 u108 108),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u65 Z237 65),(R Z3990 u72 72),Z7576,(R u65 Z237 65)⟩,⟨(R Z1123 u88 88),(R (R Z4825 u72 72) u90 90),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2209,(R (R (R Z5581 u90 90) u112 112) u120 120),Z2209,Z2209⟩,⟨(R u127 Z3153 127),Z6747,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4158 u103 103),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1356,(R (R Z4968 u76 76) u90 90),Z1356,Z1356⟩,⟨(R u113 Z2533 113),Z5962,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3272 63),(R (R (R Z6949 u24 24) u88 88) u98 98),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z719 u110 110),Z4426,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1499,(R Z5103 u90 90),Z1499,Z1499⟩,⟨(R u113 Z2744 113),Z6228,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3528,(R (R (R Z7205 u24 24) u88 88) u98 98),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3810,(R (R Z7501 u24 24) u88 88),(R u1 Z44 1)⟩,⟨(R u20 Z980 20),(R (R Z4740 u72 72) u76 76),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z5450 u112 112),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u63 Z3031 63),Z6504,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4030 u72 72),Z7687,(R u102 Z292 102)⟩,⟨Z1171,(R (R (R Z4880 u72 72) u103 103) u120 120),Z1171,Z1171⟩,⟨(R (R Z2268 u36 36) u42 42),Z5661,(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨Z3198,(R Z6774 u108 108),Z3198,Z3198⟩⟩,⟨⟨Z579,Z4266,Z579,Z579⟩,⟨Z1394,(R Z4997 u76 76),Z1394,Z1394⟩,⟨(R u49 Z2550 49),Z6030,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3345,(R Z7030 u108 108),Z3345,Z3345⟩⟩,⟨⟨(R u79 Z743 79),(R Z4504 u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1515,Z5143,Z1515,Z1515⟩,⟨(R u102 Z2796 102),Z6298,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3579,Z7229,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3847,(R (R Z7519 u24 24) u88 88),(R u1 Z103 1)⟩,⟨Z1052,(R (R Z4764 u72 72) u112 112),Z1052,Z1052⟩,⟨(R (R u102 (R Z1975 u98 98) 102) u110 110),(R (R Z5513 u90 90) u103 103),(R (R u102 (R Z1975 u98 98) 102) u110 110),(R (R u102 (R Z1975 u98 98) 102) u110 110)⟩,⟨Z3086,(R Z6588 u110 110),Z3086,Z3086⟩⟩,⟨⟨Z354,(R (R Z4067 u76 76) u90 90),Z354,Z354⟩,⟨(R Z1282 u90 90),(R (R Z4907 u76 76) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2358,Z5742,Z2358,Z2358⟩,⟨(R Z3228 u110 110),(R (R Z6804 u24 24) u88 88),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R u15 Z632 15),Z4326,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1410,(R (R Z5043 u76 76) u112 112),Z1410,Z1410⟩,⟨(R u113 Z2621 113),Z6096,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3418,(R (R Z7083 u24 24) u88 88),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z761 15),Z4547,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1547 u90 90),(R Z5319 u103 103),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2870,(R (R Z6358 u24 24) u88 88),Z2870,Z2870⟩,⟨Z3633,(R Z7286 u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3878,(R (R (R Z7552 u24 24) u88 88) u108 108),(R u20 Z153 20)⟩,⟨Z1085,(R Z4802 u72 72),Z1085,Z1085⟩,⟨(R u106 Z2119 106),(R Z5540 u90 90),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R Z3118 u108 108),(R Z6696 u110 110),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4108 u76 76) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1300,(R Z4946 u76 76),Z1300,Z1300⟩,⟨(R Z2479 u40 40),(R (R Z5835 u103 103) u120 120),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3255 127),(R Z6876 u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z688,(R Z4399 u90 90),Z688,Z688⟩,⟨Z1469,Z5076,Z1469,Z1469⟩,⟨(R u100 Z2681 100),Z6166,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3465,Z7117,Z3465,Z3465⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4646 u103 103),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1629,(R Z5349 u120 120),Z1629,Z1629⟩,⟨(R u113 Z2940 113),(R (R Z6391 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3684,(R (R Z7319 u24 24) u88 88),Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3704,Z7341,(R u1 Z9 1)⟩,⟨(R u20 Z876 20),(R Z4682 u120 120),(R u20 Z876 20),(R u20 Z876 20)⟩,⟨(R Z1653 u88 88),(R Z5370 u120 120),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2953 113),(R (R Z6398 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z194,Z3883,(R (R (R Z7559 u24 24) u88 88) u108 108),Z194⟩,⟨Z1096,(R Z4811 u72 72),Z1096,Z1096⟩,⟨(R (R (R u106 (R Z2184 u98 98) 106) u108 108) u110 110),(R (R Z5564 u90 90) u103 103),(R (R (R u106 (R Z2184 u98 98) 106) u108 108) u110 110),(R (R (R u106 (R Z2184 u98 98) 106) u108 108) u110 110)⟩,⟨(R Z3123 u108 108),(R (R Z6717 u24 24) u88 88),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4120 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1305,(R Z4951 u76 76),Z1305,Z1305⟩,⟨(R u49 Z2518 49),Z5862,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3260 127),(R (R Z6887 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z693,(R (R Z4407 u90 90) u112 112),Z693,Z693⟩,⟨Z1479,(R Z5084 u112 112),Z1479,Z1479⟩,⟨(R u49 Z2706 49),(R (R Z6180 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3496,Z7177,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3760,(R (R Z7410 u24 24) u88 88),(R u65 Z32 65)⟩,⟨Z963,(R Z4718 u112 112),Z963,Z963⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5416 u120 120),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u106 Z2994 106),Z6446,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z258,(R Z4000 u72 72),Z7631,Z258⟩,⟨(R Z1128 u88 88),(R Z4843 u72 72),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R Z2237 u108 108),(R Z5586 u90 90),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3165 127),Z6753,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4174 u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1369,(R (R (R Z4976 u76 76) u90 90) u120 120),Z1369,Z1369⟩,⟨(R u113 Z2538 113),Z5980,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3297 127),(R (R (R Z6955 u24 24) u88 88) u110 110),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4456 u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1504,(R (R Z5111 u90 90) u112 112),Z1504,Z1504⟩,⟨Z2764,Z6244,Z2764,Z2764⟩,⟨Z3543,(R (R (R Z7211 u24 24) u88 88) u110 110),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,(R (R (R Z7507 u24 24) u88 88) u108 108),(R u65 Z66 65)⟩,⟨(R (R u20 Z991 20) u24 24),(R (R (R Z4748 u72 72) u76 76) u120 120),(R (R u20 Z991 20) u24 24),(R (R u20 Z991 20) u24 24)⟩,⟨(R Z1893 u38 38),(R (R Z5484 u103 103) u112 112),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z3049 127),Z6528,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4040 u72 72) u120 120),(R (R Z7764 u98 98) u110 110),(R u15 Z305 15)⟩,⟨(R Z1180 u88 88),(R Z4893 u72 72),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2318,Z5707,Z2318,Z2318⟩,⟨Z3208,(R (R Z6779 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨Z586,Z4292,Z586,Z586⟩,⟨(R u20 Z1399 20),(R Z5007 u76 76),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u113 Z2572 113),(R (R Z6048 u24 24) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3378,Z7040,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z749 79),(R Z4523 u103 103),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1520,Z5178,Z1520,Z1520⟩,⟨(R u63 Z2808 63),Z6328,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3595,(R Z7238 u98 98),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3859,(R (R (R (R Z7527 u24 24) u88 88) u98 98) u110 110),(R u65 Z117 65)⟩,⟨Z1064,(R (R Z4785 u72 72) u90 90),Z1064,Z1064⟩,⟨Z2083,(R Z5520 u90 90),Z2083,Z2083⟩,⟨Z3094,(R Z6616 u110 110),Z3094,Z3094⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4076 u76 76),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1289,(R Z4916 u76 76),Z1289,Z1289⟩,⟨Z2401,(R Z5748 u112 112),Z2401,Z2401⟩,⟨(R u63 Z3238 63),Z6818,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4354 u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1427,(R Z5049 u76 76),Z1427,Z1427⟩,⟨(R u113 Z2633 113),(R (R Z6114 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3437,(R (R (R Z7090 u24 24) u88 88) u108 108),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z766 15),(R Z4628 u103 103),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5329 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6368 u24 24) u88 88),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3642,(R (R Z7293 u24 24) u88 88),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3726,(R Z7392 u110 110),(R u65 Z20 65)⟩,⟨Z889,Z4692,Z889,Z889⟩,⟨(R Z1657 u88 88),(R Z5396 u103 103),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2961,Z6406,Z2961,Z2961⟩⟩,⟨⟨(R u1 Z206 1),Z3931,(R (R (R Z7563 u24 24) u88 88) u110 110),(R u1 Z206 1)⟩,⟨Z1109,(R (R Z4815 u72 72) u90 90),Z1109,Z1109⟩,⟨Z2189,(R (R Z5574 u90 90) u120 120),Z2189,Z2189⟩,⟨(R u63 Z3128 63),Z6731,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z465,(R Z4134 u90 90),Z465,Z465⟩,⟨Z1309,(R Z4960 u76 76),Z1309,Z1309⟩,⟨(R u113 Z2526 113),Z5868,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3265 63),(R Z6907 u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z703,(R (R Z4411 u90 90) u120 120),Z703,Z703⟩,⟨Z1490,(R Z5088 u90 90),Z1490,Z1490⟩,⟨(R u113 Z2727 113),Z6192,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3510,Z7185,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3764,(R (R (R Z7491 u24 24) u88 88) u98 98),(R u1 Z37 1)⟩,⟨(R Z967 u84 84),Z4731,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1789 u36 36),(R Z5425 u90 90),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u106 Z3005 106),Z6464,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4006 u72 72),Z7640,(R Z271 u38 38)⟩,⟨Z1148,(R Z4853 u72 72),Z1148,Z1148⟩,⟨Z2248,(R Z5643 u112 112),Z2248,Z2248⟩,⟨Z3182,(R Z6760 u110 110),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z551 79),(R Z4180 u120 120),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1376,(R (R Z4983 u76 76) u103 103),Z1376,Z1376⟩,⟨(R u49 Z2543 49),(R Z5992 u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3320,Z6969,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z731 15),Z4470,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1508,(R Z5123 u112 112),Z1508,Z1508⟩,⟨Z2775,Z6272,Z2775,Z2775⟩,⟨Z3564,Z7215,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z88,Z3829,(R (R Z7511 u24 24) u88 88),Z88⟩,⟨Z1023,(R Z4753 u72 72),Z1023,Z1023⟩,⟨(R u102 Z1906 102),Z5497,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z3057 127),(R Z6548 u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4048 u72 72),(R Z7834 u108 108),(R u15 Z315 15)⟩,⟨Z1241,(R (R Z4899 u72 72) u112 112),Z1241,Z1241⟩,⟨Z2341,(R (R Z5729 u103 103) u120 120),Z2341,Z2341⟩,⟨Z3216,(R (R Z6795 u24 24) u88 88),Z3216,Z3216⟩⟩,⟨⟨Z591,(R Z4299 u112 112),Z591,Z591⟩,⟨(R u20 Z1403 20),(R Z5011 u76 76),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2594,Z6058,Z2594,Z2594⟩,⟨Z3394,Z7052,Z3394,Z3394⟩⟩,⟨⟨(R u79 Z753 79),Z4536,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1534,Z5186,Z1534,Z1534⟩,⟨(R u63 Z2824 63),Z6348,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3615,Z7247,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3866,(R (R (R Z7535 u24 24) u88 88) u110 110),(R u65 Z128 65)⟩,⟨Z1074,(R (R Z4795 u72 72) u112 112),Z1074,Z1074⟩,⟨(R Z2107 u42 42),(R Z5530 u90 90),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3099,(R Z6660 u110 110),Z3099,Z3099⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4090 u76 76) u103 103),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1293,(R Z4920 u76 76),Z1293,Z1293⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5752,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3248 127),Z6827,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4364,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5053 u76 76) u112 112),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2645,Z6122,Z2645,Z2645⟩,⟨Z3455,(R (R Z7094 u24 24) u88 88),Z3455,Z3455⟩⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u112 112),(R (R Z4636 u103 103) u112 112),(R (R (R Z810 u72 72) u76 76) u112 112),(R (R (R Z810 u72 72) u76 76) u112 112)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5336 u90 90) u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2920 49),(R (R Z6380 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3661,(R (R (R Z7310 u24 24) u88 88) u98 98),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3735,(R (R Z7399 u24 24) u88 88),(R u65 Z24 65)⟩,⟨(R Z915 u90 90),(R Z4700 u120 120),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5407,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2978,Z6416,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z226 65),(R Z3978 u72 72),Z7567,(R u65 Z226 65)⟩,⟨Z1120,(R (R (R Z4822 u72 72) u90 90) u112 112),Z1120,Z1120⟩,⟨Z2198,(R (R Z5578 u90 90) u120 120),Z2198,Z2198⟩,⟨(R u63 Z3140 63),Z6736,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z482 u42 42),Z4144,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1343,(R Z4965 u76 76),Z1343,Z1343⟩,⟨(R u113 Z2530 113),Z5910,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3269 63),(R (R Z6946 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z711,(R Z4415 u90 90),Z711,Z711⟩,⟨Z1495,Z5100,Z1495,Z1495⟩,⟨(R u113 Z2738 113),Z6212,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3522,(R (R Z7202 u24 24) u88 88),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3773,(R (R Z7498 u24 24) u88 88),(R u1 Z41 1)⟩,⟨(R u20 Z974 20),(R (R (R Z4737 u72 72) u76 76) u90 90),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z1817 u103 103),(R Z5429 u90 90),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u63 Z3024 63),Z6492,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u102 Z282 102),(R (R Z4020 u72 72) u103 103),(R Z7684 u110 110),(R u102 Z282 102)⟩,⟨(R Z1154 u24 24),(R Z4857 u72 72),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z5651 u120 120),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3195,(R (R Z6765 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨(R Z562 u76 76),(R Z4258 u90 90),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1390,(R Z4989 u76 76),Z1390,Z1390⟩,⟨(R u49 Z2547 49),(R Z6016 u110 110),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3325,(R Z6987 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z738 15),(R Z4498 u112 112),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1512,(R Z5135 u120 120),Z1512,Z1512⟩,⟨(R Z2779 u38 38),Z6292,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3575,Z7226,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3841,(R (R Z7516 u24 24) u88 88),(R u1 Z92 1)⟩,⟨Z1046,(R (R Z4760 u72 72) u103 103),Z1046,Z1046⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5507 u120 120),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z3071,(R Z6566 u98 98),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z340 79),(R Z4062 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1260,(R Z4903 u72 72),Z1260,Z1260⟩,⟨(R Z2345 u110 110),(R Z5739 u112 112),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3225,(R (R (R Z6801 u24 24) u88 88) u108 108),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z622 15),(R Z4314 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1407,(R (R Z5034 u76 76) u103 103),Z1407,Z1407⟩,⟨(R u49 Z2608 49),(R Z6086 u110 110),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3412,Z7067,Z3412,Z3412⟩⟩,⟨⟨Z758,(R Z4542 u120 120),Z758,Z758⟩,⟨Z1541,(R Z5191 u120 120),Z1541,Z1541⟩,⟨(R u127 Z2850 127),(R (R Z6354 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3619,(R Z7256 u98 98),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3875,(R (R Z7543 u24 24) u88 88),(R u20 Z147 20)⟩,⟨Z1082,(R (R Z4799 u72 72) u90 90),Z1082,Z1082⟩,⟨(R u106 Z2113 106),(R Z5537 u90 90),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3110,(R Z6677 u108 108),Z3110,Z3110⟩⟩,⟨⟨(R u65 Z434 65),(R Z4102 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1297,(R Z4940 u76 76),Z1297,Z1297⟩,⟨(R Z2475 u40 40),(R (R Z5828 u103 103) u112 112),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3252 127),(R Z6835 u110 110),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z676,(R Z4378 u90 90),Z676,Z676⟩,⟨Z1464,Z5073,Z1464,Z1464⟩,⟨(R u20 Z2660 20),Z6158,(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3462,Z7107,Z3462,Z3462⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4640 u103 103) u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1606,Z5341,Z1606,Z1606⟩,⟨(R u49 Z2930 49),(R (R (R Z6388 u24 24) u88 88) u110 110),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3670,(R (R (R Z7316 u24 24) u88 88) u110 110),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3746,(R (R (R Z7406 u24 24) u88 88) u108 108),(R u65 Z28 65)⟩,⟨(R u20 Z926 20),(R (R Z4710 u112 112) u120 120),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z5412 u112 112) u120 120),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R Z2989 u42 42),(R Z6436 u110 110),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z3993 u72 72) u90 90),Z7577,(R u65 Z238 65)⟩,⟨(R Z1124 u88 88),(R (R Z4830 u72 72) u103 103),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2212,(R (R Z5582 u90 90) u112 112),Z2212,Z2212⟩,⟨(R u127 Z3154 127),Z6748,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4160 u103 103),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1361,(R (R (R Z4971 u76 76) u90 90) u103 103),Z1361,Z1361⟩,⟨(R u113 Z2534 113),Z5964,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3273 63),(R (R Z6950 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z720 u110 110),(R Z4438 u103 103),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1500,(R Z5104 u90 90),Z1500,Z1500⟩,⟨(R u113 Z2745 113),Z6232,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3536,(R (R Z7206 u24 24) u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3813,(R (R (R Z7502 u24 24) u88 88) u98 98),(R u1 Z45 1)⟩,⟨(R u20 Z984 20),(R (R (R Z4743 u72 72) u76 76) u103 103),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u108 108),Z5452,(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R u100 (R Z1868 u98 98) 100) u108 108)⟩,⟨(R u63 Z3036 63),Z6512,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4032 u72 72),(R Z7724 u108 108),(R u102 Z293 102)⟩,⟨Z1174,(R (R Z4881 u72 72) u103 103),Z1174,Z1174⟩,⟨Z2295,Z5662,Z2295,Z2295⟩,⟨Z3199,(R Z6775 u110 110),Z3199,Z3199⟩⟩,⟨⟨Z580,Z4270,Z580,Z580⟩,⟨Z1395,(R (R Z4998 u76 76) u112 112),Z1395,Z1395⟩,⟨(R u49 Z2551 49),Z6036,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3352,(R Z7032 u110 110),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z744 79),Z4508,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1516,(R Z5144 u112 112),Z1516,Z1516⟩,⟨(R u102 Z2798 102),Z6300,(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3589,(R Z7234 u110 110),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3848,(R (R Z7520 u24 24) u88 88),(R u1 Z104 1)⟩,⟨Z1053,(R (R Z4765 u72 72) u120 120),Z1053,Z1053⟩,⟨(R Z1998 u40 40),(R Z5515 u90 90),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z3087,Z6596,Z3087,Z3087⟩⟩,⟨⟨Z364,(R (R Z4068 u76 76) u90 90),Z364,Z364⟩,⟨(R Z1283 u90 90),(R Z4908 u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2364,(R Z5744 u120 120),Z2364,Z2364⟩,⟨(R Z3229 u110 110),(R (R Z6805 u24 24) u88 88),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4338 u103 103),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u20 Z1411 20),(R (R Z5044 u76 76) u120 120),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u113 Z2622 113),Z6100,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3420,(R (R Z7084 u24 24) u88 88),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z762 15),Z4548,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1548 u90 90),(R Z5323 u112 112),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R Z2880 u40 40),(R (R Z6359 u24 24) u88 88),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3635,(R Z7287 u110 110),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3879,(R (R Z7554 u24 24) u88 88),(R u20 Z155 20)⟩,⟨Z1086,(R (R Z4805 u72 72) u103 103),Z1086,Z1086⟩,⟨Z2122,(R Z5541 u90 90),Z2122,Z2122⟩,⟨Z3119,(R Z6700 u110 110),Z3119,Z3119⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4110 u76 76) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1301,(R Z4947 u76 76),Z1301,Z1301⟩,⟨(R u49 Z2510 49),Z5855,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3256 127),(R Z6878 u110 110),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z689,(R Z4400 u90 90),Z689,Z689⟩,⟨Z1470,Z5077,Z1470,Z1470⟩,⟨(R u100 Z2687 100),Z6172,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3467,(R Z7124 u110 110),Z3467,Z3467⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4648 u103 103),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1630 u24 24),(R Z5359 u112 112),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2943 113),(R (R Z6392 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3686,Z7332,Z3686,Z3686⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32275 ok32275)
