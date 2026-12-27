import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s17963 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100062001201206) (lf 57349) (lf 57349)) (node (lf 134152768077972) (lf 8117369107938839773192) (lf 134152768077972) (lf 134152768077972)) (lf 137454927306954) (lf 3260781)) (node (node (lf 11745222791) (lf 1117024657037197388) (lf 11745222791) (lf 11745222791)) (node (lf 12953526433) (lf 1098987168514752524) (lf 12953526433) (lf 12953526433)) (lf 16712130743) (lf 864770299735310352)) (node (node (lf 84122774184073) (lf 1004418175557320724) (lf 84122774184073) (lf 84122774184073)) (node (lf 12470512451469747699730) (lf 9003056024455457079316) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 2023647) (lf 927825091357147160)) (node (node (lf 6509830161) (lf 108858899685446) (lf 6509830161) (lf 6509830161)) (node (lf 14832853149) (lf 891813885987225656) (lf 14832853149) (lf 14832853149)) (lf 3309875) (lf 981870487116922908))) (node (node (node (lf 1105927) (lf 963872580610654266) (lf 1105927) (lf 1105927)) (node (lf 1515577) (lf 1098953083654209544) (lf 1515577) (lf 1515577)) (lf 16040911055) (lf 3539321)) (node (node (lf 12013723795) (lf 9298276023513268551766) (lf 12013723795) (lf 12013723795)) (node (lf 1035945575865442438) (lf 747678906030800916) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 113643749955257345633878072) (lf 9150548910053085855760)) (node (node (lf 14698111123) (lf 1004403883113906214) (lf 14698111123) (lf 14698111123)) (node (lf 134155184259220) (lf 9003056034351061729318) (lf 134155184259220) (lf 134155184259220)) (lf 17249050865) (lf 1080947480969609240)) (node (node (lf 88859811120682653817520134) (lf 120952655151192) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 876647) (lf 8560235107285029503032) (lf 876647) (lf 876647)) (lf 3506497) (lf 102259682132008))) (node (node (node (lf 9740061028098951421958) (lf 927847081589702720) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 12953526425) (lf 81371108376588) (lf 12953526425) (lf 12953526425)) (lf 7718199347) (lf 684626310882066448)) (node (node (lf 10537312403) (lf 74773166751752) (lf 10537312403) (lf 10537312403)) (node (lf 51132458688525) (lf 801722103438393364) (lf 51132458688525) (lf 51132458688525)) (lf 16846315707) (lf 9150287705672744402968)) (node (node (lf 990879889489084564) (lf 105015306551346) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 66526426882073) (lf 115455969345578) (lf 66526426882073) (lf 66526426882073)) (lf 3227913) (lf 9297942725255005323292)) (node (node (lf 10994736874783047434250) (lf 1099005860212703327) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6912794663) (lf 1044943972181000252) (lf 6912794663) (lf 6912794663)) (lf 3293521) (lf 117654187327528))) (node (node (node (lf 42333143965709) (lf 9298239982621621616704) (lf 42333143965709) (lf 42333143965709)) (node (lf 1423205656064114716) (lf 891813885987192844) (lf 1423205656064114716) (lf 1423205656064114716)) (lf 1675407239156768868) (lf 79169937801232)) (node (node (lf 12282159251) (lf 12818513932) (lf 12282159251) (lf 12282159251)) (node (lf 7583948877) (lf 81369766526996) (lf 7583948877) (lf 7583948877)) (lf 1153060609606975708) (lf 819738700165857304)) (node (node (lf 1564827) (lf 122609640030268) (lf 1564827) (lf 1564827)) (node (lf 9224371956382669815962) (lf 97863783120946) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3375385) (lf 8855301932278463594524)) (node (node (lf 11289668611578869858322) (lf 666607515668217864) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 13282160193960349040680) (lf 1099005860212703292) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3318163) (lf 95663954690094)))) (node (node (node (node (lf 90119) (lf 8855401025763917086774) (lf 90119) (lf 90119)) (node (lf 93696104730989123407757334) (lf 7748461248061741924360) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 13429734148749317144652) (lf 3482023)) (node (node (lf 1140973577) (lf 8855401038958056620110) (lf 1140973577) (lf 1140973577)) (node (lf 680003) (lf 120952453791756) (lf 680003) (lf 680003)) (lf 16577781943) (lf 927820693310636048)) (node (node (lf 828750302635278484) (lf 1044916484390510612) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 14430134419) (lf 9002812839971183280166) (lf 14430134419) (lf 14430134419)) (lf 9445859000902036996286) (lf 1080947480969445400)) (node (node (lf 12953329821) (lf 1044957722653294666) (lf 12953329821) (lf 12953329821)) (node (lf 794719) (lf 990893079265771576) (lf 794719) (lf 794719)) (lf 3522871) (lf 1134992876326617116))) (node (node (node (lf 9597689991) (lf 1135009369000869946) (lf 9597689991) (lf 9597689991)) (node (lf 31339772715033) (lf 990866690986934280) (lf 31339772715033) (lf 31339772715033)) (lf 7584211053) (lf 3416479)) (node (node (lf 14161436819) (lf 1117024657037197408) (lf 14161436819) (lf 14161436819)) (node (lf 15570878600) (lf 828743699055067156) (lf 15570878600) (lf 15570878600)) (lf 1153058410315284664) (lf 1134986279256850448)) (node (node (lf 8043618171440365453450) (lf 122606687289382) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 65426915254343) (lf 1098976173398310954) (lf 65426915254343) (lf 65426915254343)) (lf 17248952513) (lf 9298275989428408090648)) (node (node (lf 126456052433063) (lf 12818677848) (lf 126456052433063) (lf 126456052433063)) (node (lf 106994141370981130044981282) (lf 1044936275599753272) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211591) (lf 105559559241768))) (node (node (node (lf 10268844169) (lf 1080969471202000960) (lf 10268844169) (lf 10268844169)) (node (lf 1531963) (lf 1098969576328445964) (lf 1531963) (lf 1531963)) (lf 16577880275) (lf 7895891089861657165840)) (node (node (lf 10537345173) (lf 105012488142856) (lf 10537345173) (lf 10537345173)) (node (lf 7315496973) (lf 9002812830075578630164) (lf 7315496973) (lf 7315496973)) (lf 2072701) (lf 864774695634141208)) (node (node (lf 120957017759892) (lf 122607492759602) (lf 120957017759892) (lf 120957017759892)) (node (lf 1549304248486510616) (lf 127550597431338) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 3195149) (lf 9150404801462079504412)) (node (node (lf 11142328850567594819598) (lf 747672307484426248) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 15638257831) (lf 1098989367538040892) (lf 15638257831) (lf 15638257831)) (lf 3293523) (lf 131948912312360))) (node (node (node (lf 9887797112474035109892) (lf 1080977167783411788) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 516151) (lf 990893079265738764) (lf 516151) (lf 516151)) (lf 2007283) (lf 1116971880478474256)) (node (node (lf 14429905047) (lf 127558314950668) (lf 14429905047) (lf 14429905047)) (node (lf 7583948817) (lf 1098959680723976212) (lf 7583948817) (lf 7583948817)) (lf 1056887) (lf 9297978751853001097240)) (node (node (lf 1826967) (lf 122610311200828) (lf 1826967) (lf 1826967)) (node (lf 53332555816989) (lf 945853784188928050) (lf 53332555816989) (lf 53332555816989)) (lf 3490077) (lf 963856087936237596)) (node (node (lf 12282388627) (lf 6789149491433807593480) (lf 12282388627) (lf 12282388627)) (node (lf 16712016103) (lf 111057922883658) (lf 16712016103) (lf 16712016103)) (lf 3539297) (lf 9150548926545760272430)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9298276005921082507318) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 135802102669463) (lf 828737105475076104) (lf 135802102669463) (lf 135802102669463)) (lf 7584210991) (lf 3228021)) (node (node (lf 10805715081) (lf 1117005965339394126) (lf 10805715081) (lf 10805715081)) (node (lf 12027664488512300269574) (lf 1044956066809085964) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 66528306077785) (lf 1116971880478769168)) (node (node (lf 3959660571) (lf 122605479493652) (lf 3959660571) (lf 3959660571)) (node (lf 133605361377491) (lf 828753598149492774) (lf 133605361377491) (lf 133605361377491)) (lf 8658067521) (lf 927825092565123096)) (node (node (lf 864779649611399312) (lf 990907373118521426) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 1827035) (lf 7748524324844804292664) (lf 1827035) (lf 1827035)) (lf 3178813) (lf 837765192095219752))) (node (node (node (lf 11208417415) (lf 8855401027962940342330) (lf 11208417415) (lf 11208417415)) (node (lf 66524816023593) (lf 9003056017858387312648) (lf 66524816023593) (lf 66524816023593)) (lf 13577380161132323242088) (lf 3441023)) (node (node (lf 10182728842672787832836) (lf 105012487356424) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 120410416439435) (lf 1044916484390076436) (lf 120410416439435) (lf 120410416439435)) (lf 8389615707) (lf 702645107438092312)) (node (node (lf 33537319477261) (lf 1098983323579875366) (lf 33537319477261) (lf 33537319477261)) (node (lf 103367511432038939215052822) (lf 101160975794218) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3219847) (lf 85767007567900)) (node (node (lf 31338833174537) (lf 134148203995224) (lf 31338833174537) (lf 31338833174537)) (node (lf 16242262246) (lf 990893080339775544) (lf 16242262246) (lf 16242262246)) (lf 3342663) (lf 113254932774952))) (node (node (node (lf 1812045835) (lf 8855365002464456196160) (lf 1812045835) (lf 1812045835)) (node (lf 104466155454618) (lf 134148203560972) (lf 104466155454618) (lf 104466155454618)) (lf 16309182643) (lf 702640709391581200)) (node (node (lf 3691192343) (lf 122605478772748) (lf 3691192343) (lf 3691192343)) (node (lf 100949364644899552838074382) (lf 7748461254658811691028) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 68727329366109) (lf 1080947480969150488)) (node (node (lf 86441664369572614215221262) (lf 105015709204536) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 104576584825607806998102042) (lf 8560118010396182773810) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3326221) (lf 7600896313666168111132)) (node (node (lf 1581231) (lf 74770817318920) (lf 1581231) (lf 1581231)) (node (lf 15503777959) (lf 120952453791804) (lf 15503777959) (lf 15503777959)) (lf 3178841) (lf 1135039055815114792))) (node (node (node (lf 5301739535) (lf 1080981565829988428) (lf 5301739535) (lf 5301739535)) (node (lf 1564855) (lf 108856349261836) (lf 1564855) (lf 1564855)) (lf 2072821) (lf 8855220860888101011472)) (node (node (lf 48929945329673) (lf 134155384815628) (lf 48929945329673) (lf 48929945329673)) (node (lf 7584096273) (lf 9002920916466635718676) (lf 7584096273) (lf 7584096273)) (lf 2105583) (lf 9150422813661565763608)) (node (node (lf 2214830105) (lf 134148203995196) (lf 2214830105) (lf 2214830105)) (node (lf 68725987057741) (lf 1044932977064869938) (lf 68725987057741) (lf 68725987057741)) (lf 3309863) (lf 1116978477548535836)) (node (node (lf 16308920467) (lf 828737101985300488) (lf 16308920467) (lf 16308920467)) (node (lf 7449976939) (lf 127550597431384) (lf 7449976939) (lf 7449976939)) (lf 3342691) (lf 9150422830154240180278)))) (node (node (node (node (lf 9799024774) (lf 8855301948771138011194) (lf 9799024774) (lf 9799024774)) (node (lf 9076653869361651925158) (lf 74772696760328) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16175194343) (lf 3375481)) (node (node (lf 5570207763) (lf 1080981565830070358) (lf 5570207763) (lf 5570207763)) (node (lf 15503843527) (lf 1099005860212703244) (lf 15503843527) (lf 15503843527)) (lf 113643749955258445950943288) (lf 8855364976076177129488)) (node (node (lf 10537361547) (lf 105014500868134) (lf 10537361547) (lf 10537361547)) (node (lf 1728661) (lf 1044926379994873894) (lf 1728661) (lf 1728661)) (lf 8657969249) (lf 9150548914451132366872)) (node (node (lf 1368103) (lf 115455969452114) (lf 1368103) (lf 1368103)) (node (lf 106390194929471084095537184) (lf 9002902921859335503928) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3375425) (lf 1080963973643681832))) (node (node (node (lf 22541666230281) (lf 1135009369001033786) (lf 22541666230281) (lf 22541666230281)) (node (lf 12953526455) (lf 828743699054886924) (lf 12953526455) (lf 12953526455)) (lf 1990771) (lf 85767007789084)) (node (node (lf 1243008891726479364) (lf 1004403881100640264) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 128656686538890) (lf 801722101559345172) (lf 128656686538890) (lf 128656686538890)) (lf 16980599019) (lf 7600761203478323494936)) (node (node (lf 51131384569869) (lf 122610311200810) (lf 51131384569869) (lf 51131384569869)) (node (lf 1108007568553853078) (lf 5906071594) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3293443) (lf 1116978477548240924)) (node (node (lf 1333096278779019272) (lf 122610311331932) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 1892455) (lf 1098979471933669432) (lf 1892455) (lf 1892455)) (lf 3178833) (lf 136347495530536))) (node (node (node (lf 13624270987) (lf 1080969471202164800) (lf 13624270987) (lf 13624270987)) (node (lf 35738222026781) (lf 97862440861708) (lf 35738222026781) (lf 35738222026781)) (lf 13724936103172250681444) (lf 702640713149677584)) (node (node (lf 10268893331) (lf 122607492284428) (lf 10268893331) (lf 10268893331)) (node (lf 1071978770998050958) (lf 828743702544842772) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 114852675792889672658288700) (lf 7895990173451506008088)) (node (node (lf 1564833) (lf 101162318028856) (lf 1564833) (lf 1564833)) (node (lf 9224371956933029675210) (lf 945853783786094642) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3227925) (lf 9297996768450533867548)) (node (node (lf 1974465) (lf 1098953083653816328) (lf 1974465) (lf 1974465)) (node (lf 62129454227497) (lf 1044956066809086012) (lf 62129454227497) (lf 62129454227497)) (lf 3342681) (lf 864786791067549742))) (node (node (node (lf 9731956875) (lf 1135026961187029068) (lf 9731956875) (lf 9731956875)) (node (lf 11806492703664705601592) (lf 127550328635404) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 7986667575) (lf 9150422809263519252496)) (node (node (lf 84628054252200188107210772) (lf 1004403881905946644) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1513271053890715664) (lf 81371108933652) (lf 1513271053890715664) (lf 1513271053890715664)) (lf 2056431) (lf 864774697781821464)) (node (node (lf 2214797329) (lf 122608834773062) (lf 2214797329) (lf 2214797329)) (node (lf 12839492374438441861196) (lf 990889781804892210) (lf 12839492374438441861196) (lf 12839492374438441861196)) (lf 3162411) (lf 8855364982673246896156)) (node (node (lf 2007219) (lf 801715504489578504) (lf 2007219) (lf 2007219)) (node (lf 7449960491) (lf 9003056064037875679324) (lf 7449960491) (lf 7449960491)) (lf 3309929) (lf 8855301946572114755638))))) (node (node (node (node (node (lf 90117) (lf 1116992771199696950) (lf 90117) (lf 90117)) (node (lf 1499191) (lf 801715507710803976) (lf 1499191) (lf 1499191)) (lf 68727060930667) (lf 3309933)) (node (node (lf 13892706439) (lf 1135039055815114828) (lf 13892706439) (lf 13892706439)) (node (lf 1153027620231119008) (lf 111056580591628) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 16577880279) (lf 8855301925681393827856)) (node (node (lf 101715094462601) (lf 105013293285396) (lf 101715094462601) (lf 101715094462601)) (node (lf 12470512453668770955282) (lf 1098959680724369428) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 2023615) (lf 963853888912982040)) (node (node (lf 6510092321) (lf 1098987168514957382) (lf 6510092321) (lf 6510092321)) (node (lf 16980353181) (lf 909828284765143096) (lf 16980353181) (lf 16980353181)) (lf 3326259) (lf 9298140883638609985564))) (node (node (node (lf 2617319431) (lf 102261024456762) (lf 2617319431) (lf 2617319431)) (node (lf 35737953558569) (lf 891787500258377736) (lf 35737953558569) (lf 35737953558569)) (lf 16040911023) (lf 3187075)) (node (node (lf 14161207443) (lf 1080983764853325914) (lf 14161207443) (lf 14161207443)) (node (lf 1908935) (lf 747678909252026388) (lf 1908935) (lf 1908935)) (lf 136905775456441) (lf 9298122862643030704144)) (node (node (lf 12550627467) (lf 105014501015590) (lf 12550627467) (lf 12550627467)) (node (lf 1761367) (lf 1098969576329019430) (lf 1761367) (lf 1761367)) (lf 17249050817) (lf 1116976278525444120)) (node (node (lf 100617059360903) (lf 122610311200856) (lf 100617059360903) (lf 100617059360903)) (node (lf 942183) (lf 945857084065988664) (lf 942183) (lf 942183)) (lf 3522881) (lf 1080966172666970152))) (node (node (node (lf 9740061028098951421956) (lf 963875879145537600) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 16711688377) (lf 1098959680723648524) (lf 16711688377) (lf 16711688377)) (lf 16577896691) (lf 7084234350616960499728)) (node (node (lf 10537312403) (lf 122604674023432) (lf 10537312403) (lf 10537312403)) (node (lf 59928551710733) (lf 8117369114535909539860) (lf 59928551710733) (lf 59928551710733)) (lf 16846250203) (lf 9297861658262689251352)) (node (node (lf 990879889489084564) (lf 1004423675128807474) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 66526963769369) (lf 7248478250) (lf 66526963769369) (lf 66526963769369)) (lf 3293449) (lf 6863008536317934354460)) (node (node (lf 10994736881380117200906) (lf 134148204101727) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16040927463) (lf 108858899480636) (lf 16040927463) (lf 16040927463)) (lf 3162451) (lf 1080981565829988392))) (node (node (node (lf 9887580933094851559428) (lf 9298276011418640646208) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1423205656265465884) (lf 909828284765110284) (lf 1423205656265465884) (lf 1423205656265465884)) (lf 16712114419) (lf 927820693310341136)) (node (node (lf 14429642899) (lf 14965997580) (lf 14429642899) (lf 14429642899)) (node (lf 5302231057) (lf 990873288056471572) (lf 5302231057) (lf 5302231057)) (lf 140754468946140) (lf 819738701508034584)) (node (node (lf 1826971) (lf 12818513980) (lf 1826971) (lf 1826971)) (node (lf 1810525) (lf 1098976173398392882) (lf 1810525) (lf 1810525)) (lf 3424537) (lf 9150449837458353291292)) (node (node (lf 11289920813158002606098) (lf 8117233999950018412552) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 13282196226605860028456) (lf 134148204101692) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3440993) (lf 1080959575597350958)))) (node (node (node (node (lf 155655) (lf 1080963973644025910) (lf 155655) (lf 155655)) (node (lf 101717107957927) (lf 828737104132898824) (lf 101717107957927) (lf 101717107957927)) (lf 13429788193594314408012) (lf 3539313)) (node (node (lf 1140957193) (lf 9150548944137946316878) (lf 1140957193) (lf 1140957193)) (node (lf 1630279) (lf 127550328864780) (lf 1630279) (lf 1630279)) (lf 16577650871) (lf 963849490866470928)) (node (node (lf 828746454143238280) (lf 1044957719029415956) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16309248211) (lf 828753594928267302) (lf 16309248211) (lf 16309248211)) (lf 2105473) (lf 1116976278525280280)) (node (node (lf 10805780625) (lf 1099000918181838922) (lf 10805780625) (lf 10805780625)) (node (lf 778331) (lf 1044936275599523896) (lf 778331) (lf 778331)) (lf 3326265) (lf 9150666010240467468316))) (node (node (node (lf 10134560903) (lf 927843784262795322) (lf 10134560903) (lf 10134560903)) (node (lf 66524279136297) (lf 74774039166984) (lf 66524279136297) (lf 66524279136297)) (lf 7584211049) (lf 3359103)) (node (node (lf 7748434236364146507923) (lf 1135039055815114848) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1663051) (lf 81367887331348) (lf 1663051) (lf 1663051)) (lf 1121531563521933496) (lf 9150666003643397701648)) (node (node (lf 1286173) (lf 1004423674323501094) (lf 1286173) (lf 1286173)) (node (lf 48934106488855) (lf 101159096746026) (lf 48934106488855) (lf 48934106488855)) (lf 1157563659344281792) (lf 819740897712603164)) (node (node (lf 126455515504774) (lf 7248535640) (lf 126455515504774) (lf 126455515504774)) (node (lf 1925351) (lf 101162318233656) (lf 1925351) (lf 1925351)) (lf 3227975) (lf 1080969471201902632))) (node (node (node (lf 83572548509830) (lf 1116998268757835840) (lf 83572548509830) (lf 83572548509830)) (node (lf 33539064487979) (lf 101158828195852) (lf 33539064487979) (lf 33539064487979)) (lf 16577880243) (lf 684626314640162832)) (node (node (lf 1253525) (lf 74774039224328) (lf 1253525) (lf 1253525)) (node (lf 59929625468941) (lf 828743699323617300) (lf 59929625468941) (lf 59929625468941)) (lf 68727732084845) (lf 83567984312344)) (node (node (lf 270359) (lf 1098976173398679602) (lf 270359) (lf 270359)) (node (lf 1549304248956297240) (lf 828760191998033970) (lf 1549304248956297240) (lf 1549304248956297240)) (lf 3244301) (lf 9297978754052024352796)) (node (node (lf 11745419407) (lf 74769609359368) (lf 11745419407) (lf 11745419407)) (node (lf 16040911015) (lf 115454627168316) (lf 16040911015) (lf 16040911015)) (lf 3342675) (lf 136347495694376))) (node (node (node (lf 9887797112474236461060) (lf 1117005965339246668) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 516143) (lf 1044936275599491084) (lf 516143) (lf 516143)) (lf 16980582645) (lf 783705505100316688)) (node (node (lf 7896026202252887867526) (lf 7248535564) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 7584096333) (lf 891794097328144404) (lf 7584096333) (lf 7584096333)) (lf 115457138689183988937637950) (lf 7084387477402337886232)) (node (node (lf 1564815) (lf 127558314950716) (lf 1564815) (lf 1564815)) (node (lf 68725718605901) (lf 8560235103986494619698) (lf 68725718605901) (lf 68725718605901)) (lf 3359007) (lf 981870486714155036)) (node (node (lf 16308953267) (lf 747672308961034248) (lf 16308953267) (lf 16308953267)) (node (lf 16712081641) (lf 1098993765584830546) (lf 16712081641) (lf 16712081641)) (lf 3162467) (lf 1080959575597514798)))) (node (node (node (node (lf 1138823) (lf 864793388137316410) (lf 1138823) (lf 1138823)) (node (lf 100617327796375) (lf 9002839845076273135624) (lf 100617327796375) (lf 100617327796375)) (lf 7449960495) (lf 3277173)) (node (node (lf 87970662170760) (lf 1135020364117311566) (lf 87970662170760) (lf 87970662170760)) (node (lf 12027736546106338197510) (lf 120953527566348) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 66528306077753) (lf 1134986279256686608)) (node (node (lf 6107144219) (lf 1098983322371915796) (lf 6107144219) (lf 6107144219)) (node (lf 1089990970954113170) (lf 891803990382575654) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 8658034801) (lf 8855364980474223640600)) (node (node (lf 319523) (lf 1004423677276291154) (lf 319523) (lf 319523)) (node (lf 1827031) (lf 8117459206319666413624) (lf 1827031) (lf 1827031)) (lf 3244349) (lf 864791188308672552))) (node (node (node (lf 13356032135) (lf 9298140900131284402234) (lf 13356032135) (lf 13356032135)) (node (lf 66524816023577) (lf 1098953083654602760) (lf 66524816023577) (lf 66524816023577)) (lf 16175194345) (lf 3506559)) (node (node (lf 10182728842672787832836) (lf 122604673400840) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 129207314768011) (lf 81371108556820) (lf 129207314768011) (lf 129207314768011)) (lf 8389615675) (lf 6862891440528599253016)) (node (node (lf 33537050976269) (lf 1099000915765919782) (lf 33537050976269) (lf 33537050976269)) (node (lf 1108007568553951430) (lf 990893079265738794) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3252619) (lf 981870486713860124)) (node (node (lf 57728185999399) (lf 134155384815704) (lf 57728185999399) (lf 57728185999399)) (node (lf 7315726437) (lf 9003002001051137835064) (lf 7315726437) (lf 7315726437)) (lf 3162443) (lf 117653516156968))) (node (node (node (lf 2885787659) (lf 9298086860234290741312) (lf 2885787659) (lf 2885787659)) (node (lf 137451705688242) (lf 828760191729549324) (lf 137451705688242) (lf 137451705688242)) (lf 9224480056519836713138) (lf 6862891436130552741904)) (node (node (lf 5838675991) (lf 105014500835340) (lf 5838675991) (lf 5838675991)) (node (lf 131405532717255) (lf 828743701202665492) (lf 131405532717255) (lf 131405532717255)) (lf 68727329366077) (lf 1116976278524985368)) (node (node (lf 1319067) (lf 122607895248952) (lf 1319067) (lf 1319067)) (node (lf 121510733439179) (lf 828760195219259442) (lf 121510733439179) (lf 121510733439179)) (lf 3490065) (lf 837755299040804892)) (node (node (lf 1433745) (lf 74772696367112) (lf 1433745) (lf 1433745)) (node (lf 9076870068535266164902) (lf 127550328864828) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3211609) (lf 1135043453861691432))) (node (node (node (lf 5301723147) (lf 1117010363385823308) (lf 5301723147) (lf 5301723147)) (node (lf 1564847) (lf 115454224334860) (lf 1564847) (lf 1564847)) (lf 2023543) (lf 819734302119346192)) (node (node (lf 48932092846101) (lf 860278798225293332) (lf 48932092846101) (lf 48932092846101)) (node (lf 1513271053890732108) (lf 945837292856688660) (lf 1513271053890732108) (lf 1513271053890732108)) (lf 2105567) (lf 9297996766251510611992)) (node (node (lf 2214830097) (lf 945864779774967878) (lf 2214830097) (lf 2214830097)) (node (lf 53332555702301) (lf 97863783350322) (lf 53332555702301) (lf 53332555702301)) (lf 3375401) (lf 1134992876326453276)) (node (node (lf 1089973376620322962) (lf 74770817564680) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 8255283307) (lf 1099005860212703320) (lf 8255283307) (lf 8255283307)) (lf 3178857) (lf 9297996782744185028662)))) (node (node (node (node (lf 872488965) (lf 9150449853951027707962) (lf 872488965) (lf 872488965)) (node (lf 9076653869361651925142) (lf 990866690986704904) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16175194319) (lf 3424633)) (node (node (lf 5570453523) (lf 1117010363385905238) (lf 5570453523) (lf 5570453523)) (node (lf 13893165191) (lf 134148204101644) (lf 13893165191) (lf 13893165191)) (lf 113643749955258445950812216) (lf 9150512881256066826256)) (node (node (lf 12550643867) (lf 860285396503117862) (lf 12550643867) (lf 12550643867)) (node (lf 2007261) (lf 91266713354278) (lf 2007261) (lf 2007261)) (lf 8657969217) (lf 9298122867041077215256)) (node (node (lf 30239724216359) (lf 1098993765584724050) (lf 30239724216359) (lf 30239724216359)) (node (lf 843877) (lf 8117477220718175928376) (lf 843877) (lf 843877)) (lf 3408193) (lf 1116992771199516712))) (node (node (node (lf 9739988966106397196292) (lf 9150666026733141884986) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416639129) (lf 81367887151116) (lf 12416639129) (lf 12416639129)) (lf 7852679251) (lf 6443073571)) (node (node (lf 1243008891927830532) (lf 122604673794056) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 128657491845258) (lf 7305712375291212873748) (lf 128657491845258) (lf 128657491845258)) (lf 16980599003) (lf 7895909108658213191704)) (node (node (lf 85837127663781805736280084) (lf 14966161450) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 9076798001593970114710) (lf 120952453562410) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326211) (lf 1134992876326158364)) (node (node (lf 1333122668064743462) (lf 1098999263142862940) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 7047274567) (lf 945864778902454332) (lf 7047274567) (lf 7047274567)) (lf 3211601) (lf 138546787221544))) (node (node (node (lf 13624369291) (lf 1116998268757999680) (lf 13624369291) (lf 13624369291)) (node (lf 68723839311931) (lf 990889780730806284) (lf 68723839311931) (lf 68723839311931)) (lf 1675407239156768882) (lf 9150287701274697891856)) (node (node (lf 10268893319) (lf 105015708942348) (lf 10268893319) (lf 10268893319)) (node (lf 1071978770998018190) (lf 9002839851673342902292) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 114852675792889672121417788) (lf 783709904489005080)) (node (node (lf 1826977) (lf 105015709368376) (lf 1826977) (lf 1826977)) (node (lf 8191345281055680184474) (lf 97862440943666) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3277077) (lf 864776895462899740)) (node (node (lf 1974417) (lf 666607514460258312) (lf 1974417) (lf 1974417)) (node (lf 66527500738601) (lf 120953527566396) (lf 66527500738601) (lf 66527500738601)) (lf 3391835) (lf 9150449847353957941294))) (node (node (node (lf 13892722831) (lf 131948912312396) (lf 13892722831) (lf 13892722831)) (node (lf 96718788228421268288241696) (lf 7248248844) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 16712130803) (lf 9297996761853464100880)) (node (node (lf 84628054252196339615170568) (lf 105013293056020) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1728595) (lf 1098959680724205588) (lf 1728595) (lf 1728595)) (lf 2056415) (lf 8855301930079440338968)) (node (node (lf 4362346521) (lf 1004423676470984774) (lf 4362346521) (lf 4362346521)) (node (lf 12839492374438441861148) (lf 1044932977333436466) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3309867) (lf 9150512887853136592924)) (node (node (lf 1515669) (lf 7305712368694143107080) (lf 1515669) (lf 1515669)) (node (lf 7181262891) (lf 1098999263142969436) (lf 7181262891) (lf 7181262891)) (lf 3178861) (lf 9150449851752004452406))))) (node (node (node (node (node (lf 155653) (lf 927841585239539766) (lf 155653) (lf 155653)) (node (lf 31339772796967) (lf 9002812823478508863496) (lf 31339772796967) (lf 31339772796967)) (lf 68727060930637) (lf 3342701)) (node (node (lf 13892968591) (lf 1135043453861691468) (lf 13892968591) (lf 13892968591)) (node (lf 581699) (lf 1044950569250865164) (lf 581699) (lf 581699)) (lf 16577880247) (lf 9150449830861283524624)) (node (node (lf 101715631349897) (lf 122605479329812) (lf 101715631349897) (lf 101715631349897)) (node (lf 14698602707) (lf 828753594659717158) (lf 14698602707) (lf 14698602707)) (lf 1958111) (lf 981868287690899480)) (node (node (lf 10805813401) (lf 1099000917913403462) (lf 10805813401) (lf 10805813401)) (node (lf 138553297944732) (lf 945857082320977976) (lf 138553297944732) (lf 138553297944732)) (lf 3359031) (lf 1080949679992864796))) (node (node (node (lf 4764803079) (lf 1080966172667117626) (lf 4764803079) (lf 4764803079)) (node (lf 35737953558553) (lf 945830695786921992) (lf 35737953558553) (lf 35737953558553)) (lf 16040714415) (lf 3219847)) (node (node (lf 12013756563) (lf 1135026961187078234) (lf 12013756563) (lf 12013756563)) (node (lf 1630345) (lf 9002758786880050085908) (lf 1630345) (lf 1630345)) (lf 141303956185273) (lf 1080943082923098128)) (node (node (lf 14698111115) (lf 1004411579695415334) (lf 14698111115) (lf 14698111115)) (node (lf 48934106587207) (lf 828760191729549354) (lf 48934106587207) (lf 48934106587207)) (lf 17249018097) (lf 1134990677303361560)) (node (node (lf 127005875364007) (lf 127550328922200) (lf 127005875364007) (lf 127005875364007)) (node (lf 942187) (lf 9002956965054864048184) (lf 942187) (lf 942187)) (lf 3547567) (lf 1135009369000722472))) (node (node (node (lf 9731907719) (lf 981890277923455040) (lf 9731907719) (lf 9731907719)) (node (lf 16711622809) (lf 828753594659684364) (lf 16711622809) (lf 16711622809)) (lf 16846332147) (lf 684626313297985552)) (node (node (lf 1220755) (lf 1044909887320743944) (lf 1220755) (lf 1220755)) (node (lf 7315628109) (lf 8560090972305744085012) (lf 7315628109) (lf 7315628109)) (lf 16846250171) (lf 819738698689347608)) (node (node (lf 120957017759898) (lf 97863783145522) (lf 120957017759898) (lf 120957017759898)) (node (lf 1549304248956297302) (lf 134148203937834) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 3326217) (lf 7084369465202851627036)) (node (node (lf 1433647) (lf 134155384815724) (lf 1433647) (lf 1433647)) (node (lf 16577798375) (lf 1098987168514752572) (lf 16577798375) (lf 16577798375)) (lf 3195219) (lf 1117010363385823272))) (node (node (node (lf 9887797105876965343236) (lf 963883575726948428) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 532543) (lf 945857082320945164) (lf 532543) (lf 532543)) (lf 16980549875) (lf 79171279978512)) (node (node (lf 12282159239) (lf 120952655151116) (lf 12282159239) (lf 12282159239)) (node (lf 7584096335) (lf 1044916484390223892) (lf 7584096335) (lf 7584096335)) (lf 139105000128732) (lf 8855256894083166552088)) (node (node (lf 1237135) (lf 6376063036) (lf 1237135) (lf 1237135)) (node (lf 53332555817037) (lf 891810590002561074) (lf 53332555817037) (lf 53332555817037)) (lf 3490073) (lf 9298023790048298139676)) (node (node (lf 11289920815357025861650) (lf 666607518889443336) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 136905372803303) (lf 108858899628102) (lf 136905372803303) (lf 136905372803303)) (lf 3490145) (lf 927837187193028654)))) (node (node (node (node (lf 155659) (lf 1116992771199860790) (lf 155659) (lf 155659)) (node (lf 101717107859607) (lf 8117396129536604045320) (lf 101717107859607) (lf 101717107859607)) (lf 13429788191944845590604) (lf 3178869)) (node (node (lf 10035172900632860393480) (lf 981897974907617358) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 56630687948871) (lf 7248478220) (lf 56630687948871) (lf 56630687948871)) (lf 2039929) (lf 79171280273424)) (node (node (lf 828750302635278472) (lf 105013293449236) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 14698569875) (lf 828753596807315494) (lf 14698569875) (lf 14698569875)) (lf 8658067577) (lf 1134990677303197720)) (node (node (lf 12953329817) (lf 115455096979538) (lf 12953329817) (lf 12953329817)) (node (lf 778327) (lf 101162318004280) (lf 778327) (lf 778327)) (lf 3359035) (lf 9298239962830412316700))) (node (node (node (lf 11208302727) (lf 9150512904345811009594) (lf 11208302727) (lf 11208302727)) (node (lf 66524279136281) (lf 990866692060708872) (lf 66524279136281) (lf 66524279136281)) (lf 7584194665) (lf 3383707)) (node (node (lf 1220629) (lf 1135043453861691488) (lf 1220629) (lf 1220629)) (node (lf 99740291179273090748661770) (lf 909808493555695636) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1153058410315186360) (lf 9298239956233342550032)) (node (node (lf 15944730714125) (lf 1044926379995160614) (lf 15944730714125) (lf 15944730714125)) (node (lf 65426780905495) (lf 891813885987192874) (lf 65426780905495) (lf 65426780905495)) (lf 3162371) (lf 837755296490520604)) (node (node (lf 126456052375686) (lf 14966161496) (lf 126456052375686) (lf 126456052375686)) (node (lf 1990887) (lf 1098979471933505592) (lf 1990887) (lf 1990887)) (lf 3260743) (lf 1116998268757737512))) (node (node (node (lf 1138699) (lf 1135012667535753280) (lf 1138699) (lf 1138699)) (node (lf 94905178124558541550665754) (lf 5905924108) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16846315731) (lf 8855121781696298680336)) (node (node (lf 1286293) (lf 1098953083654496264) (lf 1286293) (lf 1286293)) (node (lf 5302214727) (lf 7305739396888977145876) (lf 5302214727) (lf 5302214727)) (lf 68727732084829) (lf 963853888912687128)) (node (node (lf 221199) (lf 1004411580903374904) (lf 221199) (lf 221199)) (node (lf 51133398278219) (lf 7305739413381651562546) (lf 51133398278219) (lf 51133398278219)) (lf 3260685) (lf 7084387479601361141788)) (node (node (lf 16040452263) (lf 801715503818178568) (lf 16040452263) (lf 16040452263)) (node (lf 16577781959) (lf 1044950569250865212) (lf 16577781959) (lf 16577781959)) (lf 3359063) (lf 138546787385384))) (node (node (node (lf 1140973575) (lf 1135020364117164108) (lf 1140973575) (lf 1140973575)) (node (lf 1581247) (lf 101162317971468) (lf 1581247) (lf 1581247)) (lf 16980582645) (lf 7600842263873569800208)) (node (node (lf 1253401) (lf 14966161420) (lf 1253401) (lf 1253401)) (node (lf 6510190609) (lf 9002902902068126203924) (lf 6510190609) (lf 6510190609)) (lf 2105595) (lf 837753098675372056)) (node (node (lf 1826959) (lf 12818677820) (lf 1826959) (lf 1826959)) (node (lf 51133398229021) (lf 945853785531105330) (lf 51133398229021) (lf 51133398229021)) (lf 3490079) (lf 85768350040092)) (node (node (lf 12550824083) (lf 747672312182259720) (lf 12550824083) (lf 12550824083)) (node (lf 136355549880550) (lf 1044956066809086040) (lf 136355549880550) (lf 136355549880550)) (lf 3195235) (lf 1116988373153349678)))) (node (node (node (node (lf 1204359) (lf 7600923351756606799930) (lf 1204359) (lf 1204359)) (node (lf 135801968418983) (lf 891787497708158984) (lf 135801968418983) (lf 135801968418983)) (lf 7449731119) (lf 3309941)) (node (node (lf 1204243) (lf 9150666037728258162766) (lf 1204243) (lf 1204243)) (node (lf 12027736550504384708614) (lf 1098999263142838284) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 66528305946681) (lf 7896134284241535614992)) (node (node (lf 6107389979) (lf 1098959680724262932) (lf 6107389979) (lf 6107389979)) (node (lf 1810643) (lf 91265371176998) (lf 1810643) (lf 1810643)) (lf 8658034785) (lf 9150512885654113337368)) (node (node (lf 352291) (lf 1044950569250971730) (lf 352291) (lf 352291)) (node (lf 1827023) (lf 8560181064089500958776) (lf 1827023) (lf 1827023)) (lf 3326269) (lf 100060658843688))) (node (node (node (lf 7305658333200028598407) (lf 1080966172667281466) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 66524279021593) (lf 81366679191564) (lf 66524279021593) (lf 66524279021593)) (lf 17248952553) (lf 3539327)) (node (node (lf 1243008891927830546) (lf 1004384089891045384) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 128657491869899) (lf 1098959680723828756) (lf 128657491869899) (lf 128657491869899)) (lf 8255135803) (lf 7084252369413516525592)) (node (node (lf 51129237020685) (lf 12818513962) (lf 51129237020685) (lf 51129237020685)) (node (lf 999917328870719638) (lf 1044936275599491114) (lf 999917328870719638) (lf 999917328870719638)) (lf 3260675) (lf 85768349745180)) (node (node (lf 57727112241161) (lf 1044957723861254236) (lf 57727112241161) (lf 57727112241161)) (node (lf 7852597349) (lf 1044936275868319800) (lf 7852597349) (lf 7852597349)) (lf 3195211) (lf 6443073576))) (node (node (node (lf 5033271307) (lf 963875879816708160) (lf 5033271307) (lf 5033271307)) (node (lf 1126004372998078618) (lf 97860561813516) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 2007157) (lf 7084252365015470014480)) (node (node (lf 3691175943) (lf 122606686879756) (lf 3691175943) (lf 3691175943)) (node (lf 1071978770998051014) (lf 8117396136133673811988) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 68727329235005) (lf 1134990677302902808)) (node (node (lf 1319063) (lf 1004423675531460664) (lf 1319063) (lf 1319063)) (node (lf 121510733373595) (lf 9002839868166017318962) (lf 121510733373595) (lf 121510733373595)) (lf 3178773) (lf 8855274910680699322396)) (node (node (lf 1974447) (lf 990866690986311688) (lf 1974447) (lf 1974447)) (node (lf 1908841) (lf 7248478268) (lf 1908841) (lf 1908841)) (lf 3277145) (lf 837765193303277614))) (node (node (node (lf 5301723143) (lf 1135024762163740748) (lf 5301723143) (lf 5301723143)) (node (lf 1581121) (lf 5906071564) (lf 1581121) (lf 1581121)) (lf 8121147479) (lf 7084387473004291375120)) (node (node (lf 48932092846089) (lf 1004393986301149204) (lf 48932092846089) (lf 48932092846089)) (node (lf 1513262256589733904) (lf 990873288056700948) (lf 1513262256589733904) (lf 1513262256589733904)) (lf 2105535) (lf 864774696439644184)) (node (node (lf 4362346525) (lf 1004418178912763974) (lf 4362346525) (lf 4362346525)) (node (lf 68725987057693) (lf 1098976173398622258) (lf 68725987057693) (lf 68725987057693)) (lf 3424553) (lf 7896134290838605381660)) (node (node (lf 1515699) (lf 74774038790152) (lf 1515699) (lf 1515699)) (node (lf 7315742795) (lf 134148204101720) (lf 7315742795) (lf 7315742795)) (lf 3211625) (lf 864791189114060854)))) (node (node (node (node (lf 1409359877) (lf 9298023806540972556346) (lf 1409359877) (lf 1409359877)) (node (lf 9076653869361651826838) (lf 1044909887320457224) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16040943823) (lf 3449251)) (node (node (lf 12013707411) (lf 1135024762163822678) (lf 12013707411) (lf 12013707411)) (node (lf 15503909063) (lf 6567788569145960087572) (lf 15503909063) (lf 15503909063)) (lf 113643491687329514818043960) (lf 963849491537641488)) (node (node (lf 14698127515) (lf 1004400584578973734) (lf 14698127515) (lf 14698127515)) (node (lf 1810581) (lf 1098969576328855590) (lf 1810581) (lf 1810581)) (lf 8657838145) (lf 9150566928849641881624)) (node (node (lf 30239321546759) (lf 1099000918718709842) (lf 30239321546759) (lf 30239321546759)) (node (lf 876645) (lf 909828287046959160) (lf 876645) (lf 876645)) (lf 3440961) (lf 1135007169977434152))) (node (node (node (lf 9740061023700435124228) (lf 9298239979323086733370) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16711622839) (lf 81369766199308) (lf 16711622839) (lf 16711622839)) (lf 7852679219) (lf 6443073603)) (node (node (lf 10268876947) (lf 1004411577682149384) (lf 10268876947) (lf 10268876947)) (node (lf 7315497035) (lf 7453286327881157722132) (lf 7315497035) (lf 7315497035)) (lf 16980598971) (lf 702645111196188696)) (node (node (lf 85837127663781805736280076) (lf 1004411580500721714) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 66526963769431) (lf 134148203708458) (lf 66526963769431) (lf 66526963769431)) (lf 3350935) (lf 6862972507520915324956)) (node (node (lf 10920940896786378440712) (lf 1099000919389798492) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 7047274535) (lf 108857557303356) (lf 7047274535) (lf 7047274535)) (lf 3244369) (lf 113256140750888))) (node (node (node (lf 111061010333835) (lf 1135012667535917120) (lf 111061010333835) (lf 111061010333835)) (node (lf 68723570860061) (lf 1098976173398310924) (lf 68723570860061) (lf 68723570860061)) (lf 1675405039932162148) (lf 9297861653864642740240)) (node (node (lf 12282175639) (lf 14965768204) (lf 12282175639) (lf 12282175639)) (node (lf 8781650092016033906830) (lf 891794094777925652) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1153060609606975708) (lf 9150368770466037219352)) (node (node (lf 1269911) (lf 101162318291000) (lf 1269911) (lf 1269911)) (node (lf 9224371956933029675162) (lf 990889780730888242) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3293461) (lf 7600923335263932383260)) (node (node (lf 131954281660560) (lf 6567707497755597504520) (lf 131954281660560) (lf 131954281660560)) (node (lf 66528037642281) (lf 1098999263142838332) (lf 66528037642281) (lf 66528037642281)) (lf 3195229) (lf 927837185985052718))) (node (node (node (lf 11745222795) (lf 136347495694412) (lf 11745222795) (lf 11745222795)) (node (lf 11806492703664705601568) (lf 134148203708428) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 16712130791) (lf 864770298393133072)) (node (node (lf 84628054252200188107210760) (lf 1004411578487455764) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12470512453668972421186) (lf 990873289130475540) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 2056383) (lf 9150449835259330035736)) (node (node (lf 6509830169) (lf 1044943972181205062) (lf 6509830169) (lf 6509830169)) (node (lf 12839492374438441746460) (lf 9003056040948131495986) (lf 12839492374438441746460) (lf 12839492374438441746460)) (lf 3359023) (lf 9298086840443081441308)) (node (node (lf 2007225) (lf 7748434226463977652232) (lf 2007225) (lf 2007225)) (node (lf 16040943819) (lf 1099005860212736104) (lf 16040943819) (lf 16040943819)) (lf 3195245) (lf 9298023804341949300790))))) (node (node (node (node (node (lf 548869) (lf 963870382258569270) (lf 548869) (lf 548869)) (node (lf 93696104730989123407855638) (lf 828737102253850632) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 13429788193594314408036) (lf 3285391)) (node (node (lf 1187857) (lf 963883576398102606) (lf 1187857) (lf 1187857)) (node (lf 614467) (lf 1098993765584617484) (lf 614467) (lf 614467)) (lf 16577781975) (lf 9298023783451228373008)) (node (node (lf 720660063086346376) (lf 1004423673115541524) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 16309215443) (lf 6789203551122010554406) (lf 16309215443) (lf 16309215443)) (lf 1958079) (lf 83569326784536)) (node (node (lf 10805813393) (lf 122609103208522) (lf 10805813393) (lf 10805813393)) (node (lf 1826911) (lf 101160975827000) (lf 1826911) (lf 1826911)) (lf 3424567) (lf 1116978477548699676))) (node (node (node (lf 4765048839) (lf 1116994970222952506) (lf 4765048839) (lf 4765048839)) (node (lf 66524816023607) (lf 9002956938666584981512) (lf 66524816023607) (lf 66524816023607)) (lf 1974385) (lf 3391869)) (node (node (lf 14161240211) (lf 9298276025712291807322) (lf 14161240211) (lf 14161240211)) (node (lf 1908873) (lf 801722100888190996) (lf 1908873) (lf 1908873)) (lf 1153058410315284712) (lf 1116971880478933008)) (node (node (lf 14698373275) (lf 1004418176765280294) (lf 14698373275) (lf 14698373275)) (node (lf 48934106587159) (lf 97860561813546) (lf 48934106587159) (lf 48934106587159)) (lf 17249018049) (lf 9150666008041444212760)) (node (node (lf 100067236438150) (lf 127558314950744) (lf 100067236438150) (lf 100067236438150)) (node (lf 942115) (lf 990893079266000952) (lf 942115) (lf 942115)) (lf 3162439) (lf 105558217064488))) (node (node (node (lf 10268778631) (lf 105559559340096) (lf 10268778631) (lf 10268778631)) (node (lf 1116998273120780440) (lf 1044926379994693644) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 16443662515) (lf 7600743184681767469072)) (node (node (lf 10537345173) (lf 1044957718224109576) (lf 10537345173) (lf 10537345173)) (node (lf 6241755149) (lf 801722104780570644) (lf 6241755149) (lf 6241755149)) (lf 16846119099) (lf 837753097467265048)) (node (node (lf 120956816408724) (lf 97863783407666) (lf 120956816408724) (lf 120956816408724)) (node (lf 1549291054346977304) (lf 120953527566378) (lf 1549291054346977304) (lf 1549291054346977304)) (lf 3178765) (lf 819740899189112860)) (node (node (lf 25841409253391) (lf 666607512983797768) (lf 25841409253391) (lf 25841409253391)) (node (lf 15638257863) (lf 1044946171204288572) (lf 15638257863) (lf 15638257863)) (lf 3277139) (lf 119853210615848))) (node (node (node (lf 9887797112474236461066) (lf 113256140750924) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 516155) (lf 101160975794188) (lf 516155) (lf 516155)) (lf 16980549875) (lf 1080943082922639376)) (node (node (lf 14429642887) (lf 122610311200780) (lf 14429642887) (lf 14429642887)) (node (lf 6510206993) (lf 81371108704276) (lf 6510206993) (lf 6510206993)) (lf 140754468896988) (lf 9150404799263056248856)) (node (node (lf 1564823) (lf 120952655151164) (lf 1564823) (lf 1564823)) (node (lf 68725987057755) (lf 9002902918560800620594) (lf 68725987057755) (lf 68725987057755)) (lf 3375389) (lf 927827290380402716)) (node (node (lf 12550856883) (lf 9002677715489687502856) (lf 12550856883) (lf 12550856883)) (node (lf 16175145191) (lf 1098987168515063878) (lf 16175145191) (lf 16175145191)) (lf 3514795) (lf 963865984212058158)))) (node (node (node (node (lf 286739) (lf 9150666024534118629430) (lf 286739) (lf 286739)) (node (lf 135802102669479) (lf 8560117987306438590472) (lf 135802102669479) (lf 135802102669479)) (lf 13429788193594314358860) (lf 3195253)) (node (node (lf 9731956873) (lf 1080977167783559246) (lf 9731956873) (lf 9731956873)) (node (lf 12027736550504854511682) (lf 134148203937804) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 66528440393817) (lf 1080943082922934288)) (node (node (lf 828750302635262088) (lf 81371108990996) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 16309182611) (lf 8560118003799113007142) (lf 16309182611) (lf 16309182611)) (lf 8658067569) (lf 7896134288639582126104)) (node (node (lf 12953329809) (lf 122609640079442) (lf 12953329809) (lf 12953329809)) (node (lf 778319) (lf 1098979471933276216) (lf 778319) (lf 778319)) (lf 3391803) (lf 9298275991627431346204))) (node (node (node (lf 13355786375) (lf 9298086856935755857978) (lf 13355786375) (lf 13355786375)) (node (lf 35737953443865) (lf 1044909887589253128) (lf 35737953443865) (lf 35737953443865)) (lf 8657969261) (lf 3408255)) (node (node (lf 15944596496389) (lf 12818677855) (lf 15944596496389) (lf 15944596496389)) (node (lf 129207314800843) (lf 990873288056324116) (lf 129207314800843) (lf 129207314800843)) (lf 1153058410180968632) (lf 9298275985030361579536)) (node (node (lf 33537051025421) (lf 105014501408806) (lf 33537051025421) (lf 33537051025421)) (node (lf 103367511432038939215151126) (lf 909828284765110314) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3187075) (lf 864776894657396764)) (node (node (lf 1035927981531652230) (lf 134153237332056) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1990891) (lf 8560280143281303289912) (lf 1990891) (lf 1990891)) (lf 3293511) (lf 1135012667535654952))) (node (node (node (lf 1006739467) (lf 927847082797678656) (lf 1006739467) (lf 1006739467)) (node (lf 94905178124558541550600218) (lf 7248101388) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 16846315699) (lf 9150269686876188377104)) (node (node (lf 1237015) (lf 1099000913752653832) (lf 1237015) (lf 1237015)) (node (lf 7449731143) (lf 7453313349478921994260) (lf 7449731143) (lf 7449731143)) (lf 70926889558125) (lf 83569326489624)) (node (node (lf 188431) (lf 1004418177973239864) (lf 188431) (lf 188431)) (node (lf 67626206978131) (lf 828760193877082162) (lf 67626206978131) (lf 67626206978131)) (lf 3293453) (lf 837755297698627612)) (node (node (lf 1071961176664227982) (lf 828737101985054728) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16577781927) (lf 115455969345596) (lf 16577781927) (lf 16577781927)) (lf 3424599) (lf 1117024657037197352))) (node (node (node (lf 3154255887) (lf 117654187327564) (lf 3154255887) (lf 3154255887)) (node (lf 1564859) (lf 1098979471933243404) (lf 1564859) (lf 1564859)) (lf 2040053) (lf 783705506442493968)) (node (node (lf 31337759285257) (lf 134148203995148) (lf 31337759285257) (lf 31337759285257)) (node (lf 7583932433) (lf 909808495837659156) (lf 7583932433) (lf 7583932433)) (lf 2105591) (lf 8855274908481676066840)) (node (node (lf 8191210140627507527822) (lf 14966161468) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 68725718605853) (lf 990889780731117618) (lf 68725718605853) (lf 68725718605853)) (lf 3162407) (lf 1080949679992700956)) (node (node (lf 16308986035) (lf 9002758780282980319240) (lf 16308986035) (lf 16308986035)) (node (lf 1925227) (lf 1098999263142838360) (lf 1925227) (lf 1925227)) (lf 3309923) (lf 837769591349788726)))) (node (node (node (node (lf 1204363) (lf 864793389479493690) (lf 1204363) (lf 1204363)) (node (lf 7010591510958326464662) (lf 945830694041911304) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16175194347) (lf 3252619)) (node (node (lf 3422724115) (lf 981902372954128470) (lf 3422724115) (lf 3422724115)) (node (lf 14430101703) (lf 127550597431308) (lf 14430101703) (lf 14430101703)) (lf 66527500640313) (lf 927820694518611984)) (node (node (lf 10537361555) (lf 1099000914557960212) (lf 10537361555) (lf 10537361555)) (node (lf 2007251) (lf 990883183661121574) (lf 2007251) (lf 2007251)) (lf 8658034753) (lf 8855401009271242670104)) (node (node (lf 417827) (lf 1044957723190165586) (lf 417827) (lf 417827)) (node (lf 6510321753) (lf 891813888537444408) (lf 6510321753) (lf 6510321753)) (lf 3350935) (lf 100062001020968))) (node (node (node (lf 1122313) (lf 1116994970223116346) (lf 1122313) (lf 1122313)) (node (lf 11511308769138242289688) (lf 801722100888010764) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 140753663541480) (lf 85767007526940)) (node (node (lf 1243006692703223812) (lf 1004393985495842824) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 119860593516682) (lf 6789203541226405904404) (lf 119860593516682) (lf 119860593516682)) (lf 16980599027) (lf 702645109854011416)) (node (node (lf 51131384569877) (lf 14965997610) (lf 51131384569877) (lf 51131384569877)) (node (lf 1108007568553951382) (lf 101162317971498) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3285391) (lf 1080949679992406044)) (node (node (lf 57728185999369) (lf 120953527591004) (lf 57728185999369) (lf 57728185999369)) (node (lf 7852630117) (lf 9003056044246666379320) (lf 7852630117) (lf 7852630117)) (lf 3359055) (lf 131948912148520))) (node (node (node (lf 5033517067) (lf 9150548936441364922432) (lf 5033517067) (lf 5033517067)) (node (lf 137451705688218) (lf 945853783786012684) (lf 137451705688218) (lf 137451705688218)) (lf 68727597867123) (lf 702640711807500304)) (node (node (lf 5838921751) (lf 14965620748) (lf 5838921751) (lf 5838921751)) (node (lf 999912930287337614) (lf 8560117993903508357140) (lf 999912930287337614) (lf 999912930287337614)) (lf 68726792364093) (lf 783709903146827800)) (node (node (lf 1319055) (lf 1044936275599810616) (lf 1319055) (lf 1319055)) (node (lf 120410684874907) (lf 891810587452342322) (lf 120410684874907) (lf 120410684874907)) (lf 3195157) (lf 9150422815860589019164)) (node (node (lf 1581201) (lf 1044909887320064008) (lf 1581201) (lf 1581201)) (node (lf 66527500754985) (lf 134148203937852) (lf 66527500754985) (lf 66527500754985)) (lf 3293529) (lf 9150422825756193669166))) (node (node (node (lf 5301985295) (lf 119853210615884) (lf 5301985295) (lf 5301985295)) (node (lf 11806208975238779568160) (lf 120952453562380) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 8121147447) (lf 837748700628860944)) (node (node (lf 84626873552489231146975240) (lf 122605478952980) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1513271052682756112) (lf 1044916484390453268) (lf 1513271052682756112) (lf 1513271052682756112)) (lf 2056439) (lf 7896071238244798824472)) (node (node (lf 6509830173) (lf 108858027212870) (lf 6509830173) (lf 6509830173)) (node (lf 68725718491165) (lf 8560280139982768406578) (lf 68725718491165) (lf 68725718491165)) (lf 3457321) (lf 927827291588378652)) (node (node (lf 1466517) (lf 1098953083654062088) (lf 1466517) (lf 1466517)) (node (lf 7315742763) (lf 1044956067077619804) (lf 7315742763) (lf 7315742763)) (lf 3260777) (lf 864791190456238134)))) (node (node (node (node (lf 1409392645) (lf 927843783054819386) (lf 1409392645) (lf 1409392645)) (node (lf 9076653868811560468630) (lf 74774038937608) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16040943791) (lf 3506553)) (node (node (lf 14161191059) (lf 9150666042126304673878) (lf 14161191059) (lf 14161191059)) (node (lf 14430036103) (lf 6789149498030877360148) (lf 14430036103) (lf 14430036103)) (lf 113643749955258445145505848) (lf 8855401004873196158992)) (node (node (lf 12550627475) (lf 860288695038050342) (lf 12550627475) (lf 12550627475)) (node (lf 2007189) (lf 1044926380263669798) (lf 2007189) (lf 2007189)) (lf 17249050873) (lf 9298140881439586730008)) (node (node (lf 56628540153895) (lf 120959097602136) (lf 56628540153895) (lf 56628540153895)) (node (lf 942181) (lf 8117513249515194957880) (lf 942181) (lf 942181)) (lf 3473729) (lf 864793387331960872))) (node (node (node (lf 9740061028098481635332) (lf 9298276008120105762874) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 106115288719513) (lf 1044916484389896204) (lf 106115288719513) (lf 106115288719513)) (lf 8255332435) (lf 131948912312355)) (node (node (lf 10268876947) (lf 945830694914506760) (lf 10268876947) (lf 10268876947)) (node (lf 5167996941) (lf 7748434233061047418900) (lf 5167996941) (lf 5167996941)) (lf 16846315739) (lf 8855139800492854706200)) (node (node (lf 87971467575444) (lf 1004418177570586674) (lf 87971467575444) (lf 87971467575444)) (node (lf 53332287348761) (lf 108858899480618) (lf 53332287348761) (lf 53332287348761)) (lf 3211529) (lf 783712102170083356)) (node (node (lf 10994736881380318601250) (lf 127558314983528) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 7449927751) (lf 990900775847247932) (lf 7449927751) (lf 7449927751)) (lf 3260753) (lf 1080977167783411752))) (node (node (node (lf 15944059559947) (lf 9150666030031676768320) (lf 15944059559947) (lf 15944059559947)) (node (lf 68723839311901) (lf 101159096745996) (lf 68723839311901) (lf 68723839311901)) (lf 1675407238955417700) (lf 864770297587630096)) (node (node (lf 14429659287) (lf 122608834625548) (lf 14429659287) (lf 14429659287)) (node (lf 6510207053) (lf 945837291111677972) (lf 6510207053) (lf 6510207053)) (lf 140754468946164) (lf 7084369463003828371480)) (node (node (lf 1269903) (lf 1099000916973879352) (lf 1269903) (lf 1269903)) (node (lf 9224371956933029609626) (lf 1044932977064640562) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3326229) (lf 864776896805077020)) (node (node (lf 1466419) (lf 6789068426640514777096) (lf 1466419) (lf 1466419)) (node (lf 13282196226605860044900) (lf 127550597431356) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3244381) (lf 963865983540887598))) (node (node (node (lf 13892706443) (lf 138546787385420) (lf 13892706443) (lf 13892706443)) (node (lf 11806492703664705568800) (lf 1044943972181000204) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 16712130775) (lf 7600923328666862616592)) (node (node (lf 84628054252200188107194376) (lf 945837291984273428) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12470404365078690807826) (lf 1044916484659019796) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 2023663) (lf 9298023787849274884120)) (node (node (lf 4362346513) (lf 1044957722384859206) (lf 4362346513) (lf 4362346513)) (node (lf 16980353243) (lf 1098976173398786098) (lf 16980353243) (lf 16980353243)) (lf 3162419) (lf 963856088607408156)) (node (node (lf 2007189) (lf 801715506368626696) (lf 2007189) (lf 2007189)) (lf 16846250187) (lf 3244397) (lf 927841584031563830))))))
set_option maxRecDepth 524288 in
private def p17963 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x322e27784f709c532262068c878aa21812642c4c104aa112e2258508898b131412b4c838222096409e4bff84be2ffa640c4ff039d31fe259824e98fb14c42fe4c7b84f6159407e4c79980a087263bc0dd043531d623284dc98ab055c0b281069883037410e4c3d805a06aa61ac3c90355309e2a9827c983b034c07e4bff8a2209f2373c15f01251b1614b82db0c6b13fc19c45538aa61682305c5970c1515962b285a0839310540e445358c0e14d2319c0b9001a01a2318c165021918be014802b02dd030e06180188a7314e42b5462d8056085a2f8c1510be118a620d82da8c4f004c0254625883610da311c297067118760cb8c408c2f08ac61a440b8682102a304c01d187917d61db8c1c80f30e4403c44b98972309a2f3c26b18a9178636286e68b4b0a142fa41498a3e05220f0c19703c109fe132827e837f06540df41c3832a070a0e0c19503810a3e142828e852b0a1414a420984d208220d0c1930341072613581c8855b0a1c15641e5832e07922d1c26517fd09ee132827a84f3099413c427784ca09da180c28906010a46142829085270a1414942fd85120bf217fc28905fd165e2d285a28b1316942c441518bce05422b4c5e70ad1154e2f385528acb179c2b240118b2e00422cac5970b2915462cb85508a8b165c2a245838b2e160a29cc5e10a71175e2f085d68b8317842e0454f8bc2153a2e4c5e10b9115de30485768b9f18742e746138c52189a2edc6290bb5163e314858e8bdb18b42f6453b8c5a14ea2e6c62d0b9916de31685b68b1b18b42c645858c5a1612303c6070c25175630385d48bbf185c2ef45bd8c2e16f22c9c6170b25152e30b854a8ba718942e945bb8c4a16ea2f5c6230bd514b6311852c8b87188c2e144eb8c6a13aa315c62f09d517c631984ea8bdf18c427545ed8c5613aa1d4c5ed075117ae2f583a88adb17c41d4456b8bde0ea20a8c56d02a114ee2b58150802314ec00845398a72004229ac535002114b62968010849b099c126424f84ce093a1a8c38b06a10cbe1c6832e86630e3419842d1871e0b42181c28906050e661c4839898cf060c633479384de1e4a141c26d050530a628e8c28988f0fec6234c3b88a230ea611c285184530b61c88c2c981309bc60441cf84e6073a16ec39505b90d661c8835885af0e5416b42d5872a0b5216dc39505b508661388218843b09c410e421f84e2087a129c26f04a50946137825086770e4c19d433987260ce219bc393066d085e1388216843709c410d433387260cca19ac39306690d861c8836086bb0e441ae435b87220d6a1afc39106bd16ce1c985b298e7025c0f18c3f0171158e30e85628aeb18742ba45878c3a161a638c5af03c5046e08d813e98df15f42b94c6d8aba1852150c03307a20a82040c08100fa0062633c3890a3a0e62344c2eb0d1104ee0ba8259022204ea03cc12500f205ba4f1c18318cd1e4e25e82528dbf106420b83b08d9309c406e82168bc7178c30dc61d0c351b1636f87930d92089c3624793846608b43c946df846a08ac11886de8f371e6c4f181370272271a4f1c9e302662752635c3c907d91e6e4f089d1026a286a373c79b0dcd31a629084de98cf0e2428e8399185609f212ac26f04a91eb6016804a8f371eb411782250f351eb63d682290ff51b9e37386d304461bf2632c0150095318e091825698c300b40d64c5f879e0f2c28441e3832e078a62ec84b0ee209644134c5b87ee065460a4c278a42309a141c523050531662fc85438bc2150a62bc3c90351315603781c884af09bc12b4c5398963142211c423083e0ec2628c19500a6070a627cc4f01ea03c451c4c4f94ce03bc51e4c4d87ee06540298c430386312e2e38546989313dc27684ac988f065402b81c28abb17842ae4c45886a10cc284455f8b2e157a601c3d11805310e0298c1a98330edc60c4c41887a025c05b81e3187f15fc2aa4c3d81e202da2bfc6230afd043e03d80928217042c0aa810e987702a4189420784d2081a614c265185130e608e8119056d1a2617882e50d1115f6316857c986f05640b58092986b11dc0a74c33897212dc1d84c3187fe0ad425f83b0985f09b41414c2d897e0c2c1ae4c2b8b4217962f385e49853060c13f414f84d2066c20881c9029e0822613c4170a11052623584e0828f051c0a98148982b0ea460a840c984b08bc11487f498470f0401382948a7f047c00c44af8c4a14fa255c4af09de12aa610c52109b9307e2e6862d0ac1307626882cb0819306e00d82c90116019260cc4d30819305e1d48c158bf6188c2f54c1387ee10222ffc6170bfd3046269845e981f17ec204461f813202e22d9c48b01d20cda2adc6070ab5103e2d986230a8d102e069847501fa127c106c5650bce187a003c2bd000d00c61e4820d006206b21cec40f073a102a605cae903fa2b2a604c4c504a516be2bf86230c19139e1ca842505b9139627284ed09cd001e003800318150b661ca82d88b4f17842d74579981215e2297c52f0b4d171e31185788b1716a42da453d8a7a162a29bc5370b8d303600380010beb0eec14945318a6217d22d4c5310b51302e1fa82ac9813188c2fd456f8c4615ba299c5ff0a66184422f4c0781c6039c00c4c0581ca038400c40db81b6036400c4c03806606b213ec26504f921ce385887d067e21ca600c119023a0aea5ffc18304f5) (ReplayFast.packedGroup 6 0x117430686110bd617fc2fa88e8927f0e444b08993127e134c125883292770fdc679491192220c744dc893b09f613cc0ad8163072207fc4e284dd03ee095c4b781451292092c26a88329313026c0f2497f859a26fa4afc1830a3a09fc6158c6691fb0cf41ef48f587260e541de83bb11ea0a8447e49339266124c2488952926726cc24b895e9257158407e492987260e5449482a112f1242e1c9839512660a844c248e987260e541de83bb12560a844bd48df827201a22f7c61b0bdd231e61788de869b262418b8997134e0d3418f890b01e2231c152897f064a0c6c4da8393072e21bc16388e8937f009c1e082928c3f10ec698861e9313262447482c9137d34be1a1888a93130d340768d37134e140427984a7069a03b41c989888bc705f428a83990bc6127a4c4ccb710dd25ae11a840a869b23a41a689b5063a2624485896b1a71262669782bf131125ae099896a9a73007c697898900aa01a42a6855b01750d36697898900aa0b0469e834d121604d4034854d0ab634e269ec01f12160d36697898905820c644cb834d0722269c1cb88769a73007c09a80ba9a5f34bc4cb83af87260e441ca82b7056a005c1d783129a5f34e469780cb121534be0568d391a5e05a40ad89a7020e0c94152897e9a73141427984371a7234ec38382e10e4134ee16f82e50e1134e61ca871100eb1c04175871280e701cc03a852c9a6f13cc28089a7094e21ca69ac393072230ea699c0b71a6331b422f4d2d89f613cc2714d2b82b6058c1c8871d06d21b04694c0cd0285349e1c983951a5234ac4448d271a5934be69781db07260e54698869d0d160b7c34a4d3187260e5469882e705da2192698c393072a221c171886e9a5f34bc1c983951a62221c170886e9a6334bc1c9839505ca0bac43245418a961502697c393072a226444482df10e134b6173869e9a4f05b40ad8d269a5705b41c9815b072a0b941788d270d2934a60b6839302b60e54443889905d21a74693c0490125237e10d85e091ab080c0f144c791be0a8446a4127898e049c12b46eb84be09743754d258a4a12b261fc097087a02dc373cc3f03c91a9e0a986e68d431a9c3504d23876a23ca690c0b90ab6153268fc5c30aa934762e485809a3714942538d1989fe10da68bc4910689345625d83589a27116420283de9a230b2421684089a1f0b24045806a9a1b01541618064855b01541fa82ac8b4b304409986150aba187a181c3030a6e1692685c20b0359342625e84de855b0b0c1564d0780b6095a682c12304a106760c9819d033e14e213ec17504f9340e04d84410605340600681e499ff165c3104833906620e41b4875899fb181c30045918afe164267dc51704fd33e6137827104da1fbe3a387f504b21fba67bc52d0aa9304621d8c10981b0fdc2fa458b807a31641f04007859a001c2c58c0c99eb0eec1f04cf387660eec21683e118fa1022678c58b055933be28384f519db09cc1368c37086e0772675c27304da30dc0ee4ce98b4e15aa673c09b0a593396012803e99c7151c0314ce180a6019266fc3f70bd53376439886f196e1c0a66dc3fb05593366385874d8e9a200a439c32310e60cf41a087068e9b0894116884a835f1d3466381ae99af24bc66acc6d0c1124be1da892e99a70a541d183008a6f14dc2d641af835e09c41398c5705511a9e1a083430d391a86350864f067e1a9a498c38f00ee0542497c43d11e5248e27e8161062e247e18d835c835f09c413983d1006606ba48dc3eb094d24661dd828e91e7124422e48d384de09c4054845103e5207663680b68ecb02dc636845c8e9b207447988d309fa09bc27a815902c224bc491813f123204cc3a68cd3123e07f40fa893109be246c269824b0eb11d36491892f09fa09bc27a826d0e9a092c48d81f91262137c269876499a7248c27e826f09ea3354111872d0496096c48d8cd30e75335649184fd04de13d413887430496096c48d874b19a707e426f481d89fa09bc27a827104da07fc0fd81f71262247c48d8923125e137c48c84d304961fcc3d28223103933460298068999f092c628c3f718a13336220809b0601332e07980b6999310f422e4cc784e209cc662c02d034d0cbe1a0832e889f099c25985ec8897113c22544db8966136a661c127098e0d72660c51f08d612a22a9c55304fd093608884b30499082623c80d704110cbe0698475065d32fe1a1833f114132f6602801903d2086a65dccbb176a12545fe4cbb8922125c5dc4a3d826e04e451e4c7783d231da65cc17d01f9126e23a849a996f0d0c43940a3814e028c0b746bb867a1aea3c1c37106e60d943c14cb5860a0cca659ccb306e20dd435b4cb38e1a0dcc3614cb1819a04fa657ccaf0d4e0b7c34d4caf85da0b8c4484c8f8106106c6474cad884a021416d420781ae081a2c7c58f0b3532ae65586a70d560bac3484cab99560bb41788880995722a4177887c817f02fc00c4ca9860a0cda3c3cca90f0e0ddc43e4ca986ea0dc43b84ca781d20ce206fc0df067116262c484ea840f11e41034ca581ae11e42f84ca389da13c4650c35f193f057c16c4c9d81be188a64dc15f06bd15ee2ae857a990b09bc6424c998c5e012a64bc5630b3a09fa64ac29b05ad324e62b8c9198060aa2647c29b05b509f613e813d191b15a42d04c7f822231fa08cc1170232006263fc25d18fd)) (q (ReplayFast.packedGroup 6 0x2c7e065810a93db1ee43d382270f291efe3df8a2f036627b23dfc1b703622c7a07fc7bf01fe1f223d8c7b505ca1ec2541c2c9057a2a0a6aec2e11121356e6218c4b1239182e58581b5171510c6305843099b7015c66d4d59867e22223d9c7b3067e1b2a6abc6cb0f7208cc3d343cb879606aa6aac3cb039a06aa6a9c43b087a27f26a8c00b0075353e21d845e9a9b0f7424d4c898f46096439b427d84b209f241cc3f700a632240324177907205da13ec11104f933de53682bf173905de0bb8cf68937145c24d827e9a97146c13f4d4990aa0d0437c4d47844e08cc37044318a3610c26a2c0f1159534460aa8165012520e60bb817b02ea1af23a9c83904b6097c3a94839907209643c448618242344241fc86118b11d5e41f825b04be1d5a41fc78f04b220fa343c6530d0d19d61bf84dc893b0ddc346449b99fe12720d0c02703410836069820d0935195606681468ca7194c32a825d0ce9350e20284da90bb145c42e465384b6097c3294d4185c6223a69fccff09351a0e69f86829a1713e468586de9a7f0bac33e4cdf83ce337c12a4d3d85e20bb44244cb189fe32c447b47e9867e1fa23f3c34306821f9a350c0ed0d4134e614d80349a6f055410e4d2b8632114a4c4c43d131131d627c84f118e9227e060813e90bb143442e481783ce34123c3c89f0f0d1d7e3af881704ba2172453c8a70ee61d3e12d874e914f168c12c8828905f096441747878f0e22b244fc787110a1e1c4534717913e34ac38b87209a570d0c1a088988e2f0cf438b4d11861a0d82687cb8311ba2e0261dc5150a2e21623bbc2e10eed218617582e510d505de0c1817702fa1ad240ccc3b06411d86430876104ba2062685c46718d133de37c81710ebd21464288cf5109e0b844234cf585ca0bac4204cf386ee0dbc43b430f89f213fc229830f003124861fe82b88cc7248433182df0cc1337e0ae821a97df124c5f748a186e22282653c381194d332e23884de923713c427f891a8c57044413545918b220982072c21b043203940d545db8bb618aa1e1c3c307d932c614b830691ef108447b4ca786162442274c1eb043512866038338893b1284274849c860f0c1c1994c83860e16ca4d3c0d3134d19b633682df0cdd1f763ee87e105c61f923eec2e705da1f7263dc0e9043d2486176892098e313c427f84a68f8b0cfc3e2458984d211e42c48208983f307c07e45a386ea097c2d14c59912a22a416f8880866311d41984975804a25d467a4c2b814a05ba106c20d01f92ffe26b84d31765052e074821c81ff0b7c3db40fb81fe052c07d489f91521c9c19f889e936b08d437d47998da21eac1128798934f05ec63d48519092216416f8850806700cc0d546998d321a9416f868e901333fc24f45a781a6034440445718ae2169c6114997868230722d1cc671856168a4bacc59007901ae2498bf480cf11dc24f400380d6000c033496f8bde127a4b0ccf70171252621e809703c924fe04b81e2927b00540f948df80a6237a498c3b7127d16961db85a49253006c687492787663442135c26b1261093612e824c924b05d45ff45a38a3a168a490c7b105ce1ed248ec05307ee070248bc48b194d244608e835c921705740aa8140920308f40d440f982f603e2439c48d10e621bc1a1870291ef10741d848f58a3e129a479c46f095523a60ba8c8280e701c4039854700c9237615e82cd10d1235618a89a283c710f40f148d191a200ea45ec3670e1922de2e183008c330c94666423f847e04222e6c5cd0c311c7604b843d18e224ba2fac2e10f79131e04c8cca85430eec1de89290bea0eec1de871d1216124428083d509e6129c15088f501960c7445e42a18bea0eec1de871d1216124428083d509e6129c15083b9015a131c45b8315117b1c8c69588e8916f05a40ad810704760a946308924898f17d41dd83bd0e3a242c248839b0746117430a855d117a026405b801f098d17d615083bb077a0ee42fa80f111aa22dc1528925005a342a2fac3bd07760f542fa84c691ab0eec1de871d121612441cd83a308ba18342bf83b901e222dc1528925127a318404b88d4903b12bc2ab471d83fa0a861ea8833077a0eec1c98391072a1c7404c8097117a30ec49e82a112391c760b4815b015a04241dd83bd12522364079850107aa13cc25684970e460e4c38c83910e3a0e6c1d1887306ca23a418d84c71216007c40e88f2917b0e4c1ca8927054225d245bc393072a22f415088b691b30e4c1ca894d05422482263c393072a131a468c5450b6120ce41985f5063a234246bc1950766337a419c4fb09e6138c2fa883311ce23b426b88dc906723d42fa84fb02b6058c1c888e704ae235c0a288dd1066092c0fb88d891eb17d446848a786ca229a2fac5f5120a17d4488834d09f613cc2808949122e129c24888f5120e137416584d1110923d648b849111ee0fdc0ca88f507660c544808289087617ac306845c92930c6c48885f5120e0b2c1a6850509e610dc216839710f517d62fa89108807100c1ef493f89a211622fac34d09e6140418f831d094e17d44d9893f03f624ca49fc9bd069a14142798437085a0e5c45445f58a020c7c27984a709f60c7426e834d0bea24e449b84d109220e5c45645f589f613cc18f831d09ba0c641a683f7032a0ecc27d815b02c607dc0fd8cb104ae24cc49f82890876) (ReplayFast.packedGroup 6 0xa6416d430b897e0ec4157835e85ff0bf41c4838d05fe0e341c4896706ee21ba183c31706b50bfe12f81d910a90bf618d812085e733fc24c42d98cca0bbc3e441f389e213bc6924121860e16cc09081f305360c34185801911ee0ac403f82d883e70c34185831511ee16e416d82b10b69048618385b305e607cc1c7838d06b20bfc15181211182263421c897682430e341c4830705e616cc0f9835905fe0a8c2ee886f071e04842e282fd117e25cc01282910b5a17541a380f111fe0c744c882c5133104861c68389060e0bcc2d981f306b20bfc15185dd10de174c1a28347091a048421083c507ce0b6c44c816500f60bbc6bb4121854612fc2b2848d05460abc15883b10242323c1f6412180320484616831d03e20c3c68680aa85ff269415488c5132a0bfc14d8299121212fc18e835b06ba0ac42f34359871e0e3415282a7195a25f44ca82fd0b8a16a41478c23077230f449643078b660bcc1c7838d0712221c18385ed060a0acc14e82a3097e2694462899506b20bfc23e45ed860e0e3c1c4838d110e16cc179830505660a7c14e82a3097e2694462899505fe242418e835d00b6179e090801886c3091408543078b660e3c1c4838d110e0a94159c305060e32d419a84f7090e057460383b105660d822ecc445076116ce1c4838b071e22341c688970bb216cc2eeccb11a1a0cd213dcc8d04f517661c4838b071e22341c688970b6616fe1848cb10b7b0b5416d80590b6916ee0af83608b730b5416b84f919350d6e1ac835b09f2327a2b2c36102be0b5a25fc4bf09860ec228ec41b05b1117603d82da8873009417e853705210bd60e9803285e70bcc2b281f305ea263417e85c30c1a30444b242f583e612442b2842d076a10e42ea85d30bee183c1ef83a308b90bce0f98565085a0e3c1c482f30a3a159416482c5062a2392179c56505e60b142dc42f38b7207cc2b2842d071e0e2417a85dd0b760bca2dcc315134116d604180188acb26ac0f9838d071212441a285d10a5e15944c085b5054a232a2dac1f3071a0e2424883450ba6183c2e885c305fa26642ec8319121e24bc4a3854501e216d40db81f512b916d6020808b11d516ce1c7838b071a0e2444b8297111916ae2dd85b48a3b0bcc2df85d50871120e292843688fb0c744844439871a0e2468b437987ea303a17ec43b07160e3417e42f587160e24268837883e707cc48a82f5054e23341c7838d071226c415180f113060d1c01285d10a5e0a4217ac439119a07cc48a82f5133626c417fc38d071203c41a382ff0b86174217ac8ef05ea0b1c18a89ba8873270417a81f3122a10e44cd831513760b1c4774439854a260c2b2853705fd0bd60f989150906233417a85bf0baa0e341c489b101e20d1a17ac2f50872270217ac483119a0e3c1c4847d0b5616f417a808b11dd11f624188cd071e0e3423e4483890614742dc852f0aca0a944c14565871e0e3448c451d8872120e15389c085ff0e2c1c6809905fd11f6151848288730e3c1c482f3085a270a0f9c31d063207cc661847d07160e2443b41f38632266c4e1847d07160e3428e85c505fa10e40f9451d88fa0e3c1c683890b5216ec179842d13820a9c15188cd0907260c012829083e7266c4e189bb07160e3417f8d03012a252c0f9897109ca16cc26b887488fb23bc163831d13750f8e24b83e2807b006c01e444d84e21204284444982f200e44b54445890e0ce2221c44d0892142219dc4830a12113419d443f879206b2215c4450886142220ac17f0a2e34fc13f409b887a026c0f18d1d060107261f5843681830304040407780ee07221a7c95312a205ba181c4150336179a07cc51d030609fc2ce861b08ea127c069847d046611d428e818307120994172842b12be09fc2ce85990ac6173c2f680f906620cbc21f834f01320094181447d8466159223dc47d08f60ec26c0c4750682127a6bfc47f1a4b0a5c3118d0d82ca0b6a207c3eb1a490ab6686840f0559159665c856518510cc60698341066135f61f48c329af708cc6144043873a321c0014041808600040204c819902087a24dc17f0935309e0bf8c27011935361188d4c9013202413f4d7987fe0ad26bbc3390d4135d627684f70951214e1f38c3287cb11c427240bb87ca30ca05ac0bb000a02d240ac25b0e591ebe11782230dc51d763ae881504ba214a3c6c72f0f5e09743cf475f84b61e323a9c7530ebd329e45188ab06de1e12608c3b71821169600f85a490bb145442e4c3b8a2630ea274c48509d10c1e241830687a312fc653414b8916052a019c3d1006501ce027807293db27b46bb8d75109535de1118231100535c66b882f89aeb08ac3fa4ccb89f213c46654d6f85920af45314d579aae35d46b7884a9aeb08c411a86f49ae714541cc4d718b7617f26b7c22f0e151e863d087309adb212441282590edd1e863d082590f4d35ae1fe82b49ad3092c61f4d678f961f041a086ce9acb0a5c48b4d638e2e337417082eb110e1c44448c3411121358607e87b18aca09da2fac02d07950d5e02d8357025103fe07f87b105d617d26a4c2310e451fe612c8822886310c46a547f78dea0cfc42147c58fee08a437c46fb8ff208a437d46d39a92216a366c7c50da60cf436647c586861f123c9c1e70f25322664487aa965f0fd41fb8b2e9393275c0d989c89abf1b2c3d382250f29))) (q (q (ReplayFast.packedGroup 6 0xc941668329059e176c1a8486d85ca21b245ec1db0d2521e643382e910f51dae0ea87e08dd70d8c0ad81631a5a34a43754705917a1c12375c6eb07220d9c1b7c87f10ee0dbc3b6436786d21dcc1b3876a86d30da41ba8878820f05a40ad8395015a03c40838742919700942e846eb858a0b1c476442189fe13c4210841d05a612a2359c6eb0d66096c35a42558472095466f821b09da232a1b0c0cb06c1224601989168e1f22441f588f50e2a0cf438748f5867e34ba448c8870e220fac44845d1864a03c404c83470ba214bc2e18cd2838710f41db84d307ee117c30685c70afe070a477c07f010602fa2f9c0ef0ec916de1a089a68ae303440698570868b0fa41d8414182320502147c5b712bd002e1dd83df0be617e429785d7051e0b7c1a240018002002c05b48eb99d20a4a01ac3c9078e00d400c45718ae20682473cc0d19fa24c2472c521086d238663e83de8393106c0e4467582f63582231c4bb0ce910e611e846281c3038421c4589871a162244fc0ed196d045e08b889e91a7020c69c45b786c60f92196c2a717bd0b461c785b7089e14ec19682d0919b086410b84ef1197055461748c588d612aa0e4c525039123060658106917f05fc6a5475582ca073a20fc41f039d095627b84ef0eaa0952033c51500cd22be43e886b05ca31622e6c46b09ee35f447a43319b02173419848979aa628142208a26911b07cc312464785de0b84323488b833627a2430c4810439217e2a0803a90ab05ec6a5484f86ea278a41ec3dd1b0120ce45b860c8f1f061409f858f82ba0422126c58f04991d8656981f7169d1a8e0f38219042e13dc35141a1878206823afc4f709bd1d560a98c2e8e83144c1ee844889b7097426d473d88360b52273c08509cd118e0f384628cdb19b43da46cd8f1e08d4361466d8e62168c3dd4123824601722e5c34301a208b465c45b1824e0e12256c51f095916b63b085ad0eaa097c41e45ad84b21d7a139c4ff09e212b2035c06b17e101f6139807d00b605ba2afc6cd1acd15163da86cb06861ee227ec5231a110d4e1a9838489c321841c2445985c6213a201c29d19060ec21d4c2e30f790e9e3ee866c8717071401941c3849634040e1426f8682034c60f83308167122c63d405f852e1172007c32507760a14248843b00be003c00582950b5a14bc2d486070be60ea4201845880bf10ec1dd83b7064a124418085c50b8614c43068d12802303c404c8289003e0094192826f074e0e8c14a85b10abe151400880b300be00ea137c0f10132007c01283250602172c2af85450166018401d4161881a15e4623413d8222097409e4143828625040b081f7120505860b081431282234c05681f90641058618d81431282059c0b584f502b20584138850304da0c740fa88328287050c18e81af02b205840b3816b028607ec1a782050a0613d40ff84a9135e258c27e827104da267c27084d510221ff4118879c8287258c0ac816112061cf44cf8143026e24d4137827304960e2a39ec90312c605640b088e1027e04cc18d89af12c606bc27e84f504e209cc4d484df09a61cec3a5819b0e810e2e1c5873c90670d3c08484a90bc11dfe2bc8cce8ecb10ec04c87648e8701d4390870705c21c4203acd3b00e91a8e0ae82548d3b12140f5821e8c1f143c6a145f7846230a22f6c239029503ee07d817b192d179e27f85f50439175611889b48b731c9c117885e8b672a0c54682bf17d115961d583ec8a5b245c019814a88fb09c40708c2b08c7120410d443983d2085a1e6c119027d0e2e0d7826f04e21cb40cd874280d3007c099806886b70974409435987ee10320a2c14510660d344dc89691272239c146c2c902660fdc00f8927190e33420a2c9a3028a13cc27d84e312d2239c4dc82c912720fdc0298195054625ec0b6839302b60a341ad84d3137a07fc483801f06b10d6e44e82a705ce024c351428d850a0a341928993062e26f41ad83b709a630520a2c15b02c605144b488e713720b241ca838b120e04cc3b3438b854625ec27983930a020e540ff831903f626f44d1899312aa12a4192849511150e260ca80530a590d661ac8969026602e42ac854b00d10e1e0e28d5a86b3026404b835886b710f421d8359928634d44c942ff88fe0cca169c46307610486169838f07160e24446838d110e0bfc14e84bf053e0484182831b060f0d74092c1250bcd0bfe1c482d3071e0e34443838b0566223217ec1f904a90b4e16984ef05fa0c1c2768121060a32a40ae891e85fb0e341c4830705fe0b4c17e8ca3055e0ec41ac88990a420b4c17e830709da04841ad831712210d6e17f82d3071a0e2443782fd060e328c15783b106b2226444e852910aa1dfc1bb825f12cd0c1e169838b071a0e240f9889685ff11a409042d385a60a5c1698121062e1772169c12107160e1c1c68389112e0bf4169889d08ca12ec47b8ca1055e0ec417f82db079a248c28442ff87120e3409082d3113a0e2c44b82fd0976057c18b835c85a70e341c482fd0716225c090830707120e3417e82ff06b62264437840506b20e2c44b8121070e0abc16988af08560ec21adc389071a226443782ef0d3a01ec202838b112e048416d84f9136e0c5c1bb89110efd0d661c4838d084221bc177869d0532117217fc2fd07120e341c5889705fe1dfc1e8811d061603340a1841b02ae) (ReplayFast.packedGroup 6 0x22d442349378cc61ed2388c2e305da32bc38888878682221a06dc2470c4e1eb406d821e8d0b08d43424933847631023a2cc250e891be637c8932926b0dcc1b882df0ef91cbe119872e90b70ad415b83ab002606aa37cc6f9045e08d442d49338f521f2c11986ce925b122410e40a5814a05ba40ac8150ea5229e0f782528e8b1bd411186e082131d8c1158744817b02f40844815914e24b23c6c78d10291e9653482bf17351e363c6825f04b21e9240ac73b102a1cba498c1ed04a10cde60383368ff705f437a40bb817631a23edc7db03361fea496c8130eb6097442648f9849623e2271c52109c5248e02d82b6923f05d413f489183362c321a8c57d00ed06be0d783508fef31d436f40b3912202ca20cc4ed09f210da169c41905a51f1e0ae805d18091cce1b283730e650dde1b883768f2f0afc5e3472b8d9e1ea4112879686f31fdc42340eb86f203aa2ecc19b00ed16be3e3836d0e690dde1bb873486770cec2ec43358b5e3322071c0e3066919b633687a6844f1ce439582270e5d246e27a8507086d242e2778d18843f08740fa821e859b0af416640db980a036c123458b836a162a2f9c91719b916ae00e85f2859b0b3417b85ab19b5178e11a822f0ec50a7e14f801887f70d0c2f1405787f6015c1668cf112fd23e60788c3e91eb00940118b128df3352437c47ff9ade33da074c48b01d208740fa80b28e9b079c10f46c38d661b0a261ccd90986351c37a44c389861d323fac48904351fb60b2815702111a863fa86a08ce720043ff82e70ce50cd618483348db71b6c3f387ec91e3144c24f44a989fe13c425448ed8a06059c19c48e7818a006220bc4f708021222169c41705a6246a471c329194d13862708018835b0d440d648dd85da22d6173884081e722d44f280f3145501ae65d806a8feb313c4e380f313a51a8662789ce8987130c11687f48913122424283b08c931a8432448d9824a0d7a46ac68911a90ffe1ff834e91ab0bb434c48b3916620fe07a883e917322e446a8be1092a2f4a46ac493092e2f5a467c185027d231e69880b8918707dc69548b9971e2e2c2488b86916f148442984de916b03d40778af8916727840798a18907f03bc5704783940e35145c34719862a285a38ac46d0a3e137a375c1ed003103ae075816e8c670414081816e8b17008c1de858a8c5f04640b745d198a633822ddcc3309b914d602d816e8a13007c2ae854f0c65131e04c84c7064a22dc2aa45058a0a2b4418a8ad48a0b0c7418c8b9e801b0b4c006450199c20e242a34003813204cc00f8d21000513ee21e88e682c30fdc0b044f3819608020b4c3f5050e0edc21d8168855b0b3415644c3844a08cc40142dd855e130c2dd82dc84ab079c12a44b9884611f604081ce865b057c61c8c01083a0b6a105c1f516c2012c0fe8be3006e25b415282a717862f7c5ea892f0c1a170c30c8bcf0416023c0488b1b14f6028c47a81fd17c6064c0fd81f515ce2d8400f8097054a0a9c5e18bdf17aa0a140138535125d082e50f802d0416069c0e9804a841707f45f181fb15ce0cb41058b6104061c745ea444d8652257a083c107193101f6083807c8897041c23e433b820e0cea221c107088510ae083842a875f041c2264395820e31121c9c1070895028e08380a28723041c6424379820e18ba1b3c10709710d460838c5e869f041c284416f820e05ba13dc17504b209ec09d434d830a242c084400d88f612a2002c00d000a0192194c78306cd05b62168c1281f308cc07c4163995e21ac34882e710f9041e0b18107054e13cc4768501094e141421b834d072a05b421689c5092222bc150c83f1ab905b60b18107054e13cc4768501094e141421b834d054a0e4c1ca871718b212444c289c511ba262c1d78d27064a26720b1c107054e0d34150850509e610dc15288ed0dd60e441ca88d5136625e44c789ad050a10ec21688dd130e0ad449b88e307de058a0b4c5eb06f1058e46b85fb124d056e1e085ea828b03c43b24107820e1bac18a8144820f13ec1a888b9123e23b40b6816909e60e4c0ad81630a0212a41a7855f020e0ca446c894d036a0a8c1a643298a0213ec27988ed06a2253c254816302da05a40ad834f123e1bac0a28393064a1c6418e832911f1041e28084fb09e623b41a8894f09520e4c48f816302da05a40ad834f11721bac0a2839512660d34151894d004a0c7447c8cdd020e174416f870e86a3247c47684fb09e614042548715116622d41a848b3923e22cc38a816d02b6238c04989ad1177022c16486448e2b1c5427d88ed123e140427984a90726125447889c50592337238ac91f0a0213ec27988ed095222cc45a88bb123e140427d84f311da12a439183950e2a05b40ad809305ce193a45dc0f506a122d60b484f302b614040fb88c6916723b448f84fb02d213cc0ad85010952230c46388b311da233c24a891f02b6058c0fb88b5027e22ec07981330d81247e27d816902b6043248cc2310ead245621d88d689f707f40fd86eb028a13ec279815b02c60e4409f84df0709243e61a890983aa31aa324c64b0c920cf4327490780462416045803a91db1bac18d81448a6f0c9447685371999240e23784a886a305b40b4815b02c60d4247fc3ab187923d6026801891db0c9461145db88be0e9460c4351869e230c0778904865303c407988b8859f)) (q (ReplayFast.packedGroup 6 0x1a2446a860e8d330e0c0a3469782be055c09f4679824e341415d40618d420184357825d0cf100d6128815d0069183e307869705c21a62361c6a905de22aa2dac07f0b691ace16c894c8b5f1ccc2d746a1904e1dc412e888489cf1bf4394825f0d8112e623e81dc883b139c0ee40db883a094421180da83db07b425c4357814e0d5a342c23b047201ca273c0851806139a2cfc2310d81089e42387f90ed9042611381090462088c3a443919866137a01acd0504a2057c01a421f8722087a187c7b9061e1b2a155c59f055519d609c87728ccb2ffc5dc84d51761198e51881b313dd0b4629082d08cbf05943e34393872610ac100464f89ee0f4a321c30d1221190638d8725067a1ca231ecc630dd6094a318c1d50065119623283b08b6f149413984368b3f167c11786848b3f190c118864e81e7167c07945a7894e08d4260459f85921a8222cc45911690ea61d489368aef10ec26343a98cc60ea4332453994be0b245c6450b8ea613041a184a689831acc36186ff04b21bca253c7570ec51186384845b8c8a0ba4380444584561b82212c18d0a5230ba20bc15902ce04321b7c1570c610d7e16d8083186902162128084861f08b43ca4085810a073a155c6410cd208cc32f421f898a0ec207ec0fd139206dc0d88a46843308a4401421180721a32105c5a719b905be2448218824b039462b4001800200ea07eca6b139e06d452240e78e2a13dc66040db82be073a067c8ad06822272059c461073e116a057c81d0169020629681a7006606a4073844480e707f425382a70102024403981fb008a0f3412381f50e22074c059808f03b607f41108037015e04940b78c050f8e0ac406780db09ca1d4c1b78cb301fa16dc1a1833f114103f63a989351029036e1b1837f06dd02be11081fd010201cc12381f503f60a940488045079a1c440e980b3011e076c057845d129e17d4665830f070a013406d85390f0e238c10588730cfd036e2d6875305d6337440a40af83fa0204039824703ea07ec0488045079a1c440e980b303b600dc067881b015e1392067cd630cfe2f5453a82c9098102be0408073012207ec02283cd070a332c110824703ea0d8c0bb871103a602cc04781db006e02bc06782110f8e21a42858d6301fa2142057c1770122023c0ed803702de248420b821f033202bc2db855f0e2e06e42bb859f05d6352c36940af8b66036a051cd4b04fe30ec4544073810202440e9808f03b607f41108037008a0a9415381fb03ea08f463889670fba0f3412982db014604940b780cf06be0acc15580af01d60d7404a836306de01cc33a436f8b5a1d4c31e82eb10e21d0a051c081011e0a940fe82a718e20b6c0e9823d198a259c0fa8253012201140fd83cd0fba076c1c2832101460064026881b0a720ca41b7820b858a082a29ccbdd16ba10f429c481b8b5a1d4c67a82eb05ca20bc3b34539977e2f6c58b8b3b17ba2d745718a7717b20a141dd8027076e064c1fb8097003e14e23b1c763103609744314711902e14fc12840fd84fe16742b180fd0e85036e0bb81db006e31742f988510e8630ec205895f10dd02063d6804b005600a4040824701b607d4640871103b902060fe82a70102346c0ee47df995a0772253c271048e13d428182a7094d1f7623689670e290ab600382ac8f6320a442682590ee51c46153890a8cff2f542168bd28c7b1d4c43c85ac8c772094424825b1105020663280808c1f0bbc6a0445988b20bb416f867e88b3116434045a78e221922270c8a710d60ba41ff42d19a1610da13bc7dd0cd505363ae82e70d0d0206025808118e200b40e740af81460d5c075407382ee0484428874304ca09dc2d085990b3615a430987b100e602bc2d384e1029a1fac135888e815f21c443d407380e60bac17088930c1e20aa039c51b04ca1f7c438841110461db431e886f10ce18ec43f88e902220b4405780729243049449148f782460062270c2eb09c121c619f887105ca2192440c52f137d21e64af89528f2f1e5c53c486b90d621941a08700905f097c41747b190a21d0c0bd87b101ed1d8e3ab87628ceb214433a87428def1bdc19e86fc82ab05740aa40a592863372050c0a10149130644088490e121304438481184522042434c3fd05690ffe3848871068222021fec3fd07fd1a263448878869f24841a7468f91ee11722e8c3f70ba11a26344868f05ce21a216cc2d905da0bac333411b830e046a2f3c4230bcd06b61d781ac8fbf1f7c19f87e08f671ecc3da46358c8a1c241788706867718d419d49438c920bbc38b45a78b4e0544270883502221e12270c2df1ab10d7e092835f00ba13821a7cc31069d1756544813315e9010e26b8139008516e62dc86d112861eaa2dcc5d50b7121e643c868c92cf13dc27684a692cb0b6c4b1c4ff09f2114c47b495d826614224aac3ad07d9254e172875c92a31d146af494f91ee0b6a4a6c7b70cc20bc43da494b8ede1d9c172876c928708cc3e745a38ede212443d85a3110525063b783dd0ee1130628b84c0914f191434883410d1517ce62e8d6d07ba1e82201c403122d16de15285f282ab055409f416d876605b2260c2330b6d0da61b98368883b130445342dd883a0b720d7c199035d0e361c68ca4801f0ed400743e3836e0f8a07cc34101f124e649c82e710d60d0c38049398c8a0d0c34848b58cfa) (q (ReplayFast.packedGroup 6 0x504183885b0666048c3d28baf176209cc2168d0e835b011466382a70a4e06b2113c1d7044d0f460b8862a844f0124113835b83b616e437c82eb1aad089e11082a711e5083e0f58484835f1d2407f41ab801200840e081c5035503ee27b84ef035e083a05dc0bb044e096407d86f5098635b4024862d0cf909ce13984710f61089e2618d6d01f61bb4024867705e2089a0a5c5170462202207dc14b01da03ec2a4824681f71e840a5823d18ba0f4411380bb04b20d6c0a5822104e61ec41a180fb0cee076c6658d6d05ca03e440f805f104103ee01c80fb026e257a1e8c2730f620f44665814b098608f42f98d6d18ba0d6c110822707f6173442143fb86620a2c22e885087a3130c6b6814b047a31743d0867d0e820ba44218d651081052e13987b108e2052a1adc513098635b20a5c3d118ba02ec0b880ed04e61ec43af871503b635b42898d570be60fec236835b02960874421840b006e34421adc3d10e2a076c2f980ed1aae35b41fd846d18ba144c24c89571026099c1ad81d30fb20204208884308ea17bc6c0446d88da02ea1adc81304e61ec427284b506b51c5605d871508db09642364715898619f46b6862d85e2211a24cc2730f621d7c1538c6b08e7344410e446d88e6126433b82730f6222dc236449984e61ec445b84991ad911ce239867704e61ec424c82d11ad91266178882288e7076c236c1d307a217cc3d08d6d18ba204c1198517017605c43ea827f0b3a16642c3861b0afa185c6c087ef0a5a20821e8c27301ce1ec205dc2730f6202ec3a7877081771d6c05d865703b635b402486b70c5a1db205dc75b02fe09cc3d8871505a21e8405d8c5d0a2e08c413f859d0c360f441ea8c6908aa1264239847719f20e5205dc46d01751c563ad8d6d04e61ec43a787150ed91d3e34c87dc8e2b317431686b70de70124327c2f10cad18b613987b119960bc432b82e50ece017c37945cd80be0b9442044c384e61ec423883d118d10fee3f7854918ba109c23b80ed098609cc3d8822707ca0d8c2f983fa8ab706640a5454984e61ec438a82730b9a1ec21adc37f108909ce139874f0eb509ce12f835a835b312413981ac8a83058c22c8231075114f61e4890118d50a3609b80b4846f1a146304109886616f2080c28d16aa2dfc52e82c90202281411b8b290116006c6708549095e042401d403d8116310c2a0803c846f04045028a5d16fe00940118b67161200cc0e28d5b1651042607a8b7482032dfc08482a716fa10b40248101051a2d540eb84ab0b7104261538b7d14ba2dfc164828d16aa04243d6804b161200bc0d98b6712762ca2084c28d09e504061468201054e0a340ec81db084e2dfc52e82c916fa0ecc0ea8b29182617ec30285c70a7a31442558b63051a2d54080804b0f5a18b42f0410196aa03b406381010c9e04245ba8cc504b2125c58487db046d0a361468a0516fe07ec5648b6314ba04cc5ba80f10a9b007404589290a9a15242ad84af1aa202c2146cb7f054e2df45b181fb159229741468b288eef1a140d343e187660f8463e8c128eeb10ec21e8b6c879b061c02283cc853f1284184829e8ebf13bc3af46999afa1c521c1c3830d320c7c272476399a2321c1ac4757940627e42698a048eab0a2448a4753887a025c463442188420b6a3a5c8af06861d0a3a4c04903b61d0c117885084e309b413885e08e6712a41e1472583ae01ca126c24d1249060e0c1884702f61c1a0c1c1830ff51c7e23884628e3732c46bf44a782be129a107c20f03511bfe3d5895f0f91175637f8a3d0ba91bfe5708a75026a2f42379c0f90ed11b260c386a7027d09ae493842d1ae10346068826a866f0cdc06cc4f109f2137a05ec0d901790a861508c588af315e448e468b8eee1e1232ec1db01fd19665a48a9715fe2ff45bd801f1ad1193e36488ff0fe9062e24b8bee8093032c0248c550316024a253c165015616d21e8c85308310e461e8830a866f137c3278390829b05343a984a70c8e0cf4173882f0ee905360a687528613005c18483368aa71a3419e868a8a7f0dd41b9869286ef196432b83710cb90dae1bb86f30e750cce19983290eda1e241b58780811b05fc2a9808c84a30944682853e8d832f642488bdc8807100c2af46bb8d7a1aec36046fd97a60ef458a46f386e61f32260c4c10072191a375c127070a20621c0c3810ca91b8e173833d10c91b763d787c48db71d4c17686468c87253c30744878532253a1b4c059129d0cce1b4833282db0b240b640838106325214ec48705390e3e1c08642859f0e3c16746d9850a23aa244c31f118508361a0820c871b09a41c6406b844201aa211c1eb09120874211875485370a6c2de46ad89121ab20f7c6af027204dc51c41ed83de07b2361c05319a2312c0e046af95962e2409a8a5e8d5b197c10d468786720c4a341cd3d0d0512161d6848501c919ee02383cc86cb0d9438f46538dc60d04403436d97662e9c2488bae866733cc1b6429d853a0cca323c6870ca619ec12c865c88b7191c22d469b802e02ac18682ba8d2b1a541a0869b05de0b8c44a469b8d560b8434d46958d2a0bbc17188888d2b1a7c17086948d431b0c17582ed0d590db643f836d1149030636d80c10d421b72060c6db0fce1fa2057c0c10d2d00fe057803e831306241e646a1867a0d0c36c46898fe61ff412c874a8c1f) (ReplayFast.packedGroup 6 0x1e41db84d3081a17ec2e3891d0c0a1654301854f007a048c0a384e5158604e446f82630e76006c13a819b13ba1a14344412388760c5455f40659836277201ec19509a60edc62d80fb077a2aec1518ac4806300c40fd8a3b03fa01e40fa8ab9087a065c1db82a715ca0a9456e828507760b242168065155500c60fd8a3b1556014c1fb89e1003607f403c81f5157210f40cb83b7007a2b940de85c7123a07140188aa101f60a8c56e40fb850a056a018c5c703f623ec0fa8ab9079200c40d581230a7a00cc07d8c3515be10d42198395002a06820dec547188500f621e83b7007a2a840de860d1992124457041bd8b8e24740e2803315ba0a141dd88d6807b008c0da803c816315f42c2861680c708a40cd81bc8013006c05885590aae152c257803b0012018a156c2c9056a0ab418d8a9909a629e215ac2b5150a0ae453f82a513ae2a2c1628a91063a0c6c51f8a99044e29e215cc2b5150a0ab418e831b147e2a645458099076e10ec19283010b8618346a742b5862a0ab61628a9084e701642da82b884d70c545e6422d812e10f469942278132335460841238512048a095c02d0eed047e08f893080c304ac03040a39852028a109c8ed067507be6048678838f0aec1b482b4838307bc3578a6902662b520d6c1ad0a36144444141ad9092143c426419d83b227b2097c4d10ec501e603c82a713ce0a8c576802515f604bc56d80f514862c0c55a801b02d3022c42f8c42825f290c5818079033a2ad203cc079025e279a03ccb031602290c03c842d02d101e6110807918162ad41258c4c82d32bec01b8b0102d22b6c08584ab092e03d43934169960605a409789e703b6290c164808b0cc105a6581812f13ce109c4898169160210cc21a81ad15b606c455283c91486022c0ea863104020e4c62b8ab515da08541d882cd07fa2bc20d6cab502d22c04521819d160505a609789e7036e2b6c0b48ab48343110c25f8686833b0a9c4f38c4d00f2092c574416980f22c0c574824b189a290a097c2a716022c0c21682a716022c0c1d98ae9156a290c1528afb15da05b41dd85fb0bfa171c2988ccf07be01e424b8ada8247065c67340f78e0a0dc41b240ef98d615940b740eb8e5e1ce2074c0e90daa1e7411687d281d303a4408872881d308d411586e881432d842688b5c81232e1c5a58b0b170a14dc5c0408f8cca2e3c5c484d1171901e60fe81f5020101165d38af501de28a2007c68b05be0bac3bc40079a22000e0248725000e000c11381210092011415381db010e0a940078bb514da25645a98b1117562e5c013828503a6075c1288b8d166e092c03c808f15b207fc2558091197620ea048c3dd0fae20dc0cd82eb0fe203a466e408f80a6007c04b81330712338a03cc227009200dc0ed87a30f221b1c3cf81c70ae205ec42a859d0b42158c0a880f7025e02b41e6872c801f0a940038003044e01141538037010e003c164807916a22c1c5a78b4d085a0ecc0478c13164901e600782c9010e075c12880a100f22cb45c0877f02d901e6043809100f1028659a8b8b07ee092c66785d10b8e007c2fd8ad703fe06b2048c1db010e10b41d9809116562cc4047839d099218ea048c3b3085a05b42fd808f0b8e333c5c34079961e2c141dd805300f1003e0438a6714c202441628a690636003a048ca6b076610b4522808f1826292a047c3bd0bf6180c2fe852f0b8214c461188fd05f101961fb8c171825015e21e8197033a15b42c181e2800f0a9400340439962017a003c227000e000c15381db010e07e429c84ab03ee0f340078a6d172e2cdc588812317562b640298cbb0266018c3c5854705c22202007c2c9058a29ac5308a6714de29a4007831514c9001e0018227054e021c0038b35161e29ac5ca8bb51716065414283c107ee07e45db84d3076e305441c843b003e2e8418c8ad6800f089c0438003000e29845258a6d148a0eec1d9842d182617ec30185fd0a5e17042988c2305f20f7c19e8a66800f089c0438007166e2cac21680431666015c18e8aa880af089c59581db015a04cc1e6876e800f01241138087054e023c0488003008a076c0298007172e256c5c68b1100ae02845ce801900b6048c03285470a5e15bc611832301d6080c0d081f7079a2b6409988f31281048e00f81f715b1001e02983b3085a0fdc0b6826b0bf6180c2fe852f0a9e14c4032801f03ee2a7c56683bd18460f7c19e8ad280070124022808f0122331c0e98cc50006050461e83cf197a205c0198917009a355416d83b90756048c0cc8227054e076c003816917562ed459b8b8d16a6092c66e84030e2e0b841ee882c82d30a9c01b8049059205a466e8ba882d30b2402481db010e10b403c83ff166101e621682c902da0fdc1f085fb0c0606e42e385c10ae607041a882f6800f01240ed8a6b14a6299c5258a6d14be10b412588310dde0d0441d40038122074c6628c3d079e011465e8cc70066245c00b804d07720eb41d58227054e021c32f86ad00f20c4c0fb81f90ffe000c5358a6514de292c5368a63085a06540b44003800e2b645d180031719001e597800717162e041568b82800f06b4301854f00d2019456b8acf000e2b320d6cc19124e2eda0a0c0a1042614d400c412383a606b402282270122023c15381db198a30f4019844b075a121c00c84ab118a312418f83170636))))) (q (q (q (ReplayFast.packedGroup 6 0x285c0fe8a21076e01441518a150c3214dc19285c313d6026c30682031992315c246890880b70144025804d03fa07ec02d809909a60edc18a84e50f36051c0508773058a2752059c24b0271016e028804d00b602641db80a100a2070c02589ca8143007c0998752813307f4025804d00a2276403289f680b707f402581f5112e0134028809709a6016c0f285810aba026409989d8813301340288097009607f405c801f13b1016e2698051009607f412589f680a3012c02681f503fa0404050809900b627e415189fb13fe014418a89fd112e02ca028c9ff0eae13940288a0080b7013404c81f503fa07ec05a805a800300742ae85430001016e00e805b16b62d5c52a8b2701e200940b4405b803a04041db84d30206187c08a82c912ba016a08aca57062a13940a38a5b058a1dca081c1370266296c52c8315044e295a05ac2a3014102660fa8b73009a012c0fa8a03003a251c4a28b61014207f408080f1054602645b28b79004a135409b828d072e15542ac85570a5e164c2ef84af0ba60984131837d06f600ec1a58347096a04540bf851705c60224247832b0be20efc149409985460c545b28b6d0eea0c9404c83011a3e1822059c09918220c9441940a183ea07f4080804b009a040c272812b0142134c0598b7716e201461628050816707d40fe8101009a012c081812b0142134c09f8a0116de124407880b30c2a157405a813314b504fe0fa81fd020201340258103025602842698137027d0286272810116be2d6c0508b5d085a0b1424888831a36221209fc1fd09ca07ec16281470ee504ae5bd8b6114062de45b984d5092203c40598c6d0519040e0fa81fd0202012c026812b16f6280c18a83b5003a2db40818b72825704ac0fa81fd020201345ad831516d2169452c412b83ea07f408083b7009601340958b5f13f20c54248801d028a04a2095c1f503fa0404026804b027e0c54095413f83ea07f408084d3009a089c02680f103ea07f4080831516d6124405986150aba02d40998a56827316444a4412b93fa16944e6412996b2285c5e58105812e335a081c491028902ae5ec8bf909a62fda053c77d04b61d4203ec07d14e9025654984d31529020e0e781dc80fb2a3c2698a8c80e705d467d405b8c06185426983b70bb501665e084911789015e2e98346809707ec025805700e6041433d405783f6012c34b82a500ae0b5c00181d90c1d015e02582a503f60cb4467813f050201ca025c003054a0a9c0fa81fd03f6012c0f7808300e6011c02c801900ae057c05389651241015e0fd81fd0006012c0fa81ef010601cc02382a700b2006404a8103054a0134055869b062a0c341f783ab09ca0adc1998237010a077421380570db629dc1648bda80af02ec58b8b3b14ee2f745ed8bd9177e2d741de83e1003e014c1da828500ad016603981050206016402d807d0c66246c0ee408384da0904140862718ca041c094835706aa0c82025c003025609040ec804b0106183a095c003054a1a14095873d083904ae0fa8073008e09441228003054e1a1401b81fd044204c40ea82d10752058c22c885d025602ec13b82790b3a15d40dc819b0ce504ae2d986db025504c6001860e82571e5c2488bc9057a2f8a091c133003e025c21e824b0dce02e2032c097003e04cc667857b017100be01780558006012a01ac11f0069013e0e281a8809b07ec018803d15fe2b9c0fa8ac703fa2acc125804d14822b9c03c804f15fa13940a384d50ce9013e1da804e809b2b9c5638ab3049601e41da804d009f0c545798af91312124419a404d95ce2b1c559824b148201e457e84e5028e135409c82c10eb207bc577403d83f600c401e82a315d500f6026803103f607d45638af903fa01e401e8af3064a14dc04d8aa30406075462b403d83fa013445b803103f62b9c03c803d00a901360fe81fb00f200c40fa8ac715ce2be4027848d048608f4122869900e627941518aeb004a01340328af300ab0c5457c805515f9019630c83250b8a170c2d4860d052a0e6c664404d85462bac1f484a5094624340268aa30a7a10fc6568013069e2bbc15f8a40809f00c40fd8c6b15460fb41e38aeb03ea2b1c027803103f62a8c57381f5158e2be40fe80790a6e2bcc18a8afd09ca015626a8051872e21fa027caeb009b2be429b8af3007b0c5457e82c7148100c60fd803d03fa01e401881f5146e070c51a403d807a0a9c02a81fd03f601e401884d3076e117c30885ff009a013c1648358809f10b4558404d85920e7201ec1fd03f601e401881f5007a27740e189da807b019416481fd03f601e401881c300aa00f426983b708be183430a86110afe153c2ff840d073a0fbc1f883f30116306c494842d085e0014026804f00a204c409c8ab103c60aec55782a3071a0acc1bf887480cb006c0fe81fb00f200c426983b703ea0b240458839154d01560fe81fb00f200c426983b703ea0e941d1843d146e0b2420685fb0c06180429785430c0e02cc5608491158a0a9c15189dd1576006c01282950682241201ec1fd03f601e401884d3076e00f421e81c300aa0fd451a82c30a66103202ac1fd03f601e4018803d03862ab201ec1fb03ea00c451b8abd059207f403c83b709a60fd420686030a9e01542fd85c7050e2a9c0b0891d038a00f454e812b00c900f6018824903f607d451b82c903fa) (ReplayFast.packedGroup 6 0x12432b81510ece327414b84ff01c616f20a8c2e70ed9050e0a9858e8283063406e823e827f13c427f8902827b217424f413986ee14fc24e86a8825712fc1ae83110615003e007894a82531b4c37b833f0686215a090c121089d049609081508247048429d4115824213aa083c495199104161108d5712a212042074103820608d4222410384321c2a080c4f101af0b6c30740d58092076c37d804903b608bc11186e4818f284416489ce8173106461040b78a2e0bcc03940b58832077201fc03f028102ce01f83fc815700fc08340a1807e10aa04dc03f06cd026600187ac812f00cc1e5845c812b031c3c740899aae24cc4f6408783b606ba03ec17d02e21db2032c46509c9016601f81850c5d015e00082008083106c656835e807b08443da403195ce00c4565803d15ca0ecc02089e1054a28ec56e8ae1085a2aac1dd849711c205b2020c03d15ca2b9c2168031159606dc01b83b315c2042c41f849707c617e42a185d700820d241a5832305ce0bb466e870103921c2201ecae700622b2c01e82a713c228ec085883f117500f602b8ae5054e278401e8acb03ae20fc02c81f908de01240ed805b81de178202cc03d03b60a8c399845d00921d0a02bc0570006278202bcae7085a0ecc0438a3b03a6006c2c58aa100662b744ba81b700022b2a028c49300f10136387864905c6337201fc03f006e33bc026803f006e000446d841719d60fac138404d807e00dc675803f011600fc01b8c3702ce141c27a81590a0610dc15183eb02860ce44608648807f141c27a803f05460a94676403f8a0e05ac16d804d007e22c2026c04d02d6141c16d81670a06050c19c82a911920b2402883eb19ba000420b4051986e183a026c16b0a0e0b6c01fc2a7123604c2011c3c90249008628d891e801316d416b400183fa0134028809700b600040108009004604cc12e89490b021574304807c8047016400080210012135401f802300b6013402882a300ae2f9202cc0010042002426a803f009a016c00e8051012e065c1458285004a015c4b08a8d00a62d0a004c03f00420004026805b0012014202bc01d012e03c43048c3f0aaa092c2e18b3f168e186418a8b40801300740048133149e23e45464009812e04e41258a4f168603c4004403f809a014401f80208097076c02486d0804701340288021004600fe1db805b003a0004269822d01e202840e18a4c80470084000804d00b601440118105151a048c5a140238002016c02681f503fa07ec5f880f10cb100860fe802300420004028804d168a01945474023809a016c078802100020074028809703fa00fc15180b70aaa155c2e3857f095e008c5288a8104960fdc67281bf03c207140cd820318ae292201fc021009a016c0788001003a014404b81fd016e15542ac857f0bfe008c54c8a51076610b412583f71826079420382c50882025401dc315150d008e099854c8043013402d81fd17ea03c40268051012e016c00081fd153604cc004c08b001100060fe800117c6013402d801d00a2025c5eb80f1016e15642a58b3d188629f2000c04d00b60144000802117be04145ea402180020084026805b003a014404b804b03ea07f41db802301e21824082861d045a15542ab855d0406134405585c3095e185418a8cc9007e186402c8c03120e2c62011c02100b6022c1db8001009a007402582a917a619fc2c58b1500660e1c59c40018042013402d801d00a2025c151802300022ef4164808b050a00942808b3880472f54000c0f101160002010ca7b0136008c02d8051009a008401d842f08520edc00e8097000229d40b982f1011230fc11680b70c3a04442658557071a015a010c12100460edc026805b003a014404b81fd016600840b98089007629d461f822d016e18741338111027a132c2ac85570ace17fc25785d30b1a14ec12780d701aa02646094021809a016c010803b81e229d2010c04d00a2016c04d8001803a025c15180b70002155c2c084af127e00ec1018021087e23d2059c3b7003a0d8c26882c509ca08b43dd8883007222f204dc04d00b6014453a810514f100fe0948bcc80470edc028804d00b600743a9804b01360fdc05982a9076e1344028843d009a016c00e8097032e07f463980b9040615542ae86151992300c01185eb051200fc5e88315179500fe497826b0d81008e00e80970172157430a843d18e61bf4078892f1632008c0cf803e8167048404d83f7076e014421e804d00b6007404b819704420f54151875318e602e426784cb09a209a42aa85590aae15742e385ff095e174c30a8cc9091a11dc05a85eb07720fb405984271826040407d83bf12de162404c4101854629c205ac28505122efc18a8bba816706ac47a409b876e013402d801d00a2025c3a980b909a215542ae85c30c2a2ce44978a7714f20c541518a730c3229c204cc01d01e20d1c176803a80b70144025804d03fa016c5198a1f087a02644fa824b129216042bf85c90c1a0c545128a2b0c32348c51182a3145d0266025805b143e07f4519804d145a04dc26a804b143e07f45198051009a02cc4fa405b80a2012c02681fd03f6016c51083b70132286c26889d10f36007c3a9409980b6012c50c8315142e01440fe8a21087a01344f98099143a1c7469182030c1a170c3aa8619077a285460189ea8133016c0258a19062a)) (q (ReplayFast.packedGroup 6 0x76c01b82a7001a01640b483d50a8a337448b817d12721c1c3468867007a2004031876a80b307640ed81050a820dbc314403785520a9401b86b3075206143144037854a003403b890b0152011c06f80ad035203140b186e310de219c03880f901921fb408a803701ba20041348059011a0c6c0478325174212445d2408f972a12445cc408d90ce10641838877069a019c046811310fe0ccc28684b1059e2e4a046c7f711c9016618b83150172023a01bc00d02c60a9401b81d908b2099428b817f011a09fc2d0805900ce04d40968125064e0cac5c983151721032620c831f06320c74064836d060e02e419940f9884a1502062c16b0c5102b600682a5121602a402980ad024610dc294854113da31dc2de40ad80a60034620819c8153189c02a84a1005600b466e821d0206014a03bc00d0c1e32ac03b863500aa08d4015802900a61b1466e4077854a061465681dd031a0b6c2788c2e801b23cc15382a307d611bc006807701520c8406680c5027e16f408b816900ce02b417f8d7501ce183c35381d7098a0d740d68851066609ec2828b93064a2082054c8f308de003409f82a706c20fac1518319028e080405485bd01f2045e08b814183ae183a08bc0870c1d03e61538169003605040ac407791e611bc0068d75068a11ec03b831908a2080203bc4890641003647982a3062a0bfc18e846f1aea04fc153836101ce0fac00684ef0a4e03e41a2845303e207ac2de89510c1e34440e986c900ed03e6006852709de23cc151831505fe0c7409f82a706c2039c1f581170c1e34440e986c9010e01de0c180f900ee1d0a006c8f305460c5417f831d06c611bc6ba813f054e0d8407383e907d600341d781170c1e075c1008183035a25440ef816906f209fc2ce85a10b0e17940c7886f040e20020c7c18f0e85045e21085bd05ba055c08b8384811f023c43f41ab8fbe183a0d4c5530d2106861f383b0833f12040f386a319be074c0118c4880ef003c42881ad04fe16842f28077031e0e5c1ba886d0b4501de2cc857d0b42219c3f0886f00ee066c06983d1033220043a68822831f21c4633418180020604153818f000616dc307418f83020a9c0c7831f1172000c0b14195819601520c7c1810006183c0c082a7031e22e418d800303b215040a38b8d17121abc1628066831f000c0b1818180020a9400182a711e606040c2c15f02ae05ac05541818c52253c23488b9195505f62df85dc82f30b54004809d12c505d60d98bf282d723bc3f641678eca1c62034c1eb00ad014e0b38ba91756299c5988b87076610b41648053182617ec30185c70a9e333c034876082cf059c1538a0a82d3282c0b3ca6716622e1c5d583f71886313412582c90aa22d3c30281f918322eb20b0c51f08c5056e1d3827682b3031c50689cf026a019a0a9ca1b17b206dc5c4415191060bc443f414b803e00744e8414181e21d0a087c10f0d2a1382087c46108b61c4c171864c81f31ecc3364063860631bc031401b947203e400d811513bd03e600d82a713bd006e56c82c90116006c55480f915960fdc2e885510496181455b8c19021d048e0e685f4822b2b5c1528acd07762b4c56c842d076628e45658aa902da17ec2fe85c70a62333c1ef8ab70922043e0fc807881f328e46218aa881cb048c49540e388d21b7a05fc6f905560bb4082407d8dba1caa037cd6510e5019e07280670ed201f439880e303b6195c03786b7068200e40bc8c1d0ac6167467d816680df019c3b4807d0eda043c3ad8c290b3a161c39880e508ea038c0ed865701f206040a5806f036a08243a382e70ece106c1ea895f082a23943b984d104762eaa037c0e301ca03e439880670ed211d40ed8657021e1d6c3b6807d05ce1d9c647841b12be0d8c0c0814b07b60f5c1ea8c290b2e105413285150c6e18e431288e503aa1dcc226873f09aa134422b84cd19460ac40378c27022a02fc2098af90a1215aa087c1d901c503e6033876901f20392071c0670ed2039407180f9867a1db2071c76f01c6195c178876c81c71dbc03e80e500ce1da423a848d0e62250447886210b2e054c03e88bf10aa054432b407d81c601f43a340e381ca08ac398407d80fa1d6c07186b701960502071c15b01c901f60ac80e480cf039403e86570eda03e43ad80e30d6e08cc1a18d7b05e21674173876f0c361d9c087874700ce0f540b0410f852e18a40b2810e82c301f432b876d01f21d6c07280e30d6e0b9c3b382971af616742b185cb006e0aa2087c48b0c4503e60ec876f0eda193c03ec1db00fa13c402f800e80fb1cc40ed800f00be13e407280490d6e1db41a1807d0ede144c001810f1ae60d8c0eb875b01f2353422a84dc821f012435b80e50bd2165c6bd875b031e043a0a9c1d70eb5054602486b681cb00040a8876f0eda054c17880e50cad054e0b486b702a21db43b8833f0ed21c6c00740e582a61d6c0b486b701ca1d1c11287710e6223cc0e98c5711221cfa0a9c1610eda05440a940e58ee212040a8876f0eda003c17886570006074c47983e901ca05ac019847282d701ec22e894f088e12a20b4c76d02a21bcc3b7415182a21d9c0e4877082a3076c0a8865682cf07643ad40f982f608cc6a585a10bca1db41a182e507320ca407c87670ed20a5c18285dc82c3075c32b415b846a1cc20acc2310e61054e178876e81c7) (ReplayFast.packedGroup 6 0x49c08f8d7911ed024601782a7000200b425581db0832242c1528c69030201bc06f80950196012c0a182570c520532037c2a7030200b420c8c691216076c00084ab013201543138c8f18f201642f087ff056e0e04093806e805f07641538001005a12ac05e802f000604c40be80a480eb00040c68049008e06540258101185d00b618d831f000211a41528655005a075c0ec80be805b0a9423481f9054e024427b84f900ea30241d883d3005a0942037c06f0a16014a048c18108e211bc0fc831f00020a9c048815d0286026410b82530a1602a2048c2fd00eb000c2388181054e0c7c237807501220a942348001017f012c321409181c610da03ac52b03b6034a008c0c700b60c540088025863a006a008c01d01e200445328a6111960c9401282df05da2344148405b80b60b241638bb080b729b41628a6880230b245cb801117450106121852703ae30bc0ec8157006a0a8c39980d6806b11c4020846f01ca07f4153807505460c5c0fc8c6b07da03bc01a831b0caa016c048850b007501d6020846f07da0c5c18f81d703f201d202dc04108de03940fe805a8143004c02a404d82060c3a020c1db086a10cc05081a108de03940fe82a303b207e4020831b009a0c5c18f80dd1812051c2a080530137142c048404d886a0c6c21980a101360682020c46f03b2076c07280bf03b603940fe81d501020104237804d00a503b621983c281cb0a9c0fe831f02150376253862881a71b6c05d40758c1e129c03a409b9916026a038c07100b200341f680d3062e0a72069c31f0216003466e805280e32844162831b141901b60888267046a00e4286817308ea034c1a08997089209bc10680e50ac20f5c1ed845700da01c42c681210db20fe463f40ab8a521892044c6b50b3e1ac2025c15f02ae1fb405540238f92008c33382ed0f6d008e07c80890e6e1f2402580230fa2097c42740238f92012c0118089009203b406e89e281db09d464484bd029216e43db80650dfd008e044873704ea01241b187c900961bfc4f182210b721e64644825f0d4612040f381d30fa2008c2564089870602243d186550fa2096c1b187c913c6012e025834300c6012c3e480fb01ee014c19f87c308fe03b207dc275009601241108799090203b666080ed0fa103e60eb87aa81db0374076833f0f86010c07f40ed84ea03b402989e30f32096c0cf87a281ef03dc3e1871b01fd03de110804b0f920cfc4af80dd80ca1eda064cc330a46137a020c0330081002e00582a70955002e0eb80bd0132002c06e82a701ee0b641568cab092e032207bc2c914dd03760eb80bd005e0a9c01b40c982ea2c7205ec001031a02f461784f103ae0a942de860e8017002c153800117fa2ee406481b3164600b40ca400b8016026459182a700022ff403584ab177206cc031400b80f2000c00082a5054e12ac5dc87ed019201ac5fe81b300162c8c0918be30f1e2a6c16d81330cb61dec174878a819301ac062c4ab00c502e64598782815323cc01d406586c619541b580b9018a0d8c2d780650976138c16c406583ae012436781710cba012405486f900c61ea436781db00f601d4047859d0b9e032468a82af00c9032617d8305065e1f02062c73501730dcc06281db01710316175873681730bb4328403b8bc2091c029400b800202e4213803b00b20b24062831d062a01e400f8beb17ea2ee40358bfd17ce0c94263839f0015031601d800100b20b1c1648bfa8077000402c80b9084e2a645378a81151e2a6c24b83b3058a002c54a8325007502e61f580b915022a6c54782a713b2000453781d903b601641628a95063a0c5403c810b150e0aac17688ca817303141538001017228ca062c3eb0002076415381db0116031458f82aa818b00045dc80b985920162035ccbb00d6014a05bc00111e502b60c980fa815311ac0b040a3802a0a6a049c01d0289023e13a80a280ef079c3884075875a121a037c5a70f19018e3e580630f9e0bac3dc406383b619a417687b8800f018c384870700de023c65980770dea1c34033825f00ea24942cd86130b4215a42cc82f10c8a143c0218703000e1bb4259824d04fa136c09d84d90852007c30e84790241001e383806f011e32cc03b86f50e1a019c12f89e300c61c24178864500ea010c66e8703124a16642be859d0b0e1b2c00384390dc21d141048479029e066404286d6811f1c1c031807500c618d4046c18700f6000c0494089819a046a037c0770dea018c38486cb0e9e1c2c6ab83dd011211541c187070306019c1728d4d016e1c0423b806f0dc1022603b874f1aae1bd4031870909ca0d8c06c870705ca257c3808cdd00be18d203bc1d70c6a018e0ec81050e0e018c0ed864505ce1c0420d88e500c61c1c37a807712be0d8c0ed864505ce1c0465980f7023a30b4647841911b20e441c782af04e6121a03bc70700c6076c03b8cdd111a24e203bc2d30a4a10dc031c3eb0e0e076c322806305ce1c02031c6f50d96076c32287070e1617dc2ce861b1aae0f541f380770112126c4af806308aa0d8c2dd40898e1601bc123805880ef1c2c290806303e63372031c7070dea04f44af847506c632cc07b8703023a04aa02cc0590546242c006863103b20224029800d00b20a940ed863103aa2c7c2a28cdd0a5a0a5c49c815b0e0e00f4445880080b3076c01b82a7163e))) (q (q (ReplayFast.packedGroup 6 0x4005806300a207646b581d50906216c02c8095012e02e401380fd059201aa028c1d900ca014405b80b880a301640058005024e07641c08051171a016c3c68b1f0169016e290871e80a30e0403280b70016001409381d900b60c6c1bf8051163e02d4049804a80cb002c031c1d90546016402380b900fd0146031806f00ca1e342d88050803f002c002400f80f6000c04b4005803e006c04c8a0d1422001426b80c700b20c7c272800e803f026c5078071000a284c50883b70132283409b84d7018e273c00f876313e1026e0028099141a04dc50884d7018e10b402c80670706220a04cc31b063a006c5098a11139e0c5450485a50009024e1d98181000a0f5418a8053063a0c6c5c2801b171e22e404940818bda08e40e880808043008442388dd000602b2007c099001d01c60fe8070811f108c0b7408b998a324a007c151001d02260d2807480a30db40c58bf9092a2fb200bc0510035000e0058003002e000408540178392106c0518089015622340008055055218c404581c9002e014a045c07d19ba157c07e80170116031a044c1c905460764044824703fa000c20d85bd03d2015a044c1c9054e0a8c0ec8059002e01fe008805280b7016c02c40179aae1be4176808e8007000c20d80a311cd000e04485290196033429084ed0392106c00b807f0b7a147414b8d070562000c199838514ee2f6c1648cdd17a1022620d843703f602240fd81c9083610dc051890f03b200d445b83e7054618a4084815f02ca01fc04f809d043e085c2f0803b0186026a001c00301a500f6001803c814b000c05240b98006150205ac003098102c60018138815b000c34140a98006082a04cc0030d4101860018060812f000c0b1409580060ea2047c003055502360018646810f000c307408380061aca03ec0030c9101ee0018caa80eb000c0ee40738006064202fc0030c990126001866a8087000c337403380061a7a018c0030d4900be0018690805b000c325402b80061aaa014c0030ce1009600186808043000c33e400f8d26000e0008002801b012c0db80048007075c0ed802110a201243a1817b005a003c0e98053000606b413f85990afa076c07f8049001a025466e88670fc214b401440038006016c06380f100490086007802d0042012404681770006076c0e9804300a600ac66e8717025203042af840500b61ffc063802708222ee42188353063a12441ec8ba30126006a010c02111e500b60168082804301ec010402d8092021c017802d12a100be01780750d1d00be0e9820e805b01240ed807d05d603543cc402185461082007c00f01ce020a007c383005a039c66584710ebe017c02982eb05c201240bb81db03a6003c09480c10abe023c2ce85990b0e00840518097006600c4391889b101a066c01740318162194a010c04903b61d0c44382a0801f074c17582e103b6010c296800f10a20a843de87e5100a00c4010405f87ca0dfc0738049070605dc0ed81d300a6017c38b87210f0a216445187eb008614b40478113111e202c06885a080bf01240ed80530e2e010c3a18343054100b6024838300ce001c0ed80e700be21f443d884700e616742cc85750b0e186c2be81d30fc21ed4016861707ba06ec2ad880080bf332c0738049000e076c04a828f10a22124425805f08ba1464421828b06620f743d340958092001c0ed889f00861d2a019c00308e500c60588598804f0c6c000805a800b287c0008a07004e00d401889d10592001451083b713e6304c300860713f2041c50c40278096001450f83b30002281c4e889f3059205b42fe853100660f7c24b8a18800b026404a8427013207ec50f89d1059200144f5800d18d5001604c8a1f13e60fdc4e882c9006227e401a8a21087a0edc0fd8a07032e08141518a15050a0f0401380ad0ada1b642a3858305d200140f14099809610b450f403183ee00c40a58095143e07e45108001140e012c24983b3013200c41628a1b0172059a04cc10b0172001a019c04b077a27ac1dd8a1507420ecc01981c5081227442bc89f2812b02540188001140e00d4510814b0546285418a8a170aee286204aca1f14360b1450d8031006a28844f989d10f36052c1db812e812324f40d3408988360a8c16d815702ca0a9c086408380920d6a03ac00305ea3444430404b83022f7c156800100ea012c0858006809700040c08a1d14f2022c0258bdf055a07fc25588b90d21012e0c08a1d01062f7c1628bd9062a0c6c5e68be1076e012c0188001171622e42d5404b81062f7c162804a810701240038075830228740008b8b01ea2f4a037c8b90189012e18e8bd8808f0fac2db40378112178c075402f844a0822016c87b10de1ed443e851b107900ae3208cbf019d00a62ec8800802b0c74272400b805a000415384ab002a000c017809900aa00a4015800b007601bc34e85e70105002e1538001005a005400182a500a612ac0ec800b006e32ac0358493055900be152802f03b201d2017c0010196050c001804b008e00b4279809503020a9400a8053054e00bc09182db015202ec04882d10c1d0246255878d0c8e2464171875c805f025401780d305a20364041402f84ae07b405a4015800602f402a802b0052005404c82a5012200bc1538001005a12ac0ee84b9195a107c2788213021d02f61528091005e01240d540a98c7a) (ReplayFast.packedGroup 5 0xe000800300720064002c03b00a5000e01c80830042000c01b85e1045e08c401e800c8007000400280750072020c001808501fa182c00e81f701b60054008401d803600a40998007012a0ba435c40038002001403a8039010632440d18077000607fc0fb801d002a02d200ec00114be2cac0258b8d012622e45c78b4b09f6054a001c00100ea00e40418c91034601dc00181cb039a00140e2801d016a01a40398047007e016200ec04b0002001400d801d14be2cac5c6809307ee07040a982cb0d8500f612c84e70f261bc201cc00b006b000458f40298052006a016c8d3010d004603a8085002100ae0338cdd0ba90096141875f1a6d0046010808d017a0ba4008400f807a01d401a8041001e00ac012802d0486014a007c075010600e4007802d0486007a016c2210059003e020800e806b021c14b8009006a0aa2020c03d010608d41a1800100a5008e0e8802280770aa402d80a48053014c078801e802b0c7c00a4023804600ec01482ed00f500ee011803b05de010a01dc2eb004500d6050829700aa128427f80a2805f198c0db81b11641008e024806505e21f82008c82f014d0026004804100ad002600880bf018203b401a82a3010e002405181c70562239a008c0b9078a02fc07680bb00020a8c153810b007601d4008802301c216f406140238216013401180f3015500460298005002200ba01dc1d1195a11f4047803b061202a202bc2a300f201d2011c023006701ac11a822b012d006611080cd0f1e033411083830bc2055405b8075003202bc20f892c803301d406681550396000c00c821500ae0c6c32a4019834613a410d81e90032046402e80b307610096003833f0065008601080ad01310086056802505de0082055c2ef000d01a6233806880bf002c3df402d808223ca003c05f005a0bac0034079995a021a035c06b045202aa00bc01b00f2005c24a8af6811300e4018400380060222011c0030045029600180a48187000c0a040ad800602b2043c003010d030600189548107000c04140bf8006159205ec0030b5902ee0018c6a8173000c1f64075800601d205bc0030a55017e001805e8157000c393409f8006226204ec0030f09026e00187208067000c0194031800600c204cc00310b1025e00186e4812b000c35f402b800600aa014c003005101fe001883480f7000c3f54071800618fa037c003115101ae001880e80cb000c3f14063800622aa02dc003052e021a02cc47100ad01460018299010d011e6198401076100f6001800705da0bac02f40098012027c0bc402f800e00f41a18545007200ba001c00103b2016400180510ffe011c05c40518006)) (q (ReplayFast.packedGroup 3 0x3f4005801900be003401784d30d9a01840998016803700dc1c5800b0551003e041800f0136018c037803100e2027c03f806d0139004e0018001040200dc009852309fa137c06484b70042014419b4013800223cc01b800b163e004c041800b01fa00e400f860b003604cc0088029000e0bc435e40398106017c00680e909a600ba019c08300be03a420281028033007c00d80530052182c09986ba8027000401b82010032013c00983ad079e0a7c37580208023020c019800f0022007a01bc023000700044798002800b00e4002400f838a003a010c1c5012100760e2808a803307140d340038016000a008c0890135) (q (ReplayFast.packedGroup 2 0x5c01140078016000c00882550002004c0068471006e23cc18d8081001e001c177802a800f001c058807d0089004600088f3006e004c008800d08e20c6c00e80330382009c03340138016042a006c003006e00040058013001a009400bc38b0551003600082010026000c0f3800b163e020c479801b0bda) (ReplayFast.packedGroup 1 0x4800b0006000412188f28003001c18f800100060034003803503ee23340028015007100160008004800f002c001800703120554016800d8006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17963 : (runProg 6 (evenMask 217) (s17963,get4 s17963 0) p17963).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6441 := (m.poolC false [24, 53] [30] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6485 := (m.poolC false [27, 53] [30] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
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
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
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
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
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
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h40 h82 h84 h86 h88 h94 h98 h100 h104 h106 h108 h112
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u82 (R u65 Z71 65) 82) 98)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u82 Z1103 82) 86) 88)
  have u70 := (R u88 (R u86 (R u82 Z1114 82) 86) 88)
  have u118 := (R u88 (R u86 (R u82 Z1115 82) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u102 := (R u106 (R u100 (R u98 Z1749 98) 100) 106)
  have u114 := (R u106 (R u100 (R u98 Z1752 98) 100) 106)
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u90 := (R (R (R u82 (R (R Z914 u66 66) u81 81) 82) u84 84) u114 114)
  have u26 := (R u90 Z1288 90)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s17963 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5621 u102 102) u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R u90 Z1337 90) u94 94),Z6814,(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,(R (R Z2750 u85 85) u118 118),Z3814⟩,⟨⟨(R u79 Z343 79),(R Z5814 u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u88 Z1649 88),(R Z7008 u70 70),(R u88 Z1649 88),(R u88 Z1649 88)⟩,(R u127 Z3051 127),(R Z4855 u112 112)⟩,⟨⟨Z593,Z6148,Z593,Z593⟩,⟨(R Z2107 u42 42),Z7171,(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u127 Z3258 127),(R Z5021 u102 102)⟩,⟨⟨(R u15 Z767 15),(R Z6595 u118 118),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u106 Z2381 106),(R Z7634 u94 94),(R u106 Z2381 106),(R u106 Z2381 106)⟩,Z3560,(R Z5183 u112 112)⟩⟩,⟨⟨⟨Z88,(R Z5674 u102 102),Z88,Z88⟩,⟨Z1394,(R Z6838 u94 94),Z1394,Z1394⟩,(R u127 Z2849 127),Z3864⟩,⟨⟨(R u65 Z446 65),Z5862,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1817 u97 97),(R Z7057 u94 94),(R Z1817 u97 97),(R Z1817 u97 97)⟩,Z3097,Z4892⟩,⟨⟨(R u79 Z657 79),Z6248,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R u106 Z2185 106) u108 108),Z7396,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,(R u127 Z3292 127),(R Z5051 u112 112)⟩,⟨⟨Z941,(R Z6675 u108 108),Z941,Z941⟩,⟨(R u49 Z2514 49),Z7675,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3618,(R (R Z5249 u84 84) u102 102)⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z5717 u102 102),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u90 Z1432 90),(R (R Z6899 u70 70) u118 118),(R u90 Z1432 90),(R u90 Z1432 90)⟩,(R u49 Z2932 49),(R Z4734 u84 84)⟩,⟨⟨(R u90 Z491 90),(R Z6011 u108 108),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1933,(R Z7102 u108 108),Z1933,Z1933⟩,(R u127 Z3163 127),Z4919⟩,⟨⟨(R Z719 u70 70),(R Z6430 u108 108),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z2252,(R (R Z7477 u85 85) u118 118),Z2252,Z2252⟩,Z3353,Z5101⟩,⟨⟨(R Z1046 u22 22),Z6707,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u49 Z2610 49),(R Z7702 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3694,(R (R Z5299 u84 84) u112 112)⟩⟩,⟨⟨⟨Z262,Z5751,Z262,Z262⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z6973 u70 70),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,(R (R Z2991 u26 26) u42 42),(R (R Z4775 u84 84) u102 102)⟩,⟨⟨(R u79 Z550 79),(R (R Z6082 u70 70) u108 108),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u40 Z2033 40),(R (R Z7123 u94 94) u108 108),(R u40 Z2033 40),(R u40 Z2033 40)⟩,(R Z3226 u94 94),(R Z4982 u102 102)⟩,⟨⟨(R u79 Z749 79),(R Z6512 u94 94),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2347,(R (R Z7586 u94 94) u118 118),Z2347,Z2347⟩,Z3432,Z5145⟩,⟨⟨(R Z1256 u26 26),(R Z6737 u94 94),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2670 u36 36),(R Z7731 u94 94),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3756,(R (R Z5477 u102 102) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z5640,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1366,Z6823,Z1366,Z1366⟩,(R Z2776 u22 22),Z3830⟩,⟨⟨(R u40 Z360 40),Z5825,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7027 u70 70) u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u127 Z3062 127),(R Z4868 u102 102)⟩,⟨⟨(R Z614 u108 108),Z6159,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u106 Z2113 106),Z7331,(R u106 Z2113 106),(R u106 Z2113 106)⟩,(R u127 Z3263 127),(R Z5026 u102 102)⟩,⟨⟨(R u79 Z787 79),Z6620,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7639 u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3579,(R Z5189 u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5679 u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1402,(R Z6874 u108 108),Z1402,Z1402⟩,(R u40 Z2862 40),Z3875⟩,⟨⟨(R u65 Z452 65),(R Z5869 u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),(R Z7070 u85 85),(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,(R Z3120 u108 108),(R Z4900 u112 112)⟩,⟨⟨Z669,(R Z6276 u108 108),Z669,Z669⟩,⟨Z2197,(R Z7422 u85 85),Z2197,Z2197⟩,(R u127 Z3299 127),Z5056⟩,⟨⟨(R (R Z965 u81 81) u84 84),(R (R Z6682 u108 108) u118 118),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R u49 Z2524 49),(R Z7679 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3644,(R (R Z5264 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z5722 u102 102),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1447,(R Z6931 u70 70),Z1447,Z1447⟩,(R u113 Z2952 113),Z4745⟩,⟨⟨(R u106 Z498 106),(R Z6022 u118 118),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u40 Z1940 40),Z7106,(R u40 Z1940 40),(R u40 Z1940 40)⟩,Z3177,(R Z4926 u84 84)⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z6444 u118 118),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R (R Z2266 u36 36) u42 42),(R (R Z7486 u85 85) u118 118),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,Z3373,Z5125⟩,⟨⟨(R Z1154 u24 24),(R Z6715 u70 70),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u113 Z2624 113),(R Z7711 u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3704,(R (R Z5307 u84 84) u112 112)⟩⟩,⟨⟨⟨(R Z272 u22 22),(R Z5793 u102 102),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6978 u70 70),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u106 (R u90 Z3001 90) 106),(R Z4782 u84 84)⟩,⟨⟨(R u79 Z557 79),(R Z6092 u70 70),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u40 Z2040 40),(R Z7127 u94 94),(R u40 Z2040 40),(R u40 Z2040 40)⟩,(R u63 Z3233 63),Z4990⟩,⟨⟨(R u79 Z753 79),(R Z6520 u94 94),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2352,(R Z7618 u108 108),Z2352,Z2352⟩,Z3456,(R Z5159 u102 102)⟩,⟨⟨(R u90 Z1264 90),Z6767,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u100 Z2681 100),(R (R Z7810 u108 108) u118 118),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3764,Z5497⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5652,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1377,(R Z6827 u118 118),Z1377,Z1377⟩,(R u63 Z2815 63),Z3845⟩,⟨⟨(R u88 Z396 88),(R Z5833 u112 112),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R Z1787 u36 36),(R Z7031 u70 70),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z3085,(R Z4874 u102 102)⟩,⟨⟨(R u15 Z621 15),(R Z6164 u118 118),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z2121,(R Z7341 u118 118),Z2121,Z2121⟩,(R u63 Z3268 63),(R Z5032 u112 112)⟩,⟨⟨(R Z810 u112 112),Z6659,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7654,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3598,(R Z5210 u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5695,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1412,Z6882,Z1412,Z1412⟩,(R Z2881 u24 24),Z3883⟩,⟨⟨(R Z480 u26 26),(R Z5954 u70 70),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1912,(R Z7079 u85 85),Z1912,Z1912⟩,(R u63 Z3127 63),(R Z4904 u84 84)⟩,⟨⟨Z685,Z6290,Z685,Z685⟩,⟨Z2214,(R (R Z7429 u85 85) u108 108),Z2214,Z2214⟩,Z3320,(R (R Z5064 u84 84) u102 102)⟩,⟨⟨Z978,(R Z6687 u108 108),Z978,Z978⟩,⟨(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114),(R Z7683 u118 118),(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114)⟩,Z3651,(R (R Z5277 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5729,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R Z1494 u85 85) u94 94),(R (R Z6945 u70 70) u85 85),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,(R u113 Z2958 113),(R Z4751 u84 84)⟩,⟨⟨(R u15 Z518 15),(R Z6032 u70 70),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z2003,Z7112,Z2003,Z2003⟩,Z3194,(R Z4934 u84 84)⟩,⟨⟨(R u15 Z741 15),(R Z6474 u108 108),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2321,Z7575,Z2321,Z2321⟩,Z3380,Z5130⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),(R (R Z6720 u70 70) u94 94),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u113 Z2636 113),(R (R Z7723 u94 94) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3725,(R Z5311 u84 84)⟩⟩,⟨⟨⟨(R u15 Z309 15),(R Z5804 u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6983 u70 70) u94 94),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u106 (R u90 Z3010 90) 106),Z4810⟩,⟨⟨Z580,(R Z6100 u70 70),Z580,Z580⟩,⟨(R u40 Z2050 40),Z7151,(R u40 Z2050 40),(R u40 Z2050 40)⟩,(R u127 Z3250 127),Z5000⟩,⟨⟨(R u15 Z759 15),(R Z6531 u94 94),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2362,(R Z7624 u108 108),Z2362,Z2362⟩,Z3505,(R Z5163 u102 102)⟩,⟨⟨(R u90 Z1271 90),(R Z6781 u85 85),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u49 Z2701 49),(R (R Z7846 u108 108) u118 118),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3774,Z5596⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z5660,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z1389,(R (R Z6834 u94 94) u108 108),Z1389,Z1389⟩,(R u127 Z2837 127),Z3858⟩,⟨⟨(R u1 Z415 1),(R Z5857 u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u100 Z1797 100),(R Z7035 u70 70),(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z3093,Z4880⟩,⟨⟨(R u79 Z646 79),(R Z6234 u85 85),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u106 (R u98 Z2171 98) 106),(R Z7350 u94 94),(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,(R u63 Z3272 63),Z5045⟩,⟨⟨Z917,(R Z6667 u118 118),Z917,Z917⟩,⟨Z2477,Z7659,Z2477,Z2477⟩,Z3614,(R Z5244 u84 84)⟩⟩,⟨⟨⟨Z158,(R Z5704 u112 112),Z158,Z158⟩,⟨(R u90 Z1421 90),(R Z6889 u70 70),(R u90 Z1421 90),(R u90 Z1421 90)⟩,Z2912,(R Z4155 u102 102)⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z5984,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R (R Z1920 u97 97) u102 102),(R Z7096 u94 94),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,(R u127 Z3152 127),Z4913⟩,⟨⟨Z691,(R Z6336 u85 85),Z691,Z691⟩,⟨(R Z2240 u108 108),(R (R (R Z7439 u85 85) u94 94) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3325,(R Z5071 u84 84)⟩,⟨⟨(R (R Z991 u18 18) u24 24),(R Z6696 u118 118),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨Z2594,(R Z7687 u118 118),Z2594,Z2594⟩,Z3689,(R (R Z5283 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5747 u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1503,(R (R Z6966 u70 70) u108 108),Z1503,Z1503⟩,(R Z2986 u42 42),(R Z4764 u112 112)⟩,⟨⟨(R u79 Z539 79),(R Z6052 u70 70),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z2027 u104 104),(R Z7116 u118 118),(R Z2027 u104 104),(R Z2027 u104 104)⟩,Z3200,Z4960⟩,⟨⟨(R u79 Z745 79),(R Z6485 u118 118),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2342,(R Z7582 u94 94),Z2342,Z2342⟩,Z3415,Z5137⟩,⟨⟨(R u88 (R u86 Z1223 86) 88),(R Z6730 u70 70),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2660,(R Z7727 u94 94),Z2660,Z2660⟩,Z3732,(R Z5455 u102 102)⟩⟩,⟨⟨⟨(R u79 Z328 79),(R Z5810 u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1628 u24 24),(R (R Z6989 u70 70) u94 94),(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u63 Z3037 63),Z4847⟩,⟨⟨Z588,Z6124,Z588,Z588⟩,⟨(R u40 (R Z2056 u36 36) 40),(R (R Z7165 u108 108) u118 118),(R u40 (R Z2056 u36 36) 40),(R u40 (R Z2056 u36 36) 40)⟩,(R u127 Z3254 127),(R Z5008 u112 112)⟩,⟨⟨(R u15 Z763 15),(R Z6584 u108 108),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2369 u42 42),(R Z7628 u118 118),(R Z2369 u42 42),(R Z2369 u42 42)⟩,Z3517,Z5169⟩,⟨⟨(R u90 (R u82 Z1323 82) 90),(R Z6807 u94 94),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨(R u49 Z2713 49),Z7850,(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3799,Z5605⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5623 u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1341,(R Z6816 u118 118),Z1341,Z1341⟩,Z2755,Z3816⟩,⟨⟨(R u79 Z344 79),(R Z5815 u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1655 u94 94),(R (R Z7011 u70 70) u108 108),(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R u127 Z3056 127),Z4856⟩,⟨⟨Z599,(R Z6150 u108 108),Z599,Z599⟩,⟨(R Z2108 u42 42),(R Z7172 u118 118),(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u127 Z3259 127),(R Z5023 u102 102)⟩,⟨⟨(R u15 Z768 15),Z6599,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u106 Z2393 106),(R Z7635 u94 94),(R u106 Z2393 106),(R u106 Z2393 106)⟩,Z3561,Z5186⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5676 u102 102) u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1399,(R Z6854 u118 118),Z1399,Z1399⟩,(R u127 Z2850 127),Z3866⟩,⟨⟨(R u65 Z447 65),(R Z5863 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u100 (R u98 Z1847 98) 100),(R Z7066 u118 118),(R u100 (R u98 Z1847 98) 100),(R u100 (R u98 Z1847 98) 100)⟩,Z3106,Z4893⟩,⟨⟨(R u79 Z658 79),(R Z6250 u94 94),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z2189,(R Z7397 u118 118),Z2189,Z2189⟩,(R u127 Z3294 127),(R Z5052 u112 112)⟩,⟨⟨Z960,(R Z6676 u108 108),Z960,Z960⟩,⟨(R u49 Z2515 49),(R Z7676 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3619,(R Z5255 u84 84)⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z5719 u102 102),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u90 Z1433 90),(R Z6900 u70 70),(R u90 Z1433 90),(R u90 Z1433 90)⟩,(R u113 Z2940 113),Z4740⟩,⟨⟨(R u106 Z492 106),(R Z6012 u108 108),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1934,Z7103,Z1934,Z1934⟩,(R u127 Z3164 127),Z4920⟩,⟨⟨(R Z720 u94 94),Z6436,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z2261,(R (R (R Z7481 u85 85) u108 108) u118 118),Z2261,Z2261⟩,Z3357,Z5115⟩,⟨⟨(R Z1048 u22 22),(R Z6711 u118 118),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u113 Z2621 113),(R (R Z7703 u94 94) u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3697,(R Z5300 u84 84)⟩⟩,⟨⟨⟨(R Z268 u22 22),Z5752,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z6974 u70 70),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,(R u106 Z2994 106),(R Z4776 u84 84)⟩,⟨⟨(R u79 Z551 79),(R (R Z6084 u70 70) u108 108),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u40 Z2034 40),(R Z7124 u94 94),(R u40 Z2034 40),(R u40 Z2034 40)⟩,(R (R Z3227 u94 94) u118 118),(R Z4987 u112 112)⟩,⟨⟨(R u79 Z750 79),(R (R Z6514 u94 94) u108 108),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2348,(R Z7587 u94 94),Z2348,Z2348⟩,Z3434,Z5146⟩,⟨⟨(R Z1259 u26 26),Z6744,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2673 u36 36),(R (R Z7732 u94 94) u118 118),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3760,(R Z5478 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5647 u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1369,(R Z6824 u108 108),Z1369,Z1369⟩,(R Z2777 u22 22),Z3832⟩,⟨⟨(R u40 Z366 40),Z5826,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1765,(R (R Z7028 u70 70) u108 108),Z1765,Z1765⟩,(R u127 Z3063 127),(R Z4870 u102 102)⟩,⟨⟨(R Z615 u108 108),Z6160,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u106 Z2115 106),(R Z7332 u94 94),(R u106 Z2115 106),(R u106 Z2115 106)⟩,Z3264,(R Z5027 u102 102)⟩,⟨⟨(R u79 Z789 79),Z6628,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7640 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3587,Z5190⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5683 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1403,(R (R Z6876 u108 108) u118 118),Z1403,Z1403⟩,(R u40 Z2865 40),Z3880⟩,⟨⟨Z455,(R Z5870 u112 112),Z455,Z455⟩,⟨Z1871,(R (R Z7071 u85 85) u94 94),Z1871,Z1871⟩,(R Z3121 u108 108),Z4901⟩,⟨⟨Z671,Z6280,Z671,Z671⟩,⟨Z2198,(R (R Z7423 u85 85) u94 94),Z2198,Z2198⟩,(R Z3316 u112 112),(R Z5060 u84 84)⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R (R Z6683 u108 108) u118 118),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u113 Z2530 113),(R (R Z7680 u108 108) u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3645,(R Z5265 u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),(R Z5723 u102 102),(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,⟨Z1452,(R (R Z6934 u70 70) u85 85),Z1452,Z1452⟩,(R u113 Z2953 113),(R Z4747 u112 112)⟩,⟨⟨(R u106 (R u90 Z501 90) 106),(R Z6023 u118 118),(R u106 (R u90 Z501 90) 106),(R u106 (R u90 Z501 90) 106)⟩,⟨Z1944,(R Z7107 u94 94),Z1944,Z1944⟩,Z3182,(R (R Z4928 u84 84) u102 102)⟩,⟨⟨(R u15 Z727 15),Z6447,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z2268 u36 36) u42 42),(R Z7567 u94 94),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,Z3375,Z5126⟩,⟨⟨(R u88 Z1161 88),(R (R Z6716 u70 70) u85 85),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u113 Z2633 113),(R (R Z7718 u94 94) u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3706,(R (R Z5308 u84 84) u112 112)⟩⟩,⟨⟨⟨(R Z273 u22 22),(R Z5794 u102 102),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6979 u70 70),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u106 Z3003 106),(R Z4804 u102 102)⟩,⟨⟨Z562,(R (R Z6095 u70 70) u118 118),Z562,Z562⟩,⟨(R u40 Z2044 40),(R Z7143 u118 118),(R u40 Z2044 40),(R u40 Z2044 40)⟩,(R u63 Z3247 63),Z4991⟩,⟨⟨(R u79 Z754 79),(R Z6524 u94 94),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2356,Z7620,Z2356,Z2356⟩,Z3460,(R Z5160 u102 102)⟩,⟨⟨(R u90 Z1265 90),(R Z6768 u94 94),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u100 Z2690 100),(R Z7842 u118 118),(R u100 Z2690 100),(R u100 Z2690 100)⟩,Z3765,(R Z5503 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5654 u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1381,Z6828,Z1381,Z1381⟩,(R u63 Z2821 63),Z3847⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z5834 u112 112),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R Z1788 u36 36),(R (R Z7032 u70 70) u118 118),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z3086,(R Z4875 u102 102)⟩,⟨⟨(R u15 Z622 15),Z6166,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z2135 u97 97),(R Z7344 u94 94),(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R u63 Z3269 63),Z5033⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6660,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7656,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3601,(R Z5236 u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5701,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1413,(R Z6883 u118 118),Z1413,Z1413⟩,(R u88 Z2892 88),Z3885⟩,⟨⟨(R Z481 u42 42),(R Z5956 u70 70),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1917,(R (R Z7080 u85 85) u118 118),Z1917,Z1917⟩,(R u63 Z3128 63),Z4909⟩,⟨⟨Z688,Z6292,Z688,Z688⟩,⟨(R Z2236 u108 108),(R Z7430 u85 85),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3322,(R Z5068 u84 84)⟩,⟨⟨Z979,(R Z6688 u108 108),Z979,Z979⟩,⟨(R u49 Z2542 49),Z7684,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3661,(R (R Z5279 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5731,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z6959 u70 70),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,Z2961,Z4756⟩,⟨⟨(R u15 Z519 15),(R Z6038 u70 70),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z2015,(R Z7113 u108 108),Z2015,Z2015⟩,Z3195,(R Z4935 u84 84)⟩,⟨⟨(R u79 Z742 79),(R Z6476 u108 108),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2326,(R Z7576 u118 118),Z2326,Z2326⟩,Z3397,(R Z5134 u112 112)⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),(R (R Z6726 u70 70) u108 108),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2645,(R (R Z7724 u94 94) u108 108),Z2645,Z2645⟩,Z3726,(R Z5312 u84 84)⟩⟩,⟨⟨⟨(R u15 Z315 15),(R Z5805 u102 102),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6986 u70 70) u94 94),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,Z3018,(R Z4829 u102 102)⟩,⟨⟨Z581,Z6106,Z581,Z581⟩,⟨(R u40 (R Z2051 u36 36) 40),(R Z7161 u118 118),(R u40 (R Z2051 u36 36) 40),(R u40 (R Z2051 u36 36) 40)⟩,(R u127 Z3251 127),Z5001⟩,⟨⟨(R u15 Z760 15),Z6579,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2363,(R (R Z7625 u108 108) u118 118),Z2363,Z2363⟩,Z3508,(R Z5164 u102 102)⟩,⟨⟨(R Z1287 u81 81),(R (R Z6782 u85 85) u94 94),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u49 Z2705 49),(R Z7847 u108 108),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3793,Z5597⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5661,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1390,(R Z6835 u94 94),Z1390,Z1390⟩,(R u127 Z2840 127),Z3860⟩,⟨⟨(R u1 Z426 1),(R Z5858 u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u100 Z1798 100),(R (R Z7036 u70 70) u118 118),(R u100 Z1798 100),(R u100 Z1798 100)⟩,Z3094,Z4881⟩,⟨⟨(R u79 Z647 79),Z6242,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u106 (R u98 Z2179 98) 106),(R (R Z7351 u94 94) u118 118),(R u106 (R u98 Z2179 98) 106),(R u106 (R u98 Z2179 98) 106)⟩,(R u63 Z3273 63),Z5046⟩,⟨⟨Z922,Z6671,Z922,Z922⟩,⟨(R u49 Z2509 49),Z7663,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3615,(R Z5245 u84 84)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z5705,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u90 Z1423 90),(R (R Z6890 u70 70) u94 94),(R u90 Z1423 90),(R u90 Z1423 90)⟩,(R u49 Z2920 49),(R (R Z4605 u102 102) u112 112)⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z5988 u94 94),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨(R (R Z1922 u97 97) u102 102),Z7098,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,(R u127 Z3153 127),Z4915⟩,⟨⟨Z694,(R (R Z6344 u85 85) u118 118),Z694,Z694⟩,⟨Z2241,(R (R Z7440 u85 85) u94 94),Z2241,Z2241⟩,Z3327,(R Z5072 u84 84)⟩,⟨⟨(R (R Z992 u18 18) u24 24),Z6699,(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R u49 Z2597 49),(R Z7699 u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3690,(R (R Z5284 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5748 u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1504,(R Z6967 u70 70),Z1504,Z1504⟩,(R (R Z2988 u26 26) u42 42),Z4766⟩,⟨⟨(R u79 Z543 79),(R Z6054 u70 70),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z2028 u104 104),Z7117,(R Z2028 u104 104),(R Z2028 u104 104)⟩,Z3201,(R Z4962 u112 112)⟩,⟨⟨(R u79 Z746 79),(R Z6486 u118 118),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2343,(R (R Z7583 u94 94) u108 108),Z2343,Z2343⟩,Z3417,(R Z5139 u102 102)⟩,⟨⟨(R u88 (R u86 Z1224 86) 88),(R Z6733 u85 85),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2662,(R (R Z7728 u94 94) u118 118),Z2662,Z2662⟩,Z3735,Z5462⟩⟩,⟨⟨⟨(R u79 Z335 79),(R (R Z5811 u102 102) u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1629,(R (R (R Z6990 u70 70) u94 94) u118 118),Z1629,Z1629⟩,(R u127 Z3045 127),Z4848⟩,⟨⟨Z589,(R Z6126 u94 94),Z589,Z589⟩,⟨Z2083,(R Z7166 u108 108),Z2083,Z2083⟩,(R u127 Z3255 127),Z5009⟩,⟨⟨(R u15 Z764 15),Z6588,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z2371 u42 42),(R Z7630 u118 118),(R Z2371 u42 42),(R Z2371 u42 42)⟩,Z3524,Z5170⟩,⟨⟨(R u90 (R u82 Z1328 82) 90),Z6809,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u49 Z2719 49),(R Z7851 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3810,Z5606⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5628 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1343,Z6817,Z1343,Z1343⟩,Z2767,Z3817⟩,⟨⟨(R u79 Z346 79),(R Z5816 u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7024 u70 70),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u127 Z3057 127),Z4857⟩,⟨⟨Z608,(R Z6152 u108 108),Z608,Z608⟩,⟨(R u106 Z2110 106),(R Z7295 u85 85),(R u106 Z2110 106),(R u106 Z2110 106)⟩,(R u127 Z3260 127),(R Z5024 u102 102)⟩,⟨⟨(R u79 Z785 79),Z6600,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z7637 u94 94),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,Z3572,(R Z5187 u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5677 u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1400,(R Z6872 u118 118),Z1400,Z1400⟩,(R u127 Z2852 127),Z3868⟩,⟨⟨(R u65 Z449 65),(R Z5865 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u100 (R u98 Z1848 98) 100),Z7067,(R u100 (R u98 Z1848 98) 100),(R u100 (R u98 Z1848 98) 100)⟩,Z3115,(R Z4898 u112 112)⟩,⟨⟨(R u79 Z659 79),Z6260,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2191,(R Z7411 u85 85),Z2191,Z2191⟩,(R u127 Z3295 127),(R Z5053 u112 112)⟩,⟨⟨Z961,(R Z6679 u108 108),Z961,Z961⟩,⟨(R u49 Z2518 49),Z7677,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3620,(R Z5257 u84 84)⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z5720 u102 102),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u90 Z1436 90),(R Z6920 u70 70),(R u90 Z1436 90),(R u90 Z1436 90)⟩,(R u113 Z2943 113),(R Z4742 u102 102)⟩,⟨⟨(R u106 (R u90 Z495 90) 106),Z6019,(R u106 (R u90 Z495 90) 106),(R u106 (R u90 Z495 90) 106)⟩,⟨(R u40 Z1938 40),Z7104,(R u40 Z1938 40),(R u40 Z1938 40)⟩,(R u127 Z3165 127),(R Z4924 u84 84)⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z6441 u118 118),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R (R Z2263 u36 36) u42 42),(R (R Z7482 u85 85) u108 108),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,Z3359,Z5116⟩,⟨⟨Z1129,(R Z6712 u118 118),Z1129,Z1129⟩,⟨(R u113 Z2622 113),(R Z7704 u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3699,(R Z5301 u84 84)⟩⟩,⟨⟨⟨(R Z270 u22 22),(R Z5790 u102 102),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6976 u70 70),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u106 Z2997 106),(R (R Z4780 u84 84) u112 112)⟩,⟨⟨(R u79 Z555 79),(R Z6087 u70 70),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u40 Z2038 40),(R Z7125 u94 94),(R u40 Z2038 40),(R u40 Z2038 40)⟩,(R (R Z3228 u94 94) u118 118),Z4988⟩,⟨⟨(R u79 Z751 79),(R (R Z6515 u94 94) u108 108),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2350,(R Z7603 u118 118),Z2350,Z2350⟩,Z3437,Z5147⟩,⟨⟨(R Z1260 u26 26),(R Z6746 u118 118),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2678,(R (R Z7789 u108 108) u118 118),Z2678,Z2678⟩,Z3762,(R Z5484 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5648 u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1375,Z6825,Z1375,Z1375⟩,(R Z2778 u22 22),Z3842⟩,⟨⟨(R Z374 u24 24),(R Z5828 u112 112),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1782,(R (R (R Z7029 u70 70) u108 108) u118 118),Z1782,Z1782⟩,Z3071,(R (R Z4872 u102 102) u112 112)⟩,⟨⟨(R Z616 u108 108),(R Z6162 u118 118),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u106 Z2116 106),(R Z7338 u108 108),(R u106 Z2116 106),(R u106 Z2116 106)⟩,(R u63 Z3265 63),(R Z5028 u102 102)⟩,⟨⟨(R u79 Z790 79),(R Z6655 u108 108),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7641 u94 94) u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3589,Z5191⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5685,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1404,(R Z6879 u118 118),Z1404,Z1404⟩,(R u40 Z2871 40),Z3881⟩,⟨⟨Z459,(R Z5871 u112 112),Z459,Z459⟩,⟨Z1894,(R Z7074 u85 85),Z1894,Z1894⟩,(R Z3122 u108 108),Z4902⟩,⟨⟨Z676,Z6283,Z676,Z676⟩,⟨Z2209,(R Z7425 u85 85),Z2209,Z2209⟩,Z3317,(R Z5061 u84 84)⟩,⟨⟨(R (R Z967 u81 81) u84 84),(R (R Z6684 u108 108) u118 118),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u113 Z2531 113),(R Z7681 u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3647,(R Z5266 u84 84)⟩⟩,⟨⟨⟨Z194,(R Z5724 u102 102),Z194,Z194⟩,⟨Z1470,(R (R (R Z6941 u70 70) u85 85) u108 108),Z1470,Z1470⟩,(R u113 Z2955 113),Z4748⟩,⟨⟨(R u106 (R u90 Z504 90) 106),Z6027,(R u106 (R u90 Z504 90) 106),(R u106 (R u90 Z504 90) 106)⟩,⟨(R u40 Z1978 40),Z7109,(R u40 Z1978 40),(R u40 Z1978 40)⟩,Z3183,(R Z4931 u84 84)⟩,⟨⟨(R u15 Z732 15),Z6460,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2300,Z7569,Z2300,Z2300⟩,Z3376,Z5127⟩,⟨⟨(R u88 Z1162 88),(R Z6718 u70 70),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u113 Z2634 113),(R Z7720 u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3716,(R (R Z5309 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u15 Z305 15),(R Z5795 u102 102),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6980 u70 70) u118 118),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u90 Z3004 90),Z4805⟩,⟨⟨Z565,(R (R Z6096 u70 70) u118 118),Z565,Z565⟩,⟨(R u40 Z2045 40),Z7144,(R u40 Z2045 40),(R u40 Z2045 40)⟩,(R u127 Z3248 127),(R Z4993 u102 102)⟩,⟨⟨(R u79 Z755 79),(R (R Z6526 u94 94) u118 118),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2357,(R Z7621 u118 118),Z2357,Z2357⟩,Z3465,(R (R Z5161 u102 102) u112 112)⟩,⟨⟨(R u90 Z1267 90),(R Z6777 u118 118),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R (R Z2695 u84 84) u114 114),(R Z7843 u108 108),(R (R Z2695 u84 84) u114 114),(R (R Z2695 u84 84) u114 114)⟩,Z3767,(R Z5504 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5655,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1382,(R Z6830 u94 94),Z1382,Z1382⟩,(R u63 Z2826 63),Z3848⟩,⟨⟨Z406,Z5835,Z406,Z406⟩,⟨(R Z1789 u36 36),(R Z7033 u70 70),(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z3087,Z4877⟩,⟨⟨(R u15 Z634 15),Z6167,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u106 (R u98 Z2167 98) 106),(R (R Z7348 u94 94) u108 108),(R u106 (R u98 Z2167 98) 106),(R u106 (R u98 Z2167 98) 106)⟩,(R u63 Z3270 63),Z5034⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6663,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7657,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3604,(R (R Z5238 u84 84) u102 102)⟩⟩,⟨⟨⟨Z139,(R Z5702 u112 112),Z139,Z139⟩,⟨Z1414,(R (R Z6886 u70 70) u85 85),Z1414,Z1414⟩,(R u88 Z2903 88),Z3886⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z5960,(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨(R (R Z1918 u97 97) u102 102),(R Z7081 u85 85),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,(R u63 Z3140 63),Z4910⟩,⟨⟨Z689,(R (R Z6330 u85 85) u108 108),Z689,Z689⟩,⟨(R Z2237 u108 108),(R Z7431 u85 85),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3323,(R (R Z5069 u84 84) u112 112)⟩,⟨⟨Z980,Z6692,Z980,Z980⟩,⟨(R u49 Z2543 49),(R Z7685 u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3663,(R (R (R Z5281 u84 84) u102 102) u112 112)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5739 u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1496 u94 94),(R (R Z6960 u70 70) u94 94),(R Z1496 u94 94),(R Z1496 u94 94)⟩,Z2965,Z4757⟩,⟨⟨(R u15 Z529 15),(R Z6040 u70 70),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R Z2024 u104 104),Z7114,(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3196,(R Z4936 u84 84)⟩,⟨⟨(R u79 Z743 79),Z6480,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2330,Z7577,Z2330,Z2330⟩,Z3412,Z5135⟩,⟨⟨(R u88 (R u86 Z1212 86) 88),(R Z6727 u70 70),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2647,(R (R (R Z7725 u94 94) u108 108) u118 118),Z2647,Z2647⟩,Z3729,(R Z5445 u102 102)⟩⟩,⟨⟨⟨(R u15 Z318 15),(R Z5806 u102 102),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1606,(R (R (R Z6987 u70 70) u94 94) u108 108),Z1606,Z1606⟩,(R u63 Z3024 63),Z4838⟩,⟨⟨Z585,Z6108,Z585,Z585⟩,⟨(R u40 (R Z2052 u36 36) 40),(R Z7163 u108 108),(R u40 (R Z2052 u36 36) 40),(R u40 (R Z2052 u36 36) 40)⟩,(R u127 Z3252 127),(R Z5003 u102 102)⟩,⟨⟨(R u15 Z761 15),Z6580,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2364,(R Z7626 u108 108),Z2364,Z2364⟩,Z3510,Z5166⟩,⟨⟨(R u90 (R u82 Z1316 82) 90),(R (R Z6791 u85 85) u118 118),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R u49 Z2706 49),(R (R Z7848 u108 108) u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3794,(R Z5599 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5662,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1392,(R Z6836 u94 94),Z1392,Z1392⟩,(R u127 Z2846 127),Z3861⟩,⟨⟨(R u65 Z440 65),(R Z5859 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u100 Z1799 100),Z7055,(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z3095,(R Z4890 u112 112)⟩,⟨⟨(R u79 Z648 79),Z6244,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u106 (R u98 Z2180 98) 106),(R Z7391 u108 108),(R u106 (R u98 Z2180 98) 106),(R u106 (R u98 Z2180 98) 106)⟩,(R u63 Z3274 63),Z5049⟩,⟨⟨Z925,Z6672,Z925,Z925⟩,⟨(R u49 Z2510 49),(R Z7665 u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3616,(R Z5246 u84 84)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z5706,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u90 Z1424 90),(R (R Z6896 u70 70) u108 108),(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R u49 Z2921 49),(R (R Z4607 u102 102) u112 112)⟩,⟨⟨(R u90 Z488 90),Z5996,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u40 Z1927 40),Z7099,(R u40 Z1927 40),(R u40 Z1927 40)⟩,(R u127 Z3154 127),(R Z4917 u112 112)⟩,⟨⟨Z695,Z6416,Z695,Z695⟩,⟨Z2248,(R (R Z7443 u85 85) u94 94),Z2248,Z2248⟩,Z3328,Z5090⟩,⟨⟨(R Z995 u24 24),Z6700,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u49 Z2598 49),(R (R Z7700 u94 94) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3691,(R (R Z5288 u84 84) u112 112)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),(R Z5749 u112 112),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1510,(R Z6970 u70 70),Z1510,Z1510⟩,(R (R Z2989 u26 26) u42 42),Z4767⟩,⟨⟨(R u79 Z544 79),(R (R Z6060 u70 70) u94 94),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z2029,(R Z7119 u94 94),Z2029,Z2029⟩,(R Z3224 u118 118),Z4964⟩,⟨⟨(R u79 Z747 79),(R Z6487 u118 118),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2344,(R Z7584 u94 94),Z2344,Z2344⟩,Z3418,Z5140⟩,⟨⟨(R u88 (R Z1233 u84 84) 88),Z6735,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2665,(R Z7729 u94 94),Z2665,Z2665⟩,Z3743,(R Z5473 u102 102)⟩⟩,⟨⟨⟨(R u79 Z340 79),(R (R Z5812 u102 102) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1630 u24 24),(R (R Z6991 u70 70) u94 94),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u127 Z3049 127),(R Z4850 u102 102)⟩,⟨⟨Z590,Z6136,Z590,Z590⟩,⟨(R Z2104 u42 42),(R Z7168 u118 118),(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R u127 Z3256 127),Z5010⟩,⟨⟨(R u15 Z765 15),Z6591,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2374 u42 42),Z7631,(R Z2374 u42 42),(R Z2374 u42 42)⟩,Z3536,Z5171⟩,⟨⟨(R u90 (R u82 Z1329 82) 90),Z6812,(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨(R u113 Z2738 113),(R Z7852 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3811,Z5607⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5639 u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1364,(R Z6818 u94 94),Z1364,Z1364⟩,(R Z2775 u22 22),Z3823⟩,⟨⟨Z353,(R Z5824 u112 112),Z353,Z353⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7026 u70 70),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u127 Z3061 127),Z4858⟩,⟨⟨(R Z613 u108 108),Z6156,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u106 Z2112 106),Z7320,(R u106 Z2112 106),(R u106 Z2112 106)⟩,(R u127 Z3261 127),(R (R Z5025 u102 102) u112 112)⟩,⟨⟨(R u79 Z786 79),(R Z6612 u108 108),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2401,(R (R Z7638 u94 94) u108 108),Z2401,Z2401⟩,Z3575,(R Z5188 u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5678 u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1401,Z6873,Z1401,Z1401⟩,Z2859,Z3874⟩,⟨⟨(R u65 Z450 65),Z5868,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u100 (R u98 Z1860 98) 100),(R Z7069 u85 85),(R u100 (R u98 Z1860 98) 100),(R u100 (R u98 Z1860 98) 100)⟩,(R Z3118 u108 108),(R Z4899 u112 112)⟩,⟨⟨(R u79 Z660 79),Z6272,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2193,(R (R Z7412 u85 85) u94 94),Z2193,Z2193⟩,(R u127 Z3297 127),Z5054⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R Z6680 u108 108),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u49 Z2522 49),(R Z7678 u108 108),(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3642,(R (R Z5259 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u100 Z176 100),(R (R Z5721 u102 102) u112 112),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R Z1445 u84 84),(R Z6929 u70 70),(R Z1445 u84 84),(R Z1445 u84 84)⟩,(R u113 Z2947 113),Z4743⟩,⟨⟨(R u90 Z497 90),Z6020,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u40 Z1939 40),(R Z7105 u118 118),(R u40 Z1939 40),(R u40 Z1939 40)⟩,(R u127 Z3166 127),(R Z4925 u84 84)⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R Z6443 u118 118),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R (R Z2264 u36 36) u42 42),(R (R Z7484 u85 85) u118 118),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,Z3372,(R Z5118 u102 102)⟩,⟨⟨Z1141,(R Z6713 u70 70),Z1141,Z1141⟩,⟨(R u113 Z2623 113),(R Z7709 u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3703,(R (R Z5303 u84 84) u112 112)⟩⟩,⟨⟨⟨(R Z271 u22 22),(R (R Z5792 u102 102) u112 112),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6977 u70 70) u108 108),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u90 Z2998 90),(R Z4781 u84 84)⟩,⟨⟨(R u79 Z556 79),(R Z6088 u70 70),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u40 Z2039 40),(R (R Z7126 u94 94) u118 118),(R u40 Z2039 40),(R u40 Z2039 40)⟩,(R (R Z3229 u94 94) u118 118),Z4989⟩,⟨⟨(R u79 Z752 79),(R Z6519 u94 94),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2351,Z7604,Z2351,Z2351⟩,Z3451,(R Z5157 u102 102)⟩,⟨⟨(R u90 Z1262 90),Z6747,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u100 Z2679 100),(R Z7796 u118 118),(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3763,(R Z5495 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5650,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1376,Z6826,Z1376,Z1376⟩,(R Z2779 u22 22),Z3843⟩,⟨⟨(R u88 Z385 88),(R Z5832 u112 112),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R Z1786 u36 36),(R (R Z7030 u70 70) u108 108),(R Z1786 u36 36),(R Z1786 u36 36)⟩,Z3074,(R Z4873 u102 102)⟩,⟨⟨(R Z617 u108 108),(R Z6163 u118 118),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u106 Z2119 106),Z7340,(R u106 Z2119 106),(R u106 Z2119 106)⟩,(R u63 Z3266 63),Z5030⟩,⟨⟨(R u79 Z792 79),(R Z6656 u108 108),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7642 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3591,Z5192⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5686,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1411,(R Z6881 u118 118),Z1411,Z1411⟩,(R u40 Z2873 40),Z3882⟩,⟨⟨Z470,(R Z5947 u118 118),Z470,Z470⟩,⟨Z1911,(R Z7078 u85 85),Z1911,Z1911⟩,(R Z3123 u108 108),Z4903⟩,⟨⟨Z679,(R Z6286 u118 118),Z679,Z679⟩,⟨Z2212,(R Z7426 u85 85),Z2212,Z2212⟩,Z3318,(R Z5062 u84 84)⟩,⟨⟨(R Z969 u81 81),(R Z6686 u108 108),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u113 Z2534 113),Z7682,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3649,(R Z5267 u84 84)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5728 u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1471,(R (R (R Z6944 u70 70) u85 85) u118 118),Z1471,Z1471⟩,(R u113 Z2956 113),Z4749⟩,⟨⟨Z512,Z6028,Z512,Z512⟩,⟨(R u40 Z1983 40),Z7110,(R u40 Z1983 40),(R u40 Z1983 40)⟩,Z3188,(R (R Z4933 u84 84) u112 112)⟩,⟨⟨(R u15 Z735 15),Z6472,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2301,(R Z7573 u108 108),Z2301,Z2301⟩,Z3378,(R Z5129 u102 102)⟩,⟨⟨(R Z1181 u85 85),(R Z6719 u70 70),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R u113 Z2635 113),(R (R Z7721 u94 94) u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3719,(R Z5310 u84 84)⟩⟩,⟨⟨⟨(R u15 Z308 15),(R (R Z5803 u102 102) u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6981 u70 70),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u106 (R u90 Z3007 90) 106),(R Z4809 u112 112)⟩,⟨⟨Z579,(R Z6099 u70 70),Z579,Z579⟩,⟨(R u40 Z2046 40),(R Z7150 u118 118),(R u40 Z2046 40),(R u40 Z2046 40)⟩,(R u127 Z3249 127),Z4999⟩,⟨⟨(R u79 Z757 79),(R (R Z6528 u94 94) u118 118),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2358,(R Z7623 u108 108),Z2358,Z2358⟩,Z3498,(R Z5162 u102 102)⟩,⟨⟨(R u90 Z1268 90),Z6778,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2700,(R Z7845 u108 108),Z2700,Z2700⟩,Z3773,(R Z5589 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5659 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1388,(R Z6833 u94 94),Z1388,Z1388⟩,(R u127 Z2834 127),Z3854⟩,⟨⟨(R u1 Z414 1),(R Z5853 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u100 Z1796 100),(R (R Z7034 u70 70) u118 118),(R u100 Z1796 100),(R u100 Z1796 100)⟩,Z3091,(R Z4879 u112 112)⟩,⟨⟨(R u79 Z645 79),Z6168,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u106 (R u98 Z2170 98) 106),(R Z7349 u94 94),(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,(R u63 Z3271 63),Z5044⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6664,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 Z2465 40),(R Z7658 u118 118),(R u40 Z2465 40),(R u40 Z2465 40)⟩,Z3613,(R (R Z5243 u84 84) u112 112)⟩⟩,⟨⟨⟨Z141,(R Z5703 u112 112),Z141,Z141⟩,⟨(R Z1420 u26 26),(R Z6888 u70 70),(R Z1420 u26 26),(R Z1420 u26 26)⟩,(R (R Z2906 u104 104) u118 118),(R Z4153 u102 102)⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z5968,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R (R Z1919 u97 97) u102 102),Z7095,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,(R u127 Z3151 127),(R Z4912 u102 102)⟩,⟨⟨Z690,(R (R Z6332 u85 85) u108 108),Z690,Z690⟩,⟨(R Z2238 u108 108),(R (R Z7432 u85 85) u118 118),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3324,(R Z5070 u84 84)⟩,⟨⟨Z990,(R Z6695 u118 118),Z990,Z990⟩,⟨(R u49 Z2546 49),Z7686,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3680,(R (R Z5282 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5741,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1497 u85 85) u94 94),(R Z6965 u70 70),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,Z2966,(R Z4759 u102 102)⟩,⟨⟨(R u15 Z531 15),(R (R Z6044 u70 70) u85 85),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z2025 u104 104),Z7115,(R Z2025 u104 104),(R Z2025 u104 104)⟩,Z3197,(R Z4957 u102 102)⟩,⟨⟨(R u79 Z744 79),Z6483,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2339,(R Z7579 u94 94),Z2339,Z2339⟩,Z3413,Z5136⟩,⟨⟨(R u88 (R u86 Z1222 86) 88),(R Z6728 u70 70),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2656,(R (R Z7726 u94 94) u108 108),Z2656,Z2656⟩,Z3730,Z5452⟩⟩,⟨⟨⟨(R u15 Z320 15),(R (R Z5807 u102 102) u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1627 u24 24),(R (R Z6988 u70 70) u94 94),(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R u63 Z3025 63),(R Z4840 u102 102)⟩,⟨⟨Z586,(R Z6112 u85 85),Z586,Z586⟩,⟨(R u40 (R Z2053 u36 36) 40),(R Z7164 u108 108),(R u40 (R Z2053 u36 36) 40),(R u40 (R Z2053 u36 36) 40)⟩,(R u127 Z3253 127),Z5006⟩,⟨⟨(R u15 Z762 15),(R Z6583 u108 108),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2368,Z7627,Z2368,Z2368⟩,Z3512,(R Z5168 u112 112)⟩,⟨⟨(R u90 (R u82 Z1322 82) 90),(R Z6792 u85 85),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u49 Z2707 49),(R Z7849 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3797,(R Z5604 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z5672 u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1393,(R (R Z6837 u94 94) u118 118),Z1393,Z1393⟩,(R u127 Z2847 127),Z3863⟩,⟨⟨(R u65 Z441 65),Z5860,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u100 Z1800 100),Z7056,(R u100 Z1800 100),(R u100 Z1800 100)⟩,Z3096,Z4891⟩,⟨⟨(R u79 Z656 79),Z6246,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u106 (R u98 Z2182 98) 106),(R Z7395 u118 118),(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,(R u127 Z3291 127),Z5050⟩,⟨⟨Z926,(R Z6674 u108 108),Z926,Z926⟩,⟨(R u49 Z2511 49),Z7674,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3617,(R Z5247 u84 84)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z5707,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1426,(R Z6898 u70 70),Z1426,Z1426⟩,(R u49 Z2929 49),(R Z4709 u112 112)⟩,⟨⟨(R u106 Z489 106),Z6007,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u40 Z1928 40),Z7101,(R u40 Z1928 40),(R u40 Z1928 40)⟩,(R u127 Z3162 127),Z4918⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z6428,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z2249,(R (R Z7459 u85 85) u118 118),Z2249,Z2249⟩,Z3352,(R Z5093 u102 102)⟩,⟨⟨(R Z1045 u22 22),(R Z6704 u118 118),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u49 Z2606 49),(R Z7701 u94 94),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3692,(R Z5289 u84 84)⟩⟩,⟨⟨⟨Z249,Z5750,Z249,Z249⟩,⟨Z1516,(R (R Z6971 u70 70) u94 94),Z1516,Z1516⟩,(R (R Z2990 u26 26) u42 42),(R Z4773 u84 84)⟩,⟨⟨(R u79 Z545 79),(R Z6068 u70 70),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u40 Z2032 40),(R Z7122 u94 94),(R u40 Z2032 40),(R u40 Z2032 40)⟩,(R (R Z3225 u94 94) u118 118),Z4980⟩,⟨⟨(R u79 Z748 79),Z6492,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2345,(R Z7585 u94 94),Z2345,Z2345⟩,Z3420,(R Z5144 u112 112)⟩,⟨⟨Z1235,Z6736,Z1235,Z1235⟩,⟨(R Z2668 u36 36),(R (R Z7730 u94 94) u118 118),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3745,(R Z5475 u102 102)⟩⟩,⟨⟨⟨(R u79 Z341 79),(R (R Z5813 u102 102) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1631 u24 24),(R Z7006 u70 70),(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u127 Z3050 127),Z4851⟩,⟨⟨Z591,Z6147,Z591,Z591⟩,⟨(R Z2105 u42 42),(R Z7170 u118 118),(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R u127 Z3257 127),Z5011⟩,⟨⟨(R u15 Z766 15),Z6592,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u106 Z2380 106),(R Z7632 u118 118),(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3553,(R Z5179 u112 112)⟩,⟨⟨(R u90 (R u82 Z1334 82) 90),(R Z6813 u108 108),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,(R u113 Z2743 113),Z3813,(R Z5617 u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17963 ok17963)
