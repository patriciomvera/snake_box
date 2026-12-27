import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1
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
private def s35277 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342673) (lf 945832893064970252) (lf 57349)) (node (lf 1400995) (lf 702645106632753168) (lf 7453367414664683094076) (lf 1400995)) (node (lf 1071978770998050958) (lf 9297996781644673400884) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13577380161132323242088) (lf 1062930883168428052) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13624254603) (lf 3359103) (lf 972858889278521364) (lf 13624254603)) (node (lf 64325255864371) (lf 963883575726948368) (lf 9003074072938827055186) (lf 64325255864371)) (node (lf 9076798002144061571270) (lf 1008908577555349562) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 113643749955258445145505848) (lf 129755190755366) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 810733704834072708) (lf 900827138327379996) (lf 134148203675684) (lf 810733704834072708)) (node (lf 94905178124558541550665754) (lf 109961363914776) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839492374438441861148) (lf 8265123239698251857992) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 909407) (lf 120959097602104) (lf 909407) (lf 909407))) (node (node (lf 85837127663781805736230924) (lf 117658683621440) (lf 7969876238833885413418) (lf 85837127663781805736230924)) (node (lf 1026930679425286276) (lf 113260167282716) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7852564517) (lf 666609717040283660) (lf 7852564517) (lf 7852564517)) (node (lf 3195173) (lf 972888583004946506) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1204359) (lf 3391835) (lf 8117450174931155845132) (lf 1204359)) (node (lf 10994520702000933650442) (lf 10469212176) (lf 8707836083671761879100) (lf 10994520702000933650442)) (node (lf 6107619411) (lf 12080513076) (lf 6107619411) (lf 6107619411)) (node (lf 9224480056519836713138) (lf 107764957872164) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10537246859) (lf 107214463729680) (lf 882786897804951572) (lf 10537246859)) (node (lf 64324987297813) (lf 1135043453861691408) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510288921) (lf 9298167921729048674362) (lf 6510288921) (lf 6510288921)) (node (lf 16980599019) (lf 972870984376451114) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429642887) (lf 107214463729710) (lf 1062957271447273508) (lf 14429642887)) (node (lf 33539064504349) (lf 927825093638864920) (lf 33539064504349) (lf 33539064504349)) (node (lf 1827035) (lf 119861129461846) (lf 1827035) (lf 1827035)) (node (lf 9445859000902036996286) (lf 945860937725395004) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8117414157133615939724) (lf 1117002671837872200) (lf 7969876243231931924530) (lf 8117414157133615939724)) (node (lf 127008023060679) (lf 819754091852234798) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500738633) (lf 1004410478438940684) (lf 66527500738633) (lf 66527500738633)) (node (lf 3506479) (lf 1004423677276291154) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1155205) (lf 3342691) (lf 81367618846740) (lf 1155205)) (node (lf 129754989936780) (lf 12214255632) (lf 8707809066472044118084) (lf 129754989936780)) (node (lf 5973368901) (lf 900819985864589366) (lf 5973368901) (lf 5973368901)) (node (lf 9298276040563618513076) (lf 120952655151140) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 3422740499) (lf 123158389325840) (lf 9002983966861419020308) (lf 3422740499)) (node (lf 65424767508519) (lf 6715425574329711493144) (lf 65424767508519) (lf 65424767508519)) (node (lf 136903761928345) (lf 16643981376) (lf 136903761928345) (lf 136903761928345)) (node (lf 114852675792889672658419772) (lf 882803389875388466) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10805780629) (lf 1135006073083625524) (lf 1098999263142838308) (lf 10805780629)) (node (lf 12685058205) (lf 1008892084880785436) (lf 12685058205) (lf 12685058205)) (node (lf 942181) (lf 963883577471844430) (lf 942181) (lf 942181)) (node (lf 3187075) (lf 1004413780731969604) (lf 3187075) (lf 3187075))) (node (node (lf 1319063) (lf 16913031292) (lf 972885277557686328) (lf 1319063)) (node (lf 5973286981) (lf 981894675969933358) (lf 5973286981) (lf 5973286981)) (node (lf 16040960235) (lf 122604942589964) (lf 16040960235) (lf 16040960235)) (node (lf 3506491) (lf 1062968266563772504) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1646727) (lf 3252619) (lf 6936741465019331723284) (lf 1646727)) (node (lf 100617462112403) (lf 138546787123216) (lf 9002983994349209714758) (lf 100617462112403)) (node (lf 6241689621) (lf 123157516910646) (lf 6241689621) (lf 6241689621)) (node (lf 16577880247) (lf 105015977410598) (lf 16577880247) (lf 16577880247))) (node (node (lf 29139004497941) (lf 963877532842246168) (lf 846774590507466788) (lf 29139004497941)) (node (lf 35737953542169) (lf 8264961083723387158552) (lf 35737953542169) (lf 35737953542169)) (node (lf 9224371956933029675210) (lf 138546787516480) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139104664527037) (lf 1098976173398679602) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14698111123) (lf 900827140340645946) (lf 972886377069330470) (lf 14698111123)) (node (lf 11806492703664705601568) (lf 7379535384781250838556) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1892515) (lf 9150593986731289870426) (lf 1892515) (lf 1892515)) (node (lf 3293461) (lf 1098986069003329604) (lf 3293461) (lf 3293461))) (node (node (lf 6509830173) (lf 1008926174237950042) (lf 972892974139195448) (lf 6509830173)) (node (lf 120410416439435) (lf 1135030259721961518) (lf 120410416439435) (lf 120410416439435)) (node (lf 1639378441600868458) (lf 1004406080929234964) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3162439) (lf 134148204068959) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 90119) (lf 3293523) (lf 9002812825677532119052) (lf 90119)) (node (lf 1315106069256880132) (lf 900803493189845008) (lf 882808888037507132) (lf 1315106069256880132)) (node (lf 7583948873) (lf 1008905279020466228) (lf 7583948873) (lf 7583948873)) (node (lf 7986896947) (lf 1099000914557960212) (lf 7986896947) (lf 7986896947))) (node (node (lf 13624369291) (lf 3473791) (lf 1098959680723943444) (lf 13624369291)) (node (lf 29140480991253) (lf 1117005965339246608) (lf 1062968266563846232) (lf 29140480991253)) (node (lf 9076798001593970114710) (lf 109963645616186) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315284696) (lf 134148203995174) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 5838675991) (lf 13087506460) (lf 945859281344233508) (lf 5838675991)) (node (lf 138001394393267) (lf 900803495874592792) (lf 138001394393267) (lf 138001394393267)) (node (lf 139103322218653) (lf 1008916275210747976) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105583) (lf 129749620613176) (lf 2105583) (lf 2105583))) (node (node (lf 121506572230797) (lf 136350381572160) (lf 882803388063350834) (lf 121506572230797)) (node (lf 56630151028807) (lf 10469900316) (lf 56630151028807) (lf 56630151028807)) (node (lf 16443547845) (lf 122604942032908) (lf 16443547845) (lf 16443547845)) (node (lf 3326245) (lf 111063493050442) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1335435) (lf 3342685) (lf 7969885229540465754124) (lf 1335435)) (node (lf 15772115115) (lf 376848) (lf 1062952873401057340) (lf 15772115115)) (node (lf 6107586579) (lf 8265105214304626065460) (lf 6107586579) (lf 6107586579)) (node (lf 68727597867061) (lf 108858027065380) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1140973579) (lf 107214866432016) (lf 7969885233938512265236) (lf 1140973579)) (node (lf 134702859460787) (lf 7379400274593406222360) (lf 134702859460787) (lf 134702859460787)) (node (lf 66526963769369) (lf 927851479636181056) (lf 66526963769369) (lf 66526963769369)) (node (lf 16846315707) (lf 105014769811498) (lf 16846315707) (lf 16846315707))) (node (node (lf 31337759301653) (lf 113262784528430) (lf 108858631045156) (lf 31337759301653)) (node (lf 68723839311925) (lf 963853890657894424) (lf 68723839311925) (lf 68723839311925)) (node (lf 6510321753) (lf 138552827412566) (lf 6510321753) (lf 6510321753)) (node (lf 8658067521) (lf 990896933999181884) (lf 8658067521) (lf 8658067521))) (node (node (lf 270359) (lf 13826023502) (lf 9002983983354093436978) (lf 270359)) (node (lf 8486466157489772093634) (lf 12214255662) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13282160193960349040712) (lf 909832137485139980) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3227955) (lf 1062964968028889170) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13221601413) (lf 3309929) (lf 945837291111481364) (lf 13221601413)) (node (lf 11142328850567594852366) (lf 1116992771199516688) (lf 8707836088069808390212) (lf 11142328850567594852366)) (node (lf 7852499027) (lf 981884780365217846) (lf 7852499027) (lf 7852499027)) (node (lf 1135043461982748852) (lf 14966128676) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 10134659219) (lf 138549404860432) (lf 3758407716) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 7896017195049270280216) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1117012018962432152) (lf 113257214492736) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 114852675792886373586534460) (lf 945860937054306354) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 972865490711134356) (lf 900819991971561526) (lf 1098976173398310950) (lf 972865490711134356)) (node (lf 1135011022429913244) (lf 810733699129049116) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 876611) (lf 1008919573745631310) (lf 876611) (lf 876611)) (node (lf 3293443) (lf 972885284470063172) (lf 3293443) (lf 3293443))) (node (node (lf 1269911) (lf 113257214492707) (lf 1098986069003108408) (lf 1269911)) (node (lf 119310502125765) (lf 14362001454) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040943819) (lf 1098955282677751820) (lf 16040943819) (lf 16040943819)) (node (lf 3408193) (lf 1099000919121363032) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1646745) (lf 3449251) (lf 6936777493816350752788) (lf 1646745)) (node (lf 102816619585683) (lf 981894675969933328) (lf 8117513259410799607882) (lf 102816619585683)) (node (lf 1761367) (lf 9150512902146787754038) (lf 1761367) (lf 1761367)) (node (lf 9150697582724241866934) (lf 122608700391462) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 83417800140907063963435012) (lf 1116982327987077144) (lf 97863514603556) (lf 83417800140907063963435012)) (node (lf 11511056563710617616408) (lf 7379535382582227583000) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 9224371956382669815962) (lf 123158724870216) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445872513900345131196) (lf 122608163455032) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1286173) (lf 963877535123947578) (lf 1098997064119549990) (lf 1286173)) (node (lf 581699) (lf 9150422815860589019164) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 1117015860944175200) (lf 1990851) (lf 1990851)) (node (lf 3490073) (lf 945864779774967878) (lf 3490073) (lf 3490073))) (node (node (lf 4362346513) (lf 119854284357699) (lf 1098993765584617528) (lf 4362346513)) (node (lf 1053955576127045770) (lf 7379517383576880857140) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16980484325) (lf 891794096455729172) (lf 16980484325) (lf 16980484325)) (node (lf 3293511) (lf 1099008066416705644) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548883) (lf 3359063) (lf 972854491232010252) (lf 548883)) (node (lf 56628540203047) (lf 1008889885857349648) (lf 7969903270327254335548) (lf 56628540203047)) (node (lf 7583948817) (lf 109963242962996) (lf 7583948817) (lf 7583948817)) (node (lf 16846332147) (lf 122606955348004) (lf 16846332147) (lf 16846332147))) (node (node (lf 15944059559947) (lf 1335363) (lf 8117414150532183326740) (lf 15944059559947)) (node (lf 33538930286613) (lf 1135024762163740688) (lf 1099008059235991656) (lf 33538930286613)) (node (lf 8120901719) (lf 119859250413626) (lf 8120901719) (lf 8120901719)) (node (lf 140754200477912) (lf 860290894329774122) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 5838921751) (lf 981874339434151964) (lf 1062952873400696868) (lf 5838921751)) (node (lf 9224227824150620029098) (lf 119856968712216) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138553297944732) (lf 1135017065582559304) (lf 138553297944732) (lf 138553297944732)) (node (lf 2056431) (lf 134155384815672) (lf 2056431) (lf 2056431))) (node (node (lf 121506840682637) (lf 13423370312) (lf 97863514652722) (lf 121506840682637)) (node (lf 98531217821735768226848834) (lf 8043744272225569259548) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7047274567) (lf 765688908842614796) (lf 7047274567) (lf 7047274567)) (node (lf 3309863) (lf 1098989372571549770) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7158066364012550996100) (lf 3440993) (lf 9002983962463372509196) (lf 7158066364012550996100)) (node (lf 1400973) (lf 98960341893136) (lf 891820485338775620) (lf 1400973)) (node (lf 120410953375891) (lf 1008905280094470196) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104933028083) (lf 122609103093796) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5301985295) (lf 1335312) (lf 7969939277134040809492) (lf 5301985295)) (node (lf 134153036538034) (lf 819738698689396760) (lf 134153036538034) (lf 134153036538034)) (node (lf 136904298930391) (lf 109958679560256) (lf 136904298930391) (lf 136904298930391)) (node (lf 9298289549712696230074) (lf 1098983323848310826) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10330573015638421454868) (lf 98966985769012) (lf 972892974139195428) (lf 10330573015638421454868)) (node (lf 11658900736126696767540) (lf 9150566928849641881624) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 141302345441441) (lf 138553095848026) (lf 141302345441441) (lf 141302345441441)) (node (lf 8657969249) (lf 1062954528037240892) (lf 8657969249) (lf 8657969249))) (node (node (lf 221199) (lf 14631329882) (lf 972880879511109688) (lf 221199)) (node (lf 8486466157489704943750) (lf 1116992771199516718) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 1004418175020449804) (lf 1925227) (lf 1925227)) (node (lf 3359031) (lf 1098993765584724050) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4765048839) (lf 3244397) (lf 1062930883167944724) (lf 4765048839)) (node (lf 32439150206995) (lf 1135009369000722448) (lf 1098986069003403332) (lf 32439150206995)) (node (lf 7852417045) (lf 1135007169977516086) (lf 7852417045) (lf 7852417045)) (node (lf 7986896951) (lf 134153237332004) (lf 7986896951) (lf 7986896951))) (node (node (lf 12013723795) (lf 837759151089598488) (lf 134148203528228) (lf 12013723795)) (node (lf 1107989974220161174) (lf 9297969744653746339864) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 104576584825608357357961290) (lf 1117010363385823296) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 139105067180253) (lf 1004423675128807474) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 3959644179) (lf 963877534855512118) (lf 6979780646) (lf 3959644179)) (node (lf 516151) (lf 8264952078723155656732) (lf 516151) (lf 516151)) (node (lf 1892581) (lf 981902374027870294) (lf 1892581) (lf 1892581)) (node (lf 3178765) (lf 1004423676336767044) (lf 3178765) (lf 3178765))) (node (node (lf 1237135) (lf 981902379597906006) (lf 1062958370958917688) (lf 1237135)) (node (lf 118760746303684) (lf 16912449582) (lf 118760746303684) (lf 118760746303684)) (node (lf 15772246187) (lf 122605478903828) (lf 15772246187) (lf 15772246187)) (node (lf 3522881) (lf 1062972122370768988) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1812045835) (lf 3187075) (lf 7969795161945964691476) (lf 1812045835)) (node (lf 8929061901273753084066) (lf 1135017065582231568) (lf 9003002010946742485066) (lf 8929061901273753084066)) (node (lf 103367511432038939215052822) (lf 9150566945342316298294) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528306077753) (lf 122609103093798) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 86321931657349) (lf 810737553593761820) (lf 107756703383588) (lf 86321931657349)) (node (lf 1531963) (lf 900803493190172696) (lf 1531963) (lf 1531963)) (node (lf 53332555816989) (lf 7896134315027861192776) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445872510601273245884) (lf 108858027065400) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 51129237020685) (lf 102265521045562) (lf 846770192461004842) (lf 51129237020685)) (node (lf 1630403) (lf 1008892084880932892) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 12818571320) (lf 7315726437) (lf 7315726437)) (node (lf 3440925) (lf 1004423676470984774) (lf 3440925) (lf 3440925))) (node (node (lf 15100813469) (lf 1135026965952036954) (lf 1098997064119550008) (lf 15100813469)) (node (lf 5302214727) (lf 819754095744565300) (lf 5302214727) (lf 5302214727)) (node (lf 7449731119) (lf 1004418175557320724) (lf 7449731119) (lf 7449731119)) (node (lf 3244363) (lf 6936642381429482881036) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1204357) (lf 3539287) (lf 1098955282677432332) (lf 1204357)) (node (lf 10847144912192639614982) (lf 810733698323546128) (lf 945859282820808764) (lf 10847144912192639614982)) (node (lf 7584096273) (lf 113261777895476) (lf 7584096273) (lf 7584096273)) (node (lf 16577880243) (lf 14965735460) (lf 16577880243) (lf 16577880243))) (node (node (lf 1206973497100812292) (lf 89620666875920) (lf 7305793440084505690132) (lf 1206973497100812292)) (node (lf 64325255864341) (lf 123152819290128) (lf 64325255864341) (lf 64325255864341)) (node (lf 66526426882121) (lf 138550948364346) (lf 66526426882121) (lf 66526426882121)) (node (lf 8389615675) (lf 891817740988891178) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429659287) (lf 107212853608476) (lf 945863679390810148) (lf 14429659287)) (node (lf 1548349) (lf 138548666662936) (lf 1548349) (lf 1548349)) (node (lf 778331) (lf 123159127523406) (lf 778331) (lf 778331)) (node (lf 2023647) (lf 891816086688284732) (lf 2023647) (lf 2023647))) (node (node (lf 121508719730829) (lf 981894683016511560) (lf 7748479285549995622450) (lf 121508719730829)) (node (lf 98531217821735768159698950) (lf 9298140883638609985564) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911047) (lf 122604942196748) (lf 16040911047) (lf 16040911047)) (node (lf 3309867) (lf 972892974609006674) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630618117) (lf 3162467) (lf 9003074034455920082956) (lf 4630618117)) (node (lf 1548429) (lf 1008905279020367888) (lf 9002920942854914785348) (lf 1548429)) (node (lf 1089988771729391762) (lf 102266795671606) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 139104933028021) (lf 118760074313764) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1224996691971784716) (lf 117660831105040) (lf 9002956945263654748180) (lf 1224996691971784716)) (node (lf 1499191) (lf 963853888912736280) (lf 1499191) (lf 1499191)) (node (lf 136903762043033) (lf 14362001472) (lf 136903762043033) (lf 136903762043033)) (node (lf 68727329366077) (lf 860290894866645042) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10330573028833030774804) (lf 963869287243235380) (lf 990910671452045348) (lf 10330573028833030774804)) (node (lf 139100906021045) (lf 1116976278525575192) (lf 139100906021045) (lf 139100906021045)) (node (lf 1153045214564941984) (lf 16643981424) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249050849) (lf 891820484734795844) (lf 17249050849) (lf 17249050849))) (node (node (lf 778263) (lf 1597552) (lf 1098981670956531768) (lf 778263)) (node (lf 57729259987013) (lf 524334) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315742763) (lf 990896930777956364) (lf 7315742763) (lf 7315742763)) (node (lf 3277113) (lf 118760074444888) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13355835527) (lf 3285391) (lf 972858889278373908) (lf 13355835527)) (node (lf 92487031319406406334308386) (lf 119852807749648) (lf 8117513257211776352326) (lf 92487031319406406334308386)) (node (lf 7852466245) (lf 8265042165009354391606) (lf 7852466245) (lf 7852466245)) (node (lf 16712130791) (lf 105015306240038) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161436819) (lf 10939990040) (lf 882798990016725028) (lf 14161436819)) (node (lf 66524279136309) (lf 100065759117336) (lf 66524279136309) (lf 66524279136309)) (node (lf 121510733439131) (lf 123152819290176) (lf 121510733439131) (lf 121510733439131)) (node (lf 141304224719037) (lf 1062947375842844722) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10537361547) (lf 100066497790006) (lf 945863679390810150) (lf 10537361547)) (node (lf 70922862567481) (lf 819740898383806492) (lf 70922862567481) (lf 70922862567481)) (node (lf 1876131) (lf 9150593984532266614870) (lf 1876131) (lf 1876131)) (node (lf 3408145) (lf 1062957277017636932) (lf 3408145) (lf 3408145))) (node (node (lf 8191210140627507527822) (lf 1117010366271782998) (lf 990902974870536248) (lf 8191210140627507527822)) (node (lf 12175328513094792527882) (lf 1117010363385823278) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 68727060930661) (lf 860285395295158292) (lf 68727060930661) (lf 68727060930661)) (node (lf 3227973) (lf 129755190755432) (lf 3227973) (lf 3227973)))) (node (node (node (lf 5033517067) (lf 3416479) (lf 846758097833099284) (lf 5033517067)) (node (lf 1482805) (lf 15033171984) (lf 8707836095766389784658) (lf 1482805)) (node (lf 135804250415303) (lf 9298276005921082507318) (lf 135804250415303) (lf 135804250415303)) (node (lf 113643749955258445950943320) (lf 122610042732582) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 6641530511650192507012) (lf 837759151358033948) (lf 118753161838628) (lf 6641530511650192507012)) (node (lf 32439015923739) (lf 981868287690801176) (lf 32439015923739) (lf 32439015923739)) (node (lf 8389402717) (lf 8043744296414825070664) (lf 8389402717) (lf 8389402717)) (node (lf 1007735) (lf 122609640030264) (lf 1007735) (lf 1007735))) (node (node (lf 85837127537679366701088780) (lf 1135014320964337722) (lf 93465468141610) (lf 85837127537679366701088780)) (node (lf 11953940559313576148996) (lf 109961632350236) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7852630117) (lf 118760074371160) (lf 7852630117) (lf 7852630117)) (node (lf 3359007) (lf 1062958370959122502) (lf 3359007) (lf 3359007))) (node (node (lf 303139) (lf 136350381572208) (lf 129749620686904) (lf 303139)) (node (lf 131405532717199) (lf 7379535397975390371892) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856946281) (lf 1004423673115541524) (lf 62129856946281) (lf 62129856946281)) (node (lf 3178833) (lf 801717702841630732) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 90117) (lf 3162451) (lf 972854491231846412) (lf 90117)) (node (lf 1466531) (lf 810731499300257808) (lf 7748515319844572790844) (lf 1466531)) (node (lf 1071978770998018190) (lf 900818886352961588) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1990771) (lf 1062972117538930708) (lf 1990771) (lf 1990771))) (node (node (lf 11476787339) (lf 3383707) (lf 990873288056438804) (lf 11476787339)) (node (lf 33538661834789) (lf 981897974504865808) (lf 990910672257384536) (lf 33538661834789)) (node (lf 8191327264458147414166) (lf 102262098100282) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 113643749955257345633878072) (lf 129749620613158) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 810733705035423876) (lf 10469269532) (lf 882808885621522468) (lf 810733705035423876)) (node (lf 94905178124558541550600218) (lf 7896107267041817853976) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103322218715) (lf 981894677446475848) (lf 139103322218715) (lf 139103322218715)) (node (lf 115457138689183988937637950) (lf 12818645048) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 86322065875085) (lf 117660831105088) (lf 972870984980430890) (lf 86322065875085)) (node (lf 125357547602052) (lf 117658213859356) (lf 125357547602052) (lf 125357547602052)) (node (lf 6778560549) (lf 1004384090159480844) (lf 6778560549) (lf 6778560549)) (node (lf 3227941) (lf 972888576562495562) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1335431) (lf 3490139) (lf 882782499758440460) (lf 1335431)) (node (lf 10994736874783047434250) (lf 85769423388688) (lf 9002983988851651575868) (lf 10994736874783047434250)) (node (lf 7718232147) (lf 136351522422836) (lf 7718232147) (lf 7718232147)) (node (lf 2007157) (lf 107758515421220) (lf 2007157) (lf 2007157))) (node (node (lf 10537246853) (lf 100066497314832) (lf 8707745989688981749780) (lf 10537246853)) (node (lf 93091568025198314593337364) (lf 702645107840745496) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8120901705) (lf 1135009369001164858) (lf 8120901705) (lf 8120901705)) (node (lf 16980599003) (lf 1004421475568648234) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429905047) (lf 107214597963822) (lf 1098986069003108388) (lf 14429905047)) (node (lf 68723570860085) (lf 9150512885654113337368) (lf 68723570860085) (lf 68723570860085)) (node (lf 1827031) (lf 123159664394326) (lf 1827031) (lf 1827031)) (node (lf 8658067577) (lf 945859282216828988) (lf 8658067577) (lf 8658067577))) (node (node (lf 8117414155484147122316) (lf 1135017068199903304) (lf 9002893911361545863218) (lf 8117414155484147122316)) (node (lf 127008023109831) (lf 1135006070465789998) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642313) (lf 891817738975625228) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522863) (lf 115461539561554) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1220741) (lf 3178857) (lf 846758097832935444) (lf 1220741)) (node (lf 25841409253391) (lf 963870381587218448) (lf 9002956971651933814852) (lf 25841409253391)) (node (lf 7852466259) (lf 12214337590) (lf 7852466259) (lf 7852466259)) (node (lf 1135043461982863540) (lf 122610311200804) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 3422773267) (lf 10939662352) (lf 9003001981259928535060) (lf 3422773267)) (node (lf 30239992635415) (lf 810731500105793560) (lf 30239992635415) (lf 30239992635415)) (node (lf 1117015867454570696) (lf 16912449600) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 114852675792889672658288700) (lf 1004410480989077554) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 119307817394325) (lf 1135006070465912884) (lf 129749620686884) (lf 119307817394325)) (node (lf 16980091061) (lf 1116978477548290076) (lf 16980091061) (lf 16980091061)) (node (lf 876647) (lf 9298122896727891165262) (lf 876647) (lf 876647)) (node (lf 3219847) (lf 945863686705791044) (lf 3219847) (lf 3219847))) (node (node (lf 1319055) (lf 963883583041880142) (lf 990899676335603768) (lf 1319055)) (node (lf 7047028805) (lf 1008916274136809518) (lf 7047028805) (lf 7047028805)) (node (lf 16846266603) (lf 1062954524816015372) (lf 16846266603) (lf 16846266603)) (node (lf 3277117) (lf 1062972122102333528) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1253509) (lf 3375481) (lf 7748398204264028389396) (lf 1253509)) (node (lf 133602945179827) (lf 13422362640) (lf 9003002008747719229510) (lf 133602945179827)) (node (lf 7852498965) (lf 12214730806) (lf 7852498965) (lf 7852498965)) (node (lf 16577781975) (lf 103360468844582) (lf 16577781975) (lf 16577781975))) (node (node (lf 1946361877) (lf 981874339165716504) (lf 882803388063301668) (lf 1946361877)) (node (lf 66524816023605) (lf 819738702581776408) (lf 66524816023605) (lf 66524816023605)) (node (lf 8191345281055680184474) (lf 113263120072776) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139104664395965) (lf 1099000916571226162) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12550627467) (lf 12483584058) (lf 1098987168514752550) (lf 12550627467)) (node (lf 11806492703664705568800) (lf 102265050841116) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990891) (lf 9298167939321234718810) (lf 1990891) (lf 1990891)) (node (lf 3375385) (lf 1099000917779185732) (lf 3375385) (lf 3375385))) (node (node (lf 2214797329) (lf 1008926176385433690) (lf 990907372917112888) (lf 2214797329)) (node (lf 129206509461643) (lf 1135043453861691438) (lf 129206509461643) (lf 129206509461643)) (node (lf 1639378441399517284) (lf 882810540257738772) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3211591) (lf 134155384815720) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 155655) (lf 3342675) (lf 846753699786588172) (lf 155655)) (node (lf 10773348927598900822020) (lf 10200743952) (lf 9002893916859104002108) (lf 10773348927598900822020)) (node (lf 5302198289) (lf 98963563216948) (lf 5302198289) (lf 5302198289)) (node (lf 8255332403) (lf 12818104356) (lf 8255332403) (lf 8255332403))) (node (node (lf 13624500363) (lf 3506559) (lf 7231970434992514236436) (lf 13624500363)) (node (lf 64324987412517) (lf 981902372551442448) (lf 1098997064119681112) (lf 64324987412517)) (node (lf 1777753) (lf 8043681238323460374586) (lf 1777753) (lf 1777753)) (node (lf 140754200477940) (lf 134155384815654) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 3691175955) (lf 927848736091652124) (lf 972880879511109668) (lf 3691175955)) (node (lf 138001260109995) (lf 9150485864056349065240) (lf 138001260109995) (lf 138001260109995)) (node (lf 138553499295962) (lf 9150593976835685220424) (lf 138553499295962) (lf 138553499295962)) (node (lf 2105567) (lf 129757338239032) (lf 2105567) (lf 2105567))) (node (node (lf 88521223348365) (lf 138549404860480) (lf 891810587452309554) (lf 88521223348365)) (node (lf 43435608825863) (lf 136349911810076) (lf 43435608825863) (lf 43435608825863)) (node (lf 134156258156740) (lf 105012756004876) (lf 134156258156740) (lf 134156258156740)) (node (lf 3162407) (lf 111057654505546) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597579) (lf 3318163) (lf 8117513225325939146764) (lf 1597579)) (node (lf 15771984011) (lf 123151745138704) (lf 1098981670956892220) (lf 15771984011)) (node (lf 7718199315) (lf 9298122882434240004148) (lf 7718199315) (lf 7718199315)) (node (lf 8121131061) (lf 122608834625572) (lf 8121131061) (lf 8121131061))) (node (node (lf 1140973575) (lf 10939269136) (lf 891794097059708948) (lf 1140973575)) (node (lf 134702322573461) (lf 85772107743256) (lf 134702322573461) (lf 134702322573461)) (node (lf 66526426767385) (lf 963880277192015936) (lf 66526426767385) (lf 66526426767385)) (node (lf 16846250203) (lf 93465468461098) (lf 16846250203) (lf 16846250203))) (node (node (lf 31338296188949) (lf 819754099167117364) (lf 1098987168514752548) (lf 31338296188949)) (node (lf 68723839311901) (lf 9150548914451132366872) (lf 68723839311901) (lf 68723839311901)) (node (lf 106390194929471084095537184) (lf 123159932829786) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658034801) (lf 105015977771068) (lf 8658034801) (lf 8658034801))) (node (node (lf 270351) (lf 14362001443) (lf 1098976173398753330) (lf 270351)) (node (lf 7896134315035445444742) (lf 963870381587218478) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13282196222757368004680) (lf 909804096918732812) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3277107) (lf 1062972121699680338) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13221666949) (lf 3342697) (lf 972858889278357524) (lf 13221666949)) (node (lf 11142328850567594819598) (lf 102258876825616) (lf 9002983993249698086980) (lf 11142328850567594819598)) (node (lf 6241804309) (lf 1008906378532094006) (lf 6241804309) (lf 6241804309)) (node (lf 2023543) (lf 129755190755364) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 138551552344080) (lf 103358119854116) (lf 10403094675)) (node (lf 135801968418967) (lf 8264952076524132401176) (lf 135801968418967) (lf 135801968418967)) (node (lf 1117015867454455960) (lf 1117005965339246656) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 139105067245805) (lf 972882534818578482) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1269787) (lf 12215148598) (lf 103358120001574) (lf 1269787)) (node (lf 1564735) (lf 7379508363183486566428) (lf 1564735) (lf 1564735)) (node (lf 942147) (lf 9150593980134220103758) (lf 942147) (lf 942147)) (node (lf 3318163) (lf 972885278027612228) (lf 3318163) (lf 3318163))) (node (node (lf 1269903) (lf 113262784806990) (lf 909835981346619448) (lf 1269903)) (node (lf 13490512069) (lf 15033172014) (lf 13490512069) (lf 13490512069)) (node (lf 16040943787) (lf 1099000914021089292) (lf 16040943787) (lf 16040943787)) (node (lf 3440961) (lf 120953259155548) (lf 3440961) (lf 3440961)))) (node (node (node (lf 109961364422788) (lf 3473785) (lf 7231925398996240449556) (lf 109961364422788)) (node (lf 133603213631667) (lf 1008916274136809488) (lf 9002956974950468698186) (lf 133603213631667)) (node (lf 48934106587207) (lf 8043744286519220420662) (lf 48934106587207) (lf 48934106587207)) (node (lf 2039929) (lf 108864469516326) (lf 2039929) (lf 2039929))) (node (node (lf 86321931657363) (lf 1116999920173121560) (lf 1062947375842476068) (lf 86321931657363)) (node (lf 11511308769138242404404) (lf 102264782405656) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1810525) (lf 13422690376) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345000124) (lf 107764957872184) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 18143888187405) (lf 981886984287633466) (lf 1099008059235991590) (lf 18143888187405)) (node (lf 614467) (lf 9297996768450533867548) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 1135043453861691504) (lf 1990819) (lf 1990819)) (node (lf 3522841) (lf 972886377539240006) (lf 3522841) (lf 3522841))) (node (node (lf 6509830161) (lf 119859854573658) (lf 990910671452045368) (lf 6509830161)) (node (lf 1053962173196812426) (lf 100067638165556) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 138554371817700) (lf 1004411578487455764) (lf 138554371817700) (lf 138554371817700)) (node (lf 3342663) (lf 666609713080860684) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408215) (lf 990868890009927692) (lf 77978150488493595035746308)) (node (lf 56628003266567) (lf 83570400100368) (lf 909830485801779260) (lf 56628003266567)) (node (lf 7584096329) (lf 8265042163909842763828) (lf 7584096329) (lf 7584096329)) (node (lf 16443662547) (lf 105015306240036) (lf 16443662547) (lf 16443662547))) (node (node (lf 15944059559941) (lf 10939662403) (lf 846758100785922068) (lf 15944059559941)) (node (lf 64325524332597) (lf 1008926169741606928) (lf 64325524332597) (lf 64325524332597)) (node (lf 5973401625) (lf 123157785346106) (lf 5973401625) (lf 5973401625)) (node (lf 140754200461528) (lf 882810541734133802) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 10268893331) (lf 981891931620196380) (lf 1098981670956531748) (lf 10268893331)) (node (lf 9224227824150620029082) (lf 123155503644696) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138553499295900) (lf 9298276015816687157320) (lf 138553499295900) (lf 138553499295900)) (node (lf 2056415) (lf 882810542942093372) (lf 2056415) (lf 2056415))) (node (node (lf 103914386137229) (lf 927851487487967304) (lf 1062947375842525234) (lf 103914386137229)) (node (lf 98530627489893313900199942) (lf 9150548916650155622428) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047274535) (lf 860285394758287372) (lf 7047274535) (lf 7047274535)) (node (lf 3326247) (lf 1098989367538212938) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1089541) (lf 3490145) (lf 990868890815528972) (lf 1089541)) (node (lf 1941675) (lf 900818886352863248) (lf 9002902928456405270596) (lf 1941675)) (node (lf 133605092909203) (lf 9298167918430513791028) (lf 133605092909203) (lf 133605092909203)) (node (lf 136905641320629) (lf 115461539381284) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 13892706443) (lf 1597456) (lf 8117513229723985657876) (lf 13892706443)) (node (lf 134152566751380) (lf 83567179055128) (lf 134152566751380) (lf 134152566751380)) (node (lf 123709622509721) (lf 1117002666804314176) (lf 123709622509721) (lf 123709622509721)) (node (lf 2072701) (lf 105015306289202) (lf 2072701) (lf 2072701))) (node (node (lf 84628054252200188107210772) (lf 12080930868) (lf 990907372917112868) (lf 84628054252200188107210772)) (node (lf 11658900734477227950108) (lf 9298140881439586730008) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1153045214564942040) (lf 15033303136) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 8657969217) (lf 1062952873400983612) (lf 8657969217) (lf 8657969217))) (node (node (lf 516123) (lf 15033720928) (lf 990895278289027128) (lf 516123)) (node (lf 1646665) (lf 1135007169977434158) (lf 1646665) (lf 1646665)) (node (lf 7449976939) (lf 972882532268441612) (lf 7449976939) (lf 7449976939)) (node (lf 3424567) (lf 1099000918718709842) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1171591) (lf 3260781) (lf 1098959680723779604) (lf 1171591)) (node (lf 63225878454323) (lf 109955995140112) (lf 9003074065242245660740) (lf 63225878454323)) (node (lf 6241853509) (lf 109963377180726) (lf 6241853509) (lf 6241853509)) (node (lf 7986798647) (lf 134148203995172) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161207443) (lf 89620398735384) (lf 801734195516096548) (lf 14161207443)) (node (lf 135252682399894) (lf 6863008534118911098904) (lf 135252682399894) (lf 135252682399894)) (node (lf 104576584825608357357961242) (lf 1008926169741606976) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067180221) (lf 105015306682418) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 3959644171) (lf 981884785264377910) (lf 129749620293670) (lf 3959644171)) (node (lf 516143) (lf 810733702350274588) (lf 516143) (lf 516143)) (node (lf 1925349) (lf 9150566962934502342742) (lf 1925349) (lf 1925349)) (node (lf 3244301) (lf 107764958167108) (lf 3244301) (lf 3244301))) (node (node (lf 1564823) (lf 1008923977362178134) (lf 1098987168514752568) (lf 1564823)) (node (lf 1663051) (lf 1117005965339246638) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 105013292875796) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3547567) (lf 1098999268176199772) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2885787659) (lf 3219847) (lf 801722104512135188) (lf 2885787659)) (node (lf 8929043885775664726162) (lf 13825064976) (lf 1098989367538286666) (lf 8929043885775664726162)) (node (lf 119311441748167) (lf 1008906379606097974) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528305946681) (lf 115461539381286) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 99516339658901) (lf 878300893853155356) (lf 108856349229092) (lf 99516339658901)) (node (lf 33539064487979) (lf 10201071640) (lf 33539064487979) (lf 33539064487979)) (node (lf 8389369947) (lf 8043708267617806041160) (lf 8389369947) (lf 8389369947)) (node (lf 1056891) (lf 122608834625592) (lf 1056891) (lf 1056891))) (node (node (lf 51131384569877) (lf 1116994973108994106) (lf 882798990016839722) (lf 51131384569877)) (node (lf 1663171) (lf 85769423683612) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 105015977697340) (lf 7852597349) (lf 7852597349)) (node (lf 3473693) (lf 108864469794886) (lf 3473693) (lf 3473693))) (node (node (lf 15100813465) (lf 123158389456992) (lf 120953259130936) (lf 15100813465)) (node (lf 7449731147) (lf 9150404814656219037748) (lf 7449731147) (lf 7449731147)) (node (lf 16040943823) (lf 972882532805312532) (lf 16040943823) (lf 16040943823)) (node (lf 3260747) (lf 7231790286609372577804) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1335429) (lf 3178841) (lf 7231970430594467725324) (lf 1335429)) (node (lf 1400875) (lf 837755296490422288) (lf 9002956967253887303740) (lf 1400875)) (node (lf 1513271053890732104) (lf 117659824472116) (lf 1513271053890732104) (lf 1513271053890732104)) (node (lf 16846315731) (lf 105015977410596) (lf 16846315731) (lf 16846315731))) (node (node (lf 1206980094371930122) (lf 107212852920336) (lf 7748515297854340235284) (lf 1206980094371930122)) (node (lf 33538661720085) (lf 1117015860944044048) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526426882073) (lf 8043744288718243676218) (lf 66526426882073) (lf 66526426882073)) (node (lf 8255332411) (lf 1004413778987139114) (lf 8255332411) (lf 8255332411))) (node (node (lf 12282159251) (lf 1116982328255512604) (lf 972885277557686308) (lf 12282159251)) (node (lf 35738222026805) (lf 7896134288639582126104) (lf 35738222026805) (lf 35738222026805)) (node (lf 778327) (lf 13825343566) (lf 778327) (lf 778327)) (node (lf 2023615) (lf 909832140706365500) (lf 2023615) (lf 2023615))) (node (node (lf 6936696433977169445004) (lf 1008916278633300040) (lf 7969840214434912895026) (lf 6936696433977169445004)) (node (lf 118211393167559) (lf 9298167905236374257692) (lf 118211393167559) (lf 118211393167559)) (node (lf 16577781959) (lf 860290892316508172) (lf 16577781959) (lf 16577781959)) (node (lf 3359023) (lf 1004421478253002834) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2483200005) (lf 3195235) (lf 81366410887188) (lf 2483200005)) (node (lf 1941693) (lf 98963563118608) (lf 7969939303522319876164) (lf 1941693)) (node (lf 1089990970752647314) (lf 837769593765707830) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 136905641205941) (lf 118753631862820) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1204243) (lf 119857706909712) (lf 8117540251321749930004) (lf 1204243)) (node (lf 31339772796967) (lf 981868287690653720) (lf 31339772796967) (lf 31339772796967)) (node (lf 136904298930377) (lf 14630469696) (lf 136904298930377) (lf 136904298930377)) (node (lf 68727329235005) (lf 846774592856358962) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10268893333) (lf 963877534721294388) (lf 118754235842596) (lf 10268893333)) (node (lf 12685107357) (lf 819740897712652316) (lf 12685107357) (lf 12685107357)) (node (lf 1153045214564909216) (lf 16912449648) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 17249018081) (lf 1004411581708681284) (lf 17249018081) (lf 17249018081))) (node (node (lf 778255) (lf 16644333688) (lf 891820483057057848) (lf 778255)) (node (lf 5973286983) (lf 136347495432238) (lf 5973286983) (lf 5973286983)) (node (lf 7449960491) (lf 1004423672578670604) (lf 7449960491) (lf 7449960491)) (node (lf 3359035) (lf 118754235899992) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355901063) (lf 3457393) (lf 1098959680723795988) (lf 13355901063)) (node (lf 92487031301390908245950482) (lf 123151745286160) (lf 9002956972751445442630) (lf 92487031301390908245950482)) (node (lf 5973254165) (lf 9150485880549023481910) (lf 5973254165) (lf 5973254165)) (node (lf 16712130775) (lf 122607492284454) (lf 16712130775) (lf 16712130775))) (node (node (lf 7748434236364146507923) (lf 13087473688) (lf 972870983906312228) (lf 7748434236364146507923)) (node (lf 35737953558553) (lf 7600878297068635340824) (lf 35737953558553) (lf 35737953558553)) (node (lf 138003542139083) (lf 1117015860944044096) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224653533) (lf 1062972119552196658) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12550643867) (lf 107214598438966) (lf 972885277557686310) (lf 12550643867)) (node (lf 11806208975238779568160) (lf 100066027552796) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925351) (lf 1135024762163953750) (lf 1925351) (lf 1925351)) (node (lf 3457297) (lf 1062957271447494724) (lf 3457297) (lf 3457297))) (node (node (lf 2214830105) (lf 1117010368419266646) (lf 111057654333496) (lf 2214830105)) (node (lf 12175328519691862294538) (lf 1135024762163740718) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13429788193594314408036) (lf 1004400583371014164) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3260741) (lf 129749620686943) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9597722763) (lf 3441021) (lf 882786895388934164) (lf 9597722763)) (node (lf 33538930286643) (lf 917520) (lf 9002984000946279481426) (lf 33538930286643)) (node (lf 119311441649815) (lf 900822184887844922) (lf 119311441649815) (lf 119311441649815)) (node (lf 113643749955258445950943288) (lf 120959097602086) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 702645114753925252) (lf 878304192388087836) (lf 120952453529636) (lf 702645114753925252)) (node (lf 67623924949035) (lf 1008889885857677336) (lf 67623924949035) (lf 67623924949035)) (node (lf 6510321693) (lf 8265105225299742343240) (lf 6510321693) (lf 6510321693)) (node (lf 1007711) (lf 118760074313784) (lf 1007711) (lf 1007711))) (node (node (lf 85837127663781805736280084) (lf 109962102112320) (lf 1098971775351849002) (lf 85837127663781805736280084)) (node (lf 125357748953282) (lf 7896107269240841109532) (lf 125357748953282) (lf 125357748953282)) (node (lf 7315693637) (lf 12818645087) (lf 7315693637) (lf 7315693637)) (node (lf 3490079) (lf 1098987168514957382) (lf 3490079) (lf 3490079))) (node (node (lf 319523) (lf 138549404860528) (lf 134148204068920) (lf 319523)) (node (lf 131405532684431) (lf 102266661453876) (lf 131405532684431) (lf 131405532684431)) (node (lf 70926084186217) (lf 105013293416468) (lf 70926084186217) (lf 70926084186217)) (node (lf 3211601) (lf 76969572335628) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 155653) (lf 3227987) (lf 1098955282677268492) (lf 155653)) (node (lf 1315079680977813508) (lf 819738698689216528) (lf 7969876248729490063420) (lf 1315079680977813508)) (node (lf 8781650092016033906830) (lf 12080119860) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679251) (lf 1098983322371915796) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624270987) (lf 3408255) (lf 81370840236052) (lf 13624270987)) (node (lf 33538661834773) (lf 1008919572671741968) (lf 8707854113463434182744) (lf 33538661834773)) (node (lf 9076798002144061571222) (lf 1116994970222854202) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775554777) (lf 129757338239014) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1237015) (lf 10940022812) (lf 891816085010481188) (lf 1237015)) (node (lf 94905178124557991190806554) (lf 8043681219631762702360) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123709890977949) (lf 9150566955237920948296) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105595) (lf 6980100152) (lf 2105595) (lf 2105595))) (node (node (lf 103914386186389) (lf 119857706909760) (lf 9002983978956046925866) (lf 103914386186389)) (node (lf 1630279) (lf 119857237147676) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 105012755988492) (lf 16443613413) (lf 16443613413)) (node (lf 3260709) (lf 1004421477716131914) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1597575) (lf 3539291) (lf 8707745985290935238668) (lf 1597575)) (node (lf 10994736881380117200906) (lf 1134992876326060048) (lf 990895279094595644) (lf 10994736881380117200906)) (node (lf 5839151123) (lf 138550545711156) (lf 5839151123) (lf 5839151123)) (node (lf 8389566579) (lf 122608700391460) (lf 8389566579) (lf 8389566579))) (node (node (lf 85771370446980) (lf 107214597963792) (lf 9002893894868871446548) (lf 85771370446980)) (node (lf 93091568025198314593222676) (lf 6641530511643681980440) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5973286937) (lf 9298276008120105762874) (lf 5973286937) (lf 5973286937)) (node (lf 16980598971) (lf 990896932791222314) (lf 16980598971) (lf 16980598971))) (node (node (lf 7896026202252887867526) (lf 1335342) (lf 945864778902454308) (lf 7896026202252887867526)) (node (lf 68723570860061) (lf 8043744270026546003992) (lf 68723570860061) (lf 68723570860061)) (node (lf 1827023) (lf 14362214486) (lf 1827023) (lf 1827023)) (node (lf 8658067569) (lf 972882535489667132) (lf 8658067569) (lf 8658067569))) (node (node (lf 8117414157133615890572) (lf 1135017070347386952) (lf 9002902918560800620594) (lf 8117414157133615890572)) (node (lf 118211393151111) (lf 100059853537326) (lf 118211393151111) (lf 118211393151111)) (node (lf 108807751488355205487820872) (lf 891789698409218060) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3162419) (lf 115455701016658) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1613957) (lf 3211625) (lf 882786895388770324) (lf 1613957)) (node (lf 61026049810471) (lf 1008906378532012048) (lf 8117540277710028996676) (lf 61026049810471)) (node (lf 5973368853) (lf 927841584031465526) (lf 5973368853) (lf 5973368853)) (node (lf 1117027414004498612) (lf 12818645028) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 5570256915) (lf 13087146000) (lf 1098959680724336660) (lf 5570256915)) (node (lf 65424633258023) (lf 7379508360984463310872) (lf 65424633258023) (lf 65424633258023)) (node (lf 1008925627905540248) (lf 963883575726948416) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 114852675792889672121417788) (lf 891817741525762098) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14563877013) (lf 837769597188259894) (lf 134148204068900) (lf 14563877013)) (node (lf 139100905971869) (lf 6715425576528734748700) (lf 139100905971869) (lf 139100905971869)) (node (lf 942183) (lf 8265123242996786741326) (lf 942183) (lf 942183)) (node (lf 3227907) (lf 945863680263340100) (lf 3227907) (lf 3227907))) (node (node (lf 1564833) (lf 981897981551394894) (lf 107759119401016) (lf 1564833)) (node (lf 57730333745221) (lf 1117002666804314158) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906726091) (lf 1062926485121916940) (lf 15906726091) (lf 15906726091)) (node (lf 3350935) (lf 1098997069152944216) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13490135173) (lf 3408249) (lf 9002776801278559600660) (lf 13490135173)) (node (lf 102816485367955) (lf 927851479636181008) (lf 1098987168515031110) (lf 102816485367955)) (node (lf 7852302357) (lf 136351656640566) (lf 7852302357) (lf 7852302357)) (node (lf 16577781943) (lf 107764957872166) (lf 16577781943) (lf 16577781943))) (node (node (lf 3556974613) (lf 1008913529116033048) (lf 972875381952888868) (lf 3556974613)) (node (lf 66524279119897) (lf 9150404799263056248856) (lf 66524279119897) (lf 66524279119897)) (node (lf 9224371956933029675162) (lf 117661166649416) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104127525053) (lf 105015977410616) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14698111115) (lf 13087752250) (lf 118754235842598) (lf 14698111115)) (node (lf 1597507) (lf 8264979100320919928860) (lf 1597507) (lf 1597507)) (node (lf 1925315) (lf 1117012562409291866) (lf 1925315) (lf 1925315)) (node (lf 3408153) (lf 909835982755938374) (lf 3408153) (lf 3408153))) (node (node (lf 4362346521) (lf 119854284357667) (lf 115455700910136) (lf 4362346521)) (node (lf 1053962173398212802) (lf 6863008549512073887796) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1639378441600868452) (lf 882786897200971796) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3227975) (lf 1099008064269221996) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548871) (lf 3391829) (lf 882782497342423052) (lf 548871)) (node (lf 10773348927598900822020) (lf 927825091356721168) (lf 7969885255928744820796) (lf 10773348927598900822020)) (node (lf 7584096335) (lf 1116991671687970868) (lf 7584096335) (lf 7584096335)) (node (lf 7718199347) (lf 14965588004) (lf 7718199347) (lf 7718199347))) (node (node (lf 7453250302387237781643) (lf 3539327) (lf 7305757411287486660628) (lf 7453250302387237781643)) (node (lf 64324987412501) (lf 1008923970718318608) (lf 9003074076237361938520) (lf 64324987412501)) (node (lf 6510288983) (lf 9298059835337991585850) (lf 6510288983) (lf 6510288983)) (node (lf 1153058410315284696) (lf 860285396771553322) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 5838659603) (lf 963859940924637212) (lf 990895278289027108) (lf 5838659603)) (node (lf 138001260109979) (lf 113259898847256) (lf 138001260109979) (lf 138001260109979)) (node (lf 123160135155868) (lf 9298167929425630068808) (lf 123160135155868) (lf 123160135155868)) (node (lf 2105535) (lf 134153237332024) (lf 2105535) (lf 2105535))) (node (node (lf 103914654638229) (lf 13423108168) (lf 972875381952938034) (lf 103914654638229)) (node (lf 56630687899719) (lf 138548935098396) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892455) (lf 122604942049292) (lf 1892455) (lf 1892455)) (node (lf 3211559) (lf 122609103339594) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335443) (lf 3375457) (lf 972854492306014220) (lf 1335443)) (node (lf 1053944578863022218) (lf 138546786975760) (lf 7453376426261984362564) (lf 1053944578863022218)) (node (lf 102158438020456222074355730) (lf 8265123228703135580212) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8389566517) (lf 111063492804644) (lf 8389566517) (lf 8389566517))) (node (node (lf 3154255887) (lf 109962102112272) (lf 9002902902068126203924) (lf 3154255887)) (node (lf 134702859460757) (lf 8264843990133075312664) (lf 134702859460757) (lf 134702859460757)) (node (lf 103972048137830297584074776) (lf 981894675969933376) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16846250171) (lf 122606955855914) (lf 16846250171) (lf 16846250171))) (node (node (lf 48932092846101) (lf 837768497676632116) (lf 972888576092618788) (lf 48932092846101)) (node (lf 68723570810909) (lf 8265123213309972791320) (lf 68723570810909) (lf 68723570810909)) (node (lf 141302345474265) (lf 14630649946) (lf 141302345474265) (lf 141302345474265)) (node (lf 8658034785) (lf 103361073111100) (lf 8658034785) (lf 8658034785))) (node (node (lf 778273) (lf 14362894422) (lf 9003074055346641010738) (lf 778273)) (node (lf 8486430125394151096454) (lf 981884780365135918) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282196226605860044872) (lf 945860934504169484) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3326259) (lf 1098993765584617535) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1105927) (lf 3178861) (lf 990873288056274964) (lf 1105927)) (node (lf 1466419) (lf 900822184887795728) (lf 9003002007648207601732) (lf 1466419)) (node (lf 7852417093) (lf 100063074844726) (lf 7852417093) (lf 7852417093)) (node (lf 8121147479) (lf 129749620613156) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013707411) (lf 878287699444989976) (lf 107756703236132) (lf 12013707411)) (node (lf 104465887019158) (lf 810731503327019032) (lf 104465887019158) (lf 104465887019158)) (node (lf 1794139) (lf 981902372551442496) (lf 1794139) (lf 1794139)) (node (lf 139105067245789) (lf 972875382422962226) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3959660571) (lf 13087719478) (lf 107756703383590) (lf 3959660571)) (node (lf 532543) (lf 98966515908636) (lf 532543) (lf 532543)) (node (lf 942115) (lf 1117005965339525198) (lf 942115) (lf 942115)) (node (lf 3326211) (lf 1004421477313478724) (lf 3326211) (lf 3326211))) (node (node (lf 1564827) (lf 1135020368882270286) (lf 972886377069330488) (lf 1564827)) (node (lf 14564270279) (lf 917550) (lf 14564270279) (lf 14564270279)) (node (lf 16846250187) (lf 105013292859412) (lf 16846250187) (lf 16846250187)) (node (lf 3473729) (lf 122610311299164) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1138699) (lf 3506553) (lf 7305712375291212873748) (lf 1138699)) (node (lf 133603213598867) (lf 109958679560208) (lf 972888577166475338) (lf 133603213598867)) (node (lf 103366625961301253300994070) (lf 8265123229802647207990) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 66528440295481) (lf 122608834625574) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 99516071190675) (lf 1134996726496591896) (lf 1098976173398310948) (lf 99516071190675)) (node (lf 11511308765289750364184) (lf 8043618169236979400728) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 6510321755) (lf 136352864600136) (lf 6510321755) (lf 6510321755)) (node (lf 9445872513899808129212) (lf 107758515421240) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 33537319477261) (lf 1008908582051905594) (lf 801734195918815274) (lf 33537319477261)) (node (lf 680003) (lf 900805692213428252) (lf 680003) (lf 680003)) (node (lf 8929278100447367282850) (lf 12818571302) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375389) (lf 1004421477447696454) (lf 3375389) (lf 3375389))) (node (node (lf 6510092321) (lf 1117012565295038554) (lf 118754235842616) (lf 6510092321)) (node (lf 8634058124478159274122) (lf 7896026217641687826484) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1957999) (lf 1004413777510744084) (lf 1957999) (lf 1957999)) (node (lf 3162443) (lf 6567707499954620760076) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1106053) (lf 3424599) (lf 76972793724940) (lf 1106053)) (node (lf 10847144912193109418018) (lf 1116976278524854288) (lf 7969939299124273365052) (lf 10847144912193109418018)) (node (lf 6510157841) (lf 900818889037381684) (lf 6510157841) (lf 6510157841)) (node (lf 16443662515) (lf 122607492284452) (lf 16443662515) (lf 16443662515))) (node (node (lf 9887580933094851559428) (lf 89620398407696) (lf 8707709960891962720276) (lf 9887580933094851559428)) (node (lf 31339638464533) (lf 1117012562409111568) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526963769431) (lf 12483166266) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056315) (lf 882798991828877354) (lf 2056315) (lf 2056315))) (node (node (lf 10268893319) (lf 1008913529384468508) (lf 891820483057057828) (lf 10268893319)) (node (lf 9224227824150619963546) (lf 10201464856) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1826911) (lf 117661569302606) (lf 1826911) (lf 1826911)) (node (lf 2056383) (lf 882808887433527356) (lf 2056383) (lf 2056383))) (node (node (lf 121506572181645) (lf 963880284506996808) (lf 1098976173398360114) (lf 121506572181645)) (node (lf 98531217785703672605851654) (lf 8265123215508996046876) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986798631) (lf 1004400582834143244) (lf 7986798631) (lf 7986798631)) (node (lf 3162411) (lf 1099000918181838922) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1409392645) (lf 3514795) (lf 9003001976861882023948) (lf 1409392645)) (node (lf 12684976269) (lf 12080021520) (lf 7969903274725300846660) (lf 12684976269)) (node (lf 1089990970954113218) (lf 837769590544482358) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 139104664576181) (lf 115455096930340) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 13892706439) (lf 113262784528400) (lf 945837292588253204) (lf 13892706439)) (node (lf 1098981675319574676) (lf 900803493190025240) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 136903762043081) (lf 1135017065582231616) (lf 136903762043081) (lf 136903762043081)) (node (lf 70926889558077) (lf 97862910672946) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 10330573028832560988180) (lf 13087703092) (lf 1062964968028782628) (lf 10330573028832560988180)) (node (lf 12685107381) (lf 1008889886931681304) (lf 12685107381) (lf 12685107381)) (node (lf 1013431976714764448) (lf 136354475212896) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 8657838145) (lf 1098983325056270396) (lf 8657838145) (lf 8657838145))) (node (node (lf 778267) (lf 15033983072) (lf 103361072824376) (lf 778267)) (node (lf 4899528773) (lf 12482723886) (lf 4899528773) (lf 4899528773)) (node (lf 8255283307) (lf 972854491702034444) (lf 8255283307) (lf 8255283307)) (node (lf 3506487) (lf 990910678095855704) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1237127) (lf 3309933) (lf 846758097832951828) (lf 1237127)) (node (lf 32439284424723) (lf 524304) (lf 9002920943954426413126) (lf 32439284424723)) (node (lf 7852499033) (lf 7896107283534492270646) (lf 7852499033) (lf 7852499033)) (node (lf 7986667575) (lf 134155384815652) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013756563) (lf 900809545872900120) (lf 93462246801444) (lf 12013756563)) (node (lf 35737953558581) (lf 819738699360550936) (lf 35737953558581) (lf 35737953558581)) (node (lf 104576584825608357357895706) (lf 119854284357696) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304224719085) (lf 97863514972210) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6107389979) (lf 981891933365026870) (lf 882808885621522470) (lf 6107389979)) (node (lf 1564859) (lf 9297969746852769595420) (lf 1564859) (lf 1564859)) (node (lf 1990885) (lf 9298140915524447191126) (lf 1990885) (lf 1990885)) (node (lf 3293453) (lf 107759119622212) (lf 3293453) (lf 3293453))) (node (node (lf 1826967) (lf 117658683834454) (lf 945866977925742648) (lf 1826967)) (node (lf 12175328519692063694914) (lf 981902372551442478) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1941613) (lf 122605478920212) (lf 1941613) (lf 1941613)) (node (lf 3178821) (lf 1098999263142862940) (lf 3178821) (lf 3178821)))) (node (node (node (lf 5033271307) (lf 3375485) (lf 8707664924895688933396) (lf 5033271307)) (node (lf 8929061900174174208146) (lf 14362001424) (lf 8117540285406610391122) (lf 8929061900174174208146)) (node (lf 135804250415315) (lf 9150593966940080570422) (lf 135804250415315) (lf 135804250415315)) (node (lf 70926621024313) (lf 122609640030246) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 99516071190661) (lf 819744752848519196) (lf 111055640920100) (lf 99516071190661)) (node (lf 67624059232307) (lf 927825091357048856) (lf 67624059232307) (lf 67624059232307)) (node (lf 6241869853) (lf 8265069196502723313736) (lf 6241869853) (lf 6241869853)) (node (lf 1056887) (lf 122609103093816) (lf 1056887) (lf 1056887))) (node (node (lf 51131384569869) (lf 1135009371618508858) (lf 909820588183715882) (lf 51131384569869)) (node (lf 1728707) (lf 1116978477548437532) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 107764958093380) (lf 7047258181) (lf 7047258181)) (node (lf 3490077) (lf 108858631249990) (lf 3490077) (lf 3490077))) (node (node (lf 123156108116120) (lf 1117015865977405536) (lf 1062970465587003448) (lf 123156108116120)) (node (lf 131405532717255) (lf 9297978767246163886132) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040911055) (lf 1004421474092253204) (lf 16040911055) (lf 16040911055)) (node (lf 3293515) (lf 7969660049559096819724) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1597573) (lf 3277145) (lf 846753702739410956) (lf 1597573)) (node (lf 32438747488267) (lf 85766202163216) (lf 8117540273311982485564) (lf 32438747488267)) (node (lf 1513262256589701136) (lf 119858847760436) (lf 1513262256589701136) (lf 1513262256589701136)) (node (lf 16846315699) (lf 103360468844580) (lf 16846315699) (lf 16846315699))) (node (node (lf 1206980094170578948) (lf 13086605328) (lf 7969876226739257507860) (lf 1206980094170578948)) (node (lf 64325524299813) (lf 1135030259721961488) (lf 64325524299813) (lf 64325524299813)) (node (lf 6510288969) (lf 981886980865081402) (lf 6510288969) (lf 6510288969)) (node (lf 8255135803) (lf 945860936517435434) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429642899) (lf 1134996726765027356) (lf 990899676335603748) (lf 14429642899)) (node (lf 35738222026781) (lf 8043708241229526974488) (lf 35738222026781) (lf 35738222026781)) (node (lf 778319) (lf 136353267253326) (lf 778319) (lf 778319)) (node (lf 1958111) (lf 909830485197799484) (lf 1958111) (lf 1958111))) (node (node (lf 8117288054694580748428) (lf 1008916280780783688) (lf 8117414167024857743410) (lf 8117288054694580748428)) (node (lf 127007486189767) (lf 1134992876326748188) (lf 127007486189767) (lf 127007486189767)) (node (lf 135255904018630) (lf 882810539720867852) (lf 135255904018630) (lf 135255904018630)) (node (lf 3408175) (lf 990907379560972370) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4630683653) (lf 3228003) (lf 765693303332306964) (lf 4630683653)) (node (lf 1941645) (lf 100059853537296) (lf 8117513256112264724548) (lf 1941645)) (node (lf 8929206034056095482002) (lf 9150422830154240180278) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104664461493) (lf 122610042732580) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3422724115) (lf 119859854393360) (lf 972858890352525332) (lf 3422724115)) (node (lf 65424767508531) (lf 1008889885857529880) (lf 65424767508531) (lf 65424767508531)) (node (lf 123709622395033) (lf 15033172032) (lf 123709622395033) (lf 123709622395033)) (node (lf 68726792364093) (lf 1004406082942500914) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 119307280507029) (lf 1008913530995081268) (lf 1062968266563715108) (lf 119307280507029)) (node (lf 16980091067) (lf 900805692213280796) (lf 16980091067) (lf 16980091067)) (node (lf 843877) (lf 138555109113976) (lf 843877) (lf 843877)) (node (lf 141304157634784) (lf 909834889686761540) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 86441664369572614215221262) (lf 16644595832) (lf 909834881834975288) (lf 86441664369572614215221262)) (node (lf 7047028807) (lf 13422362670) (lf 7047028807) (lf 7047028807)) (node (lf 8255266859) (lf 105012756545548) (lf 8255266859) (lf 8255266859)) (node (lf 3391803) (lf 122610042863704) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1253511) (lf 3482023) (lf 6567806583544469602324) (lf 1253511)) (node (lf 92487031319405306755432466) (lf 7516717072) (lf 8117540278809540624454) (lf 92487031319405306755432466)) (node (lf 7852466197) (lf 113261912113206) (lf 7852466197) (lf 7852466197)) (node (lf 16712130743) (lf 12818251814) (lf 16712130743) (lf 16712130743))) (node (node (lf 1220629) (lf 927848735823216664) (lf 1098971775351734308) (lf 1220629)) (node (lf 66524816023607) (lf 7896026202248525037592) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510733373595) (lf 1135030259721961536) (lf 121510733373595) (lf 121510733373595)) (node (lf 141304224653501) (lf 1098976173398417458) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14698127515) (lf 1135007172595253302) (lf 107759119400998) (lf 14698127515)) (node (lf 11806492703664705601592) (lf 9150404801462079504412) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990887) (lf 9298276023513268551766) (lf 1990887) (lf 1990887)) (node (lf 3490065) (lf 1062972120760156228) (lf 3490065) (lf 3490065))) (node (node (lf 2214830097) (lf 1135024764781297750) (lf 1062960569982206008) (lf 2214830097)) (node (lf 99740291233317385788735498) (lf 1008926169741606958) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13429788193594314408036) (lf 122605479067668) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3293509) (lf 129757338239080) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10403029131) (lf 3506557) (lf 891794094777892884) (lf 10403029131)) (node (lf 31339638579237) (lf 16643981328) (lf 9003002015344788996178) (lf 31339638579237)) (node (lf 135804116164807) (lf 12482773050) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955258445950812216) (lf 122610311200806) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 810733705035423890) (lf 89620667170844) (lf 6979780644) (lf 810733705035423890)) (node (lf 67623924883483) (lf 83570400428056) (lf 67623924883483) (lf 67623924883483)) (node (lf 68725987057693) (lf 9150548940839411433544) (lf 68725987057693) (lf 68725987057693)) (node (lf 974959) (lf 118753631862840) (lf 974959) (lf 974959))) (node (node (lf 85837127663781805736280076) (lf 1335360) (lf 7231970447087142141994) (lf 85837127663781805736280076)) (node (lf 109964384813188) (lf 8265042150715703230492) (lf 109964384813188) (lf 109964384813188)) (node (lf 7315693605) (lf 129755190755423) (lf 7315693605) (lf 7315693605)) (node (lf 3522847) (lf 1099000917913403462) (lf 3522847) (lf 3522847))) (node (node (lf 352291) (lf 138551552344176) (lf 1099008059235991608) (lf 352291)) (node (lf 1071978770998051014) (lf 8264979113515059462196) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7584194665) (lf 81370840555540) (lf 7584194665) (lf 7584194665)) (node (lf 3244369) (lf 846753699786424332) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 548869) (lf 3277139) (lf 801717703244398604) (lf 548869)) (node (lf 1315106070263537698) (lf 83567178874896) (lf 8117450201319434911804) (lf 1315106070263537698)) (node (lf 6510207049) (lf 963869282075672628) (lf 6510207049) (lf 6510207049)) (node (lf 7852679219) (lf 1098959680724262932) (lf 7852679219) (lf 7852679219))) (node (node (lf 11476885643) (lf 3441023) (lf 1062930883168108564) (lf 11476885643)) (node (lf 64325524299827) (lf 113257214492688) (lf 9003002018643323879512) (lf 64325524299827)) (node (lf 9076798002144061472918) (lf 1135009369000771642) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303956283609) (lf 134153237332006) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 3691192343) (lf 10469531676) (lf 909830483788398628) (lf 3691192343)) (node (lf 103916399648939) (lf 8265042148516679974936) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103053766813) (lf 9298140907827865796680) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105591) (lf 14966128696) (lf 2105591) (lf 2105591))) (node (node (lf 121506572230805) (lf 10939662400) (lf 846774590507515954) (lf 121506572230805)) (node (lf 47834058006599) (lf 123155772080156) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906676933) (lf 76972189581324) (lf 15906676933) (lf 15906676933)) (node (lf 3309861) (lf 1004423676739420234) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1204363) (lf 3277149) (lf 9002893890470824935436) (lf 1204363)) (node (lf 12550758539) (lf 109955994992656) (lf 9003002003250161090620) (lf 12550758539)) (node (lf 7718264915) (lf 8043744285419708792884) (lf 7718264915) (lf 7718264915)) (node (lf 8389599349) (lf 108864469516324) (lf 8389599349) (lf 8389599349))) (node (node (lf 1171471) (lf 102265520603152) (lf 7748524305053594992660) (lf 1171471)) (node (lf 103915996995733) (lf 702645109048705048) (lf 103915996995733) (lf 103915996995733)) (node (lf 8120901657) (lf 13422362688) (lf 8120901657) (lf 8120901657)) (node (lf 16846315739) (lf 1004423674591936554) (lf 16846315739) (lf 16846315739))) (node (node (lf 1253401) (lf 1597486) (lf 972886377069330468) (lf 1253401)) (node (lf 35738221977629) (lf 8265105198911463276568) (lf 35738221977629) (lf 35738221977629)) (node (lf 1843297) (lf 136353804124246) (lf 1843297) (lf 1843297)) (node (lf 8658067553) (lf 972880879981101116) (lf 8658067553) (lf 8658067553))) (node (node (lf 270363) (lf 13825761358) (lf 9002920932959310135346) (lf 270363)) (node (lf 127007486173319) (lf 900819985864507438) (lf 127007486173319) (lf 127007486173319)) (node (lf 13282196226605860044900) (lf 1004411577950584844) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3195187) (lf 122609640210514) (lf 3195187) (lf 3195187)))) (node (node (node (lf 10000375941) (lf 3228009) (lf 891794094777729044) (lf 10000375941)) (node (lf 11142328850567594852390) (lf 100063074762768) (lf 972885278631592004) (lf 11142328850567594852390)) (node (lf 6241804357) (lf 963870381587300406) (lf 6241804357) (lf 6241804357)) (node (lf 1135041812513980596) (lf 6980100132) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5570453523) (lf 136350381572112) (lf 9003074038853966594068) (lf 5570453523)) (node (lf 65424633159703) (lf 98966247473176) (lf 65424633159703) (lf 65424633159703)) (node (lf 1117015867454570648) (lf 1008919572671742016) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 114852565098911132447113276) (lf 909832140035276850) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14563942553) (lf 100066497396790) (lf 1099008059235991588) (lf 14563942553)) (node (lf 16980091037) (lf 6862999529118679597084) (lf 16980091037) (lf 16980091037)) (node (lf 942187) (lf 981897975981359182) (lf 942187) (lf 942187)) (node (lf 3285391) (lf 1004418178778546244) (lf 3285391) (lf 3285391))) (node (node (lf 1826977) (lf 1008919579315667022) (lf 1062957271447273528) (lf 1826977)) (node (lf 7047159881) (lf 1135017065582231598) (lf 7047159881) (lf 7047159881)) (node (lf 15906726059) (lf 1098983321835044876) (lf 15906726059) (lf 15906726059)) (node (lf 3375425) (lf 1098997064119607384) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1646725) (lf 3424633) (lf 801722101290909716) (lf 1646725)) (node (lf 133603213615283) (lf 963880277192015888) (lf 9003074066341757288518) (lf 133603213615283)) (node (lf 12544308438262711205908) (lf 138550679928886) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 16577650871) (lf 107758515421222) (lf 16577650871) (lf 16577650871))) (node (node (lf 3557007381) (lf 107212585173016) (lf 990889780730806308) (lf 3557007381)) (node (lf 66524816023577) (lf 837753097870065688) (lf 66524816023577) (lf 66524816023577)) (node (lf 9224371956933029609626) (lf 119860189937736) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445872513900345131228) (lf 103360468844600) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14698373275) (lf 927848738104918074) (lf 1062968266563715110) (lf 14698373275)) (node (lf 565315) (lf 837755300114546716) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 1135026961187209306) (lf 1925283) (lf 1925283)) (node (lf 3424537) (lf 1004413780866187334) (lf 3424537) (lf 3424537))) (node (node (lf 6509830169) (lf 119857707090010) (lf 1062964968028782648) (lf 6509830169)) (node (lf 981897982089117834) (lf 819754092523339828) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16980484331) (lf 1004410478975811604) (lf 16980484331) (lf 16980484331)) (node (lf 3260743) (lf 1099008059235991647) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 155659) (lf 3424597) (lf 909804095509299212) (lf 155659)) (node (lf 30239724199943) (lf 963853888912556048) (lf 891816087292264508) (lf 30239724199943)) (node (lf 6510206993) (lf 1135006070465888308) (lf 6510206993) (lf 6510206993)) (node (lf 16577896691) (lf 105014769303588) (lf 16577896691) (lf 16577896691))) (node (node (lf 1155085) (lf 1597475) (lf 7969840197942238478356) (lf 1155085)) (node (lf 33538930286629) (lf 117655261069328) (lf 1098999263142936668) (lf 33538930286629)) (node (lf 5973401673) (lf 117660227125306) (lf 5973401673) (lf 5973401673)) (node (lf 136905708437720) (lf 105014769418282) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 5838659591) (lf 963877533110681628) (lf 103361072824356) (lf 5838659591)) (node (lf 7010609527555859234970) (lf 117657945423896) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1135030266232520860) (lf 1117002666804641864) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056439) (lf 134148203995192) (lf 2056439) (lf 2056439))) (node (node (lf 121506840682645) (lf 13422362691) (lf 990889780730855474) (lf 121506840682645)) (node (lf 47833655336967) (lf 7896134290838605381660) (lf 47833655336967) (lf 47833655336967)) (node (lf 7986815079) (lf 860280996711710732) (lf 7986815079) (lf 7986815079)) (node (lf 3227943) (lf 1062960569982378058) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597587) (lf 3408225) (lf 8707836057283482812428) (lf 1597587)) (node (lf 1548459) (lf 819754091852234768) (lf 7969885260326791331908) (lf 1548459)) (node (lf 133605361377491) (lf 9298140896832749518900) (lf 133605361377491) (lf 133605361377491)) (node (lf 112434676557187077582389300) (lf 111057050353700) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 5301739535) (lf 109964249595920) (lf 7748542319452104507412) (lf 5301739535)) (node (lf 103366241173652) (lf 702645112269930520) (lf 103366241173652) (lf 103366241173652)) (node (lf 123709622509769) (lf 1008916274136809536) (lf 123709622509769) (lf 123709622509769)) (node (lf 16846119099) (lf 1062972119015325738) (lf 16846119099) (lf 16846119099))) (node (node (lf 10330428900450345598996) (lf 878304193998700596) (lf 111057654333476) (lf 10330428900450345598996)) (node (lf 11658630518499585720348) (lf 981868289167409176) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 123709890961569) (lf 136354072559706) (lf 123709890961569) (lf 123709890961569)) (node (lf 8658034753) (lf 122608163815484) (lf 8658034753) (lf 8658034753))) (node (node (lf 221207) (lf 14631067738) (lf 882808885621522488) (lf 221207)) (node (lf 8486466154191170060422) (lf 1008906378532012078) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282196226605860028488) (lf 945832893937762316) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3424565) (lf 1098993770618060882) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2617434119) (lf 3195245) (lf 81370840072212) (lf 2617434119)) (node (lf 32439284441139) (lf 12482723856) (lf 1062957271447568452) (lf 32439284441139)) (node (lf 5570600981) (lf 1116992771199598646) (lf 5570600981) (lf 5570600981)) (node (lf 8121147447) (lf 129757338239012) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161191059) (lf 819744752580083736) (lf 118753161691172) (lf 14161191059)) (node (lf 135252682399922) (lf 9150395792063801491480) (lf 135252682399922) (lf 135252682399922)) (node (lf 51133398278219) (lf 1008923970718318656) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067245757) (lf 990896933328093234) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 6107144219) (lf 927848737836482614) (lf 118753161838630) (lf 6107144219)) (node (lf 516155) (lf 7896017197248293535772) (lf 516155) (lf 516155)) (node (lf 106994141370981130044981282) (lf 8265123247394833252438) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3350935) (lf 990899676537126980) (lf 3350935) (lf 3350935))) (node (node (lf 1826971) (lf 981902377450422358) (lf 108858631045176) (lf 1826971)) (node (lf 14564270277) (lf 16643981358) (lf 14564270277) (lf 14564270277)) (node (lf 16846250155) (lf 81370236092436) (lf 16846250155) (lf 16846250155)) (node (lf 3506497) (lf 1062970465587028060) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1006739467) (lf 3539321) (lf 7748434233061047418900) (lf 1006739467)) (node (lf 6863008549520194945170) (lf 1117002666804314128) (lf 9002983996548232970314) (lf 6863008549520194945170)) (node (lf 103367511432038939215151126) (lf 981884781841825846) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528306077785) (lf 111063492804646) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 99516339626131) (lf 107212853067804) (lf 103358120001572) (lf 99516339626131)) (node (lf 11511308769138242387992) (lf 8264979098121896673304) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 68725987057755) (lf 138551887888456) (lf 68725987057755) (lf 68725987057755)) (node (lf 9335178535360133824700) (lf 122608700391480) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 33537050976269) (lf 1008913531397734458) (lf 9002812842170206535722) (lf 33537050976269)) (node (lf 1614019) (lf 10469507100) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 105015306608690) (lf 1876069) (lf 1876069)) (node (lf 3391773) (lf 990900776048754758) (lf 3391773) (lf 3391773))) (node (node (lf 10805813401) (lf 1135026963804553306) (lf 1062968266563715128) (lf 10805813401)) (node (lf 1695823) (lf 8264961099116549947444) (lf 1695823) (lf 1695823)) (node (lf 7584210991) (lf 945860935041040404) (lf 7584210991) (lf 7584210991)) (node (lf 3195211) (lf 666609714423037964) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 1062926485121597452) (lf 1138821)) (node (lf 10847144907794593103878) (lf 85764994203664) (lf 8117513251714218213436) (lf 10847144907794593103878)) (node (lf 7583899665) (lf 9298059832039456702516) (lf 7583899665) (lf 7583899665)) (node (lf 16577880275) (lf 12818251812) (lf 16577880275) (lf 16577880275))) (node (node (lf 9887580933094851559428) (lf 107212584452112) (lf 9002857866071852417044) (lf 9887580933094851559428)) (node (lf 64325255864357) (lf 1135026961187029008) (lf 64325255864357) (lf 64325255864357)) (node (lf 53332287348761) (lf 136351925076026) (lf 53332287348761) (lf 53332287348761)) (node (lf 8389615707) (lf 1004410480452206634) (lf 8389615707) (lf 8389615707))) (node (node (lf 12282175639) (lf 89620667564060) (lf 909834881834975268) (lf 12282175639)) (node (lf 9224227823600260169882) (lf 136349643374616) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 794719) (lf 119860592590926) (lf 794719) (lf 794719)) (node (lf 2023663) (lf 891817742196850748) (lf 2023663) (lf 2023663))) (node (node (lf 121508719730837) (lf 981894680869027912) (lf 7231970451485188653106) (lf 121508719730837)) (node (lf 98531217821732469624815622) (lf 981870488190664732) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6912794663) (lf 105012756152332) (lf 6912794663) (lf 6912794663)) (node (lf 3244331) (lf 972892981051457618) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483134469) (lf 3539297) (lf 1098955282677825548) (lf 2483134469)) (node (lf 15906201741) (lf 963869282075574288) (lf 8117477227315245695044) (lf 15906201741)) (node (lf 981902380672499858) (lf 7379535399074901999670) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 139104933028069) (lf 122609640030244) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 113259295359110) (lf 117658683621392) (lf 8707809040083765051412) (lf 113259295359110)) (node (lf 134153036538004) (lf 10200924184) (lf 134153036538004) (lf 134153036538004)) (node (lf 119311441666201) (lf 13825065024) (lf 119311441666201) (lf 119311441666201)) (node (lf 68727329366109) (lf 122607492333618) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10330573028833030774806) (lf 927848737702264884) (lf 1098993765584617508) (lf 10330573028833030774806)) (node (lf 103916399665309) (lf 9150593950447406153752) (lf 103916399665309) (lf 103916399665309)) (node (lf 9445746397716005191840) (lf 138553498501216) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 17249050873) (lf 891820491177246788) (lf 17249050873) (lf 17249050873))) (node (node (lf 188431) (lf 1335408) (lf 1062952873400696888) (lf 188431)) (node (lf 48933166964805) (lf 1135009369000722478) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315742795) (lf 1004421473555382284) (lf 7315742795) (lf 7315742795)) (node (lf 3211577) (lf 990910671653404760) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1630343) (lf 3342701) (lf 882786895388786708) (lf 1630343)) (node (lf 92484965266054652776169490) (lf 113254932676624) (lf 7969939304621831503942) (lf 92484965266054652776169490)) (node (lf 6241853461) (lf 8043681236124437119030) (lf 6241853461) (lf 6241853461)) (node (lf 16712130803) (lf 105014769303590) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161240211) (lf 900827138058944536) (lf 846770192460890148) (lf 14161240211)) (node (lf 31339772813337) (lf 7379517368183718068248) (lf 31339772813337) (lf 31339772813337)) (node (lf 121510733439179) (lf 1117012562409111616) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224719069) (lf 1062954527366152242) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10537361555) (lf 1008913531129298998) (lf 891820483057057830) (lf 10537361555)) (node (lf 1564855) (lf 6863008536317934354460) (lf 1564855) (lf 1564855)) (node (lf 1876163) (lf 1008923971792142422) (lf 1876163) (lf 1876163)) (node (lf 3326221) (lf 122608700686404) (lf 3326221) (lf 3326221))) (node (node (lf 1564815) (lf 117660831318102) (lf 972888576092618808) (lf 1564815)) (node (lf 12175256455500754599946) (lf 1008923970718318638) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 68727060930667) (lf 1004396185324437524) (lf 68727060930667) (lf 68727060930667)) (node (lf 3195205) (lf 1099000919389798492) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2885902347) (lf 3391869) (lf 9002812830075578630164) (lf 2885902347)) (node (lf 8929061901273685835922) (lf 14630469648) (lf 972892975212986450) (lf 8929061901273685835922)) (node (lf 119311441748119) (lf 1116992771199991862) (lf 119311441748119) (lf 119311441748119)) (node (lf 66527500640313) (lf 118760074313766) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 99516339626117) (lf 878301993364799516) (lf 115454224302116) (lf 99516339626117)) (node (lf 33539064422427) (lf 963853888912883736) (lf 33539064422427) (lf 33539064422427)) (node (lf 68725718605853) (lf 927851481917931592) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056863) (lf 115461539381304) (lf 1056863) (lf 1056863))) (node (node (lf 85835946946058649289785356) (lf 1135009369000796218) (lf 972870983906426922) (lf 85835946946058649289785356)) (node (lf 1613893) (lf 1134992876326354972) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 115461539487826) (lf 7047258149) (lf 7047258149)) (node (lf 3522845) (lf 122608834904134) (lf 3522845) (lf 3522845))) (node (node (lf 1335331) (lf 1135030264486920288) (lf 1098999263142838328) (lf 1335331)) (node (lf 113813078204559) (lf 837768491032854580) (lf 113813078204559) (lf 113813078204559)) (node (lf 131407344877774) (lf 990873288258060308) (lf 131407344877774) (lf 131407344877774)) (node (lf 3342667) (lf 9002677717688710758412) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 7969876222341210996748) (lf 1138823)) (node (lf 58827831894059) (lf 900805692213133328) (lf 972880880585080892) (lf 58827831894059)) (node (lf 1728595) (lf 123157382692916) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 122608163455012) (lf 16309182643) (lf 16309182643))) (node (node (lf 1206980094371930116) (lf 98966985670672) (lf 8117450179329202356244) (lf 1206980094371930116)) (node (lf 64325524299797) (lf 136347495825424) (lf 64325524299797) (lf 64325524299797)) (node (lf 8120967257) (lf 9150566947541339553850) (lf 8120967257) (lf 8120967257)) (node (lf 16980599027) (lf 972882534281707562) (lf 16980599027) (lf 16980599027))) (node (node (lf 12282159239) (lf 1135014318951071772) (lf 107759119400996) (lf 12282159239)) (node (lf 68723839311931) (lf 8265069170114444247064) (lf 68723839311931) (lf 68723839311931)) (node (lf 1843423) (lf 138552290541646) (lf 1843423) (lf 1843423)) (node (lf 1958079) (lf 1004413780195098684) (lf 1958079) (lf 1958079))) (node (node (lf 8117414157133615939732) (lf 109964249923656) (lf 9002857882564526833714) (lf 8117414157133615939732)) (node (lf 113812943986823) (lf 9298275991627431346204) (lf 113812943986823) (lf 113812943986823)) (node (lf 66527500755017) (lf 882782499154460684) (lf 66527500755017) (lf 66527500755017)) (node (lf 3457327) (lf 990907373118521426) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4630814725) (lf 3309923) (lf 801722100888141844) (lf 4630814725)) (node (lf 15906349197) (lf 900819985864507408) (lf 945863680867319876) (lf 15906349197)) (node (lf 6241853523) (lf 9297996782744185028662) (lf 6241853523) (lf 6241853523)) (node (lf 1135043461982863588) (lf 120959097602084) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5570207763) (lf 123156241842192) (lf 8707836061681529323540) (lf 5570207763)) (node (lf 31339772698647) (lf 1116976278525034520) (lf 31339772698647) (lf 31339772698647)) (node (lf 136904298930329) (lf 917568) (lf 136904298930329) (lf 136904298930329)) (node (lf 114852675792889672658419804) (lf 882810542271004722) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14563877015) (lf 98966986162228) (lf 1098997064119549988) (lf 14563877015)) (node (lf 139100906021021) (lf 963856087935991836) (lf 139100906021021) (lf 139100906021021)) (node (lf 876645) (lf 8265105228598277226574) (lf 876645) (lf 876645)) (node (lf 3162371) (lf 909834883244310596) (lf 3162371) (lf 3162371))) (node (node (lf 1319067) (lf 16912769148) (lf 945863679390810168) (lf 1319067)) (node (lf 57730333745223) (lf 963880277192015918) (lf 57730333745223) (lf 57730333745223)) (node (lf 7181262891) (lf 76972794044428) (lf 7181262891) (lf 7181262891)) (node (lf 3440955) (lf 1062968272133914712) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13490135175) (lf 3277173) (lf 765693304271880212) (lf 13490135175)) (node (lf 102816619602099) (lf 136347495432208) (lf 972886378143219782) (lf 102816619602099)) (node (lf 7852499013) (lf 117659958689846) (lf 7852499013) (lf 7852499013)) (node (lf 16577880279) (lf 14965735462) (lf 16577880279) (lf 16577880279))) (node (node (lf 1677893651) (lf 963859940656201752) (lf 97860293378084) (lf 1677893651)) (node (lf 66524279136281) (lf 8043600154838469885976) (lf 66524279136281) (lf 66524279136281)) (node (lf 138003407855819) (lf 136347495825472) (lf 138003407855819) (lf 138003407855819)) (node (lf 139104664527069) (lf 1098983324385181746) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12550627475) (lf 102265520652346) (lf 1098986069003108390) (lf 12550627475)) (node (lf 96718788228421268288241696) (lf 837755296893321244) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892547) (lf 1008926170815397978) (lf 1892547) (lf 1892547)) (node (lf 3277077) (lf 1098986074036666436) (lf 3277077) (lf 3277077))) (node (node (lf 4362346525) (lf 1135024766928781398) (lf 1098989367538040888) (lf 4362346525)) (node (lf 129207314800843) (lf 1117015860944044078) (lf 129207314800843) (lf 129207314800843)) (node (lf 1639371844329750628) (lf 860290892853379092) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3342661) (lf 134153237332072) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11476770955) (lf 3539325) (lf 945837291111645204) (lf 11476770955)) (node (lf 31339638579221) (lf 16912449552) (lf 1098993765584797778) (lf 31339638579221)) (node (lf 118211661586583) (lf 963872580610555962) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643491687329514818043960) (lf 12818645030) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 810731505810817156) (lf 900809546141335580) (lf 129749620293668) (lf 810731505810817156)) (node (lf 94905178124558541550665770) (lf 1116976278525181976) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8389369885) (lf 9298122893429356281928) (lf 8389369885) (lf 8389369885)) (node (lf 974943) (lf 122610042732600) (lf 974943) (lf 974943))) (node (node (lf 85837127663780156267462668) (lf 1597504) (lf 7305793452179133595690) (lf 85837127663780156267462668)) (node (lf 1026930679425286276) (lf 9298059818845317169180) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7852564549) (lf 860268902083624972) (lf 7852564549) (lf 7852564549)) (node (lf 3178789) (lf 1004418179181199434) (lf 3178789) (lf 3178789))) (node (node (lf 417827) (lf 1135043456478969976) (lf 7305793462074738245692) (lf 417827)) (node (lf 999912930287337614) (lf 837768494254080052) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8657969257) (lf 122605479460884) (lf 8657969257) (lf 8657969257)) (node (lf 3293521) (lf 882782497342259212) (lf 3293521) (lf 3293521)))))))
set_option maxRecDepth 524288 in
private def p35277 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e649a8c1fd00f208923eec82b0fb91d864158760a69f1b8c321534d81ce05ea9a5c49f0a554d262f78353015a09229a3c72906bd4d161b3857b06f14d0e2bc86b90bc54d062be85b903fa01cc996822325be1dfa99fd3210e6e1c8299ec3710a4a148c1d8533b80f2088a3d2c8710f494ce699c85810afa494a99cd1210af2448a99bc56d0c6217aa99ac0d908790b261a882c8a5a30d34968533381020f9a998c15d02b20f9a997c419081a29ca994c7c70f37220c3cd476f90f21dba990c6a10d3e15b298ec5c90bed4c6604083e8a6231a8c28386eca61b02041f5530b8a0e0d1c37752fd8f9e20ce41a8832a5a307b41b1514f8d3a055418047958a420d54357872086ff012c1bf478b8c3e036413941a58c1e15b432c86448347068c0df81a4841715dc10546938b2e01441cb4209841247b2347c6930e0e1a3a3b1d2a30bc21d2e42887828e83204444187628a9b011c1bec1950149082698891f10ab2155c2aa85511df6082400f802700da0df42a285470a9a181430391e1231a1d2c8e090f925a2475c045808122ee404401b930b0efe1d043c58795044a0bc48a782770572086402891cd07960ebc23f847d05a54b46104874b2382161c8f7931123e20df430291e10a96151c03680270ade155c2aa843b099a17f41ed92d10bbd1d2e1bb874b25f94c063f087d4a5fb4c442c5437d86fa47bc3a5c56f262247c4104858723824c0c97e87dd0e961e1c87c931d25450df61be90f8a5fb0d9c1bc8039202201f497e437d8baa0824988856f03f2162c1be836b0b6e4c041e591cd0bfa16442ef854f109a21c441c53018b6e4c021bed1d7229e08240409011006e022c8bb85b90baa4c442c581f9002e15bc2ab859325461dfc3a088390a9e0da48e683cb06f9082698891f10ade15642ab8553041243e40fc93212382161c02291ef00624ca4840803b265e453c2c993190efe1d0441c930d06d616dc2a7530da61a475a997c6050c0e478406c918ca61b4c341f55329841215642ab931123e243e499493212382011401880bb03f215bc2a980cd231a181c103877f0e821e9412e82f1265e08b48bb532fa1f207e498891f1041215642ab9329264247040228031019a4634303856f0b0e47bc103877f0e82033c8f0883906da16e42a78593229d081e0fc8206a65b07e401b820ca65716dc2ef53298ab2155c150828b2102463402180cd00614c8698891f12642010c993c46521014c86104931123e215642ab932100614c960fc9323853a0832990c4652102113406791e0a63f16e42ef474383de0522104c20921f200dc8088743047246c298ec58721f200fc8e047438412453c0fd931123e215bc87c803f053a47042c391ef0e86081a98dc3790bc64c5e3ec885190c22142104d31721f2453c0fd856f04114c660fd856f041243e298bc057239a1e1c3a587dd06d215bc3a191ef0b0e47041dc83788e87015c8e6856f077a1d0a422c16901f51d0e3c08743108a015c8e685910bfa16a2988d31121f216248e0803f26154c563ee874b26271e1c95153118f0e1d2c3ee90f90b12470401f83670ade0de42c4930fa6064702986c46308a247ac26b91e0a61715bc95153098cce048c16853078efe4a8a3f6c7ed10e21f52982c5fd0bbd4c0e1e191eca603161c8f791ed0ade1544036836b0bfa4c042ef92d107b14c06015801f07de0fc41d691cca5ff1fb4438877ea5fb0d9c2329081004e005c77d8eff06f2117c01c91eb2022065403d80fb25f7050409d81d8a5f315a42aa8382a5ef1604150820ca5eb199c0918484a5e71e143afc8590ebd4bc6024837ea5db1da441a886c82071a8c27240fd8206006407e453b8a3e14ea2f2c37325d917862f2853f0bc14bbe2db85e2a5db174404583e8a5d7150c2d452e1819603240ec52d585ba16aa95cd2e10f151bc61b7837c8ddf1bbc38286f08f27080c15592b8800f001c00192d488031494200474f8e9e1e4a974c7910fd320ac3f452e790e21fb2972c36f07051f863a087e0a5c71f84970c87110854b361b792cca5bf21c43ca52dd8fc61fba403c11903b11d1e3a38806a5b7001c00092d98b220e5296bc74310891eae3a387aa8fc71d0c3f152d58b6e0f62969c7f110c220121c0c36f07011e363c688730f4d1e661ec87f50f314b463f6887110994b3e439878ca59b16241c152cb8472440a964c0cd02011fd63a587f4a58f21c43c552c58f521e5e4308796a587164c2d552c1819e04023adc85d0eb5048608e812100614afe08f811b00612bfe08a811300612b96351815d09c90d861a683608c93020c11646438c9215543214ad595ca2bfc17282d915a92bfe5728c4f05ae2bfa572c2e305aa0b8457252bd8942127c2468b2aa5774aec21f8453237d4aee8e0844723c14ae6066861504e54ade0e081c903414ad658b8d35092e349a959c15902ba0faa958c1c303960682953c3c724114a8e0fc8208a5434a8c95092a7222609f48cf52af8e1a1c141138314a5474a8c149827b051e43b2956c9b1255710844d652a98e1a1c140ad8312a54f0a0414b90e0a54b133c4d852a1a5424a8e9518287053a437a951d10105064652950d0ef230e0a2c8dc529fa36a17f48db529d99d21064531529ba536127c2488d4ea53735842468d52a53301241c15297808e040294ac44108a642ca949c0670061) (ReplayFast.packedGroup 6 0x4f2e39483608a1307c42848538a6bf4d7c09853c982ba139a9e3c14f09ee1a5c26a53c58afa4f0e9d993c18e96178a9dfc1670d5e139a9dec39b07fd4eee071817aa7730e6c2018717090d4ede0ef93978e660d829c6c75d0f9d4e1e0f984bd0a754d7e3b78764a6bb1da43e7534b8842134a9a3c5f104954cee34b84d2a66f217c41753258fba1dea98dc10902654bde029805503b14b663a4877aa53706f4420488d8736121a445c0d90c3e09d2444c01500420402443c585266d220e1b3931a90f3127c9c64877a7224a6a439c1fb26b921c69d2938690d31cb49a548618a324e5a3ccc0790f310e0e1b9838290bb0d4c9af4835869a4d1a415c5bf2675208e1b492d88fa700ec97b42578b024c92105c1f9041507fe0ff8256840b07e41024363869a0d8a124c353049108960fe8224844707f411143dd86d60f721c8c36907210e5e1b48396843307ec10c421583f6085210bc1fb042d092e1a9824a87b30dac1ec42ff869e0bfa123c353048d08860fe8220841b07e4106425d83fe097212cc1ff04b10d7e1a6835e86bb0d341ae435b869a0d6a1bcc36706f10e4e1b48392872b0da41ca439986d20e62216c36d0859135628c84d489a3146426847798fa61de23e8c7d30fa11e8e3e987a28ed71f4c3b541bd906a06f23bac8350ee91f1641a88228ebb20d43ae4769906a1da2009c7c500251e263e287888eaf1f143ab47ad8f8a1eb23a4c82b0e911ffe41587fe8eab20ac3aa48099056202242dc85d10b51e7e42e879e901f21a440747af90d21eba40ac8691029217e43c8876904321e4410480d90f220323dec8790f7920f6441883c8e9b220c3a6481f9106207a408c88310211eee44187ba8f63220c3d8485990b2217a413c859104d207642c881c8f8721643e147b990b21ee23fec8610ff91fc643087f08ea721843a947fb90e61fea3dbc8730f6d20e643888388e7f21c439f480390e2200a381c8890e052216446870291032214381484191161c0a41fc8870e0520f644087028a9f20f42a7483b9076153a41cc8390a9d1df6420854e8ef720fc2a741bd8ef606f23bcc77d03791d363bc81bc80271d3400947498e92004a3a2c74500251cfe39f8012a64707e42bc9322a76b012c9724305869e0c12180c34f06010c0e1a7830289a71464269446f8a3611ba236c51b08d911c628d847087af0dac1eb43db86d60f6a1eac36b07a914ae28b852aa52b116c94a53ab86de4eaa9d4c52127514e9e0f693a6a72b0d549ca41038a42040a94cc36f25314d4e2919352a57b080495e536986aa4da29bbc37526ed4b4639a92d0a6a316fc9a8533186e64cc2999c37326654cd630f9334a61b0dcc98653b38afa4cb28a7c34f229d4c661b993188d270da434952f980924be21bfc36f06fd4bc61b792f095cb141c57244058a4a1012270c52109c10dee1b7837a87db0dcc1f643e786e60f9a1f2c37307c90ffe29283fe87fb14941fe44038a4a100a167c357059d0b4e1ab82d2886b0dd421a431786aa0c5a188c35506210c3e1aa830e8c930804324426f840609ba139c20304e510f61ba843c886f0dd421b43af86e20eba244c5230911121e2918486890b148c24242cd86ae0b32168c35705a109de101827684e3080c1384275840609d2116c20104590ec61b883b0875b0dc41d643a986e20ea21d5c37107550fa61b983e887d70dcc1f5443b86ea10ea240c5230901120e29184828a6f147c29b44e98a4213a2272c52109c9138e29084e289cf148427352b386e64aca29ac51f0a6914ce28f85328a73147c29c536d86ea4db297ac52325e91e2e101878aa6130d5c98453b180964b329d7c19701f945a6099905b90621d9e4348766a0b3416482d916908b6457a40bc835102d1ece43487b2a75b056c0cd53ab8b0e0e0a9d4c16502054e9e28b87350a554abe0b192aea74b4e94221845d08b2426a9d1c31d27454e969d28451089a42729d2d0b108ca48ea21cc375087141669d2915b08ca41629d2c45d08b2415a9d1c4fb26f14e860ef831d273f05340bd539d88a248f29cdc46508a248fa9ccc72d093e13ec9c481e1106e05ec3bbc7d30eed4de60f69378a72f055434e842109a54e563528310a6cf4d9c88c9045089644729c9c5230a3e130a9c8c4a7093e1244593538f86ae045c166538d8a2e1cb49a58679271720c4433c86910cd4e2628b81e109f614aa9c3d0a5249611149215385a1864934227927ca7071c1c38786e68873187c21c538182b202840cd537f8a46198c1d08486a6fb38247d9844f1ec54dee84b921b089e482a21cc0d908714de628b87350a564bf41b052bd86e617442b6431386aa0c4a94dd2bd253610846ac5377819e10ea9bac445089e38f41e78e24a6e74dcc223843f22354dce898845322314dbe9b78e42a6e3148c28f84c6a6df38dc21f8e3ca6db1484291843484b707fc12d536b86ea033c21c53698d4a0c4a9b3d3672092111c826536788c2113c899536599822e2c18e8c96a6c70dd421c5361a4660fc491c535f815a092a9aec5950c120b142a782190e9e210218ac35506294d6e1aa86a506294d660ad81a0981b15d42d54bf383fa01cc1104acf83fa01cc1124ac195aa2b045678be705ce2fca567c2db05be3032560cad5159e2b0416e8ac2a6af1c3c3828690a6ab1c943615353823212123ccc36b0b7e)) (q (ReplayFast.packedGroup 6 0xc642bb827902a600ec10687870ec253f406e81c5039a0d5c6c5819b02de2d6407482df089e2dd4a6e8e64848f091c7438153089e399415ac5892531091e18c8c3b02a6037431182b529f6114473941539ba6397473f82bd0cee39dc33686751876054c1558e59055a39846b6835506960d5c0a285fb0eba0b7c61a82f505e6091c626475d86aa0d2c57382f505e6091c57e45fb86ae0bbe5d282df15650af62fd82bd05de2eea2fdc35505de321215ecc3b02a60aac72c8e5d04f2382c73f8577040e1e143dc82eb057a0ab473082f505e617ec177c70d0e361a4472e8e0b187609e473f8577040e1e143dc82ef024e1e0496b94dd00863994a6794c327fa39aa2fdce571cfe35b41a5823319be3a042fd824682a7382c61d82791cfe15dc72e82070f0a1ee43c387551ada0d54386834b06ae1c6c743868b0ce232145dd8c4f05de041c66f8a5f0bde02b442e81e30f421d740de80b9029a054c01b809c8ebf1d7c3c294bca9ff184c31f54fd817e02f47398e5929f70d541ab94f981b2187c13b54f78b8a17aaa75c5b929d6395a962c003000a0894962825ca9eb135c28847a399be0b7c62642478bde091c3d18884a9e7185413854f1863a3002a77d40f013953b6039809ca9d70d542d885b7045a022c73754e985e653162dc8ace9877382ca628e59187609f472e5297832a4a5aa73c6130dbe191aa72c23b1cc1538e0cd816f29c32d245a3831f16a953262a185a698773974a648c3b1cca53746118e7f0ce201a474394df8b120deaa6ec70d0e36536634594d70d2130eea6481d30e3e075c0e28583007e08343c092d729b2374c0a4806900ba1194230844f1d0e39ec7398613187619ac25c84351cfe135ca618e6b08020eaaa61c3b90b22303261dd4d91ba600fc2c1820d0f0e1d84a6481272986119474384611cf603a40348e5d298a3964611934f1cc205bc73f8d8b06aa0d5c1188e5705e630ec16e8bf6a9b353240a294d8a9b711cc9b554d99cee3974a698c230cee39faa69c70d0e361a42a65c0cf01fd53261ab8e5d15825324a65870d0e3639fc348820b0f024b5ca698e6529af1624a6ac3cf06f5534e1ab8ac10cd6533c1e1835729a32fa456282db1805533e1d983cd181a164473554cd808616241e78380a9971c3438d8033007e39942c48381079e1a42a64c3571cba2b04a63c70d0e361a2aa62c35506ae09c43c5945d0c2a39cc6e984511d0d530e1aa8357017602f41378e58a983184c9bb54a9893652a2a5fc329106933d61a78699107929b65368c03063e2fe2536c323065231ea532ca6d14ca33d42088a6a94cb10642068a6494db29b467b840f1a1110ce2198488a80f1874a0354bd80760812a5dc58925e152e632684990cf152de0e484e8a96b0f1460654b382ce1abc27253378e4e4cdaa58c73b0d1952be39d94aaa71b4e341b154ad829a1a64180535b867a4d6aa55c1f10a6d52a6084864d08dd529e3de8880a94b1e243be54a3849a188c15a54a1a57e00c413082d0a93f09941894c3b986e168c61d549da93a47e43399290a93b19bc33b91fca937127c24e8b0aa933048c24454978c9a19f2a4ac1570335524e25492b481af035c06981d8a9231a5c2799354a91f0794194872905c20d7aa46c35502b60762a45c5050a7152260ad8314a90f12f41c0548589f212849bc5483951235366b48a9f081e3532544ca89083210446a54a899536103454454538222514aa40c4191a1551fe0c692e0a8fb09e4a2e92a0a8f70c0ca3b8360a8f30c0ca3bc7bd0f9150f6a1e8378a82b0cfca0a53d78d3a4f5aa39d47314f951d60ad9368a8e734d420c8d38a8e30b5452454478c2a1912182d349288e0c12a37c1e926921ccc3cd87c706c551b60a784f5269951ae2c28640a8d31f040bd54678e1e1984333936b09c95196021806aa8c7046c1665461849e453aa2fc24f06015176066826ea8b7048c24354598232121a99bc52b266e1b0aa2bc37506e6138aa2ac15b033d514e32a82c8a8a301aca27c02101f1513608886552535512e382870909ce51260e584008f831dd43e054478f7a1e72a22c7770d85510e08c888c89a7053c2695441a5ae20eaa1fc7570fbd50f62d5943ba5ae1f5aa1cc7150dd950de25093a6a86b010c07f5433a7ce0d8aa04c355281150c602192f7006150be911908f08ca4812a16c0450de150ae3b394298f960d8a82dc4dd03b107860f084a101c6416c9c45427822e0522a12c15d0a0a0682a11c5530ac61912a0ec227283920be410882ea843154c986417d86c205f4a0fc7750f9d13563cc84d4a83b09a4018541b82ae05640185419820e04daa0bc61326d550560ad935aa8271c1c169505ba0b604e2a08c7070e1e1bb2a07c75710ad50361168240a817197c39054098d520c4ca03c6190e4117c62f88248a80b16aca01d2d70f0150063fa877aa7ff00e404e53fd80ae01aa2e7c5cf04594fee3568314a7f31a8c28186eca7ef1cfc9fac77f04194f2e19593caa7e716241c048078a46201a9f8c85f0f914fbe07880eb0061142639c8508a7db4b5c42753eb80921bc29f4c7890fbd4f9e9ae8136a7cb4afc16953e38d5e13a29f0c0e302654f7e32a93dd822211c29edc11705a14f6602380a48eef1ddc43f53d782aa13529eac26905994f4e08b82d2a7a3161c1bd53cfa71a0d829e6c109026d) (q (ReplayFast.packedGroup 6 0xd5c11c8e1b186a0abc1588ad30c7238cc61e8c4f088e0c7471f819516b930d613d815305760d541ab8be505e608c47074ad39c36384c1aa8357055e0ac431c8c3d25820bcc2e38e0e8f53384c0a982bb06aa19ac11e87a904f209ec140827f1c3639446e6819306924b043718e33088e38fa3d4c23d0cd6384c0a982bb06aa0d5ca8b87a9024e0b9c5608c3515a631443138e5125820ab47198e1b088e0c9471f819516b12b4e7258e130d660d0c70d82b105e64b047078e332ab61834063884d0f4a096a3d4c66b2a2e011c11e8e1302a60aec3d48e51089a117c7198e3f019e0654080823905611ea672592c11c6618340638441088e096c71c8e3f0f5206544288ad30c860ab470d955d05e6383c7ce955f8aa6158c31f555d86aa0d5c61a8c3f06562d5a569c35506ae1acc3718e1b2ab6383c179814515a5556e2bd8f9d0b62178a5a2c35506ae2f945f3831d16894b060238e4b0e2a1c340e680cf0c2610ecaad8e3f09ce53ac707955d0dda0ab40c992c0aabb0d541ab8643055a386c35e82f3187d556e0678047032a04041568e1b2ab30d541ab955796b6310c18e8c38aa2f384c0a982bb06aa0d5c6e6844f08ca11847198e511c7e184ca8b86e31c360abc5f2864505e6154c7ce8e0eaa2f190c11c82ae9c0b08542a2825a9bdf53ec6f78e211c663814aab8e510556545aaabcdef1c4253ec2268e329c0b0d541ab945d04e218547025517889e3732702ce511c4211946e64defaa4e37bc70295171bf653ec2278fa2aaa30d0415b4dd38082374aaa6c615055209c2a8bcdef1ea554162dc85e3064a4d42702cdef1c0a3d4a7e9c31f0c5d38166de8357019a1e4ca7d8e0495630b741738ab09f3b0d54a824e05808e38147d78441088e3f14a8b8fd29c0b011c22c844d08be3e5ca8b8f9c9bdf0d541ab954d007e37bcaab945c9bdf553401f94fb06aa0d5caa88def089a381430a82712aaf09e4aab5551aa9a554401f955784161e1c3ee955587860de2aa9c019004e0292aa8d54d29f60d541ab8279054209c430a844f1f5d5536126835506ae553413c945d2a0e0a846f1554da9f63d0c126835506ae5534a2e95072a9f11446f1554d840e36743c387810ec24b5c11e8f590bfa53ec7a181530b260d541ab85a90b4e0eccaa68f5f055618546f182770076009c01080bf008201ac09380e902d202922e3c3550b8e5412aa6c6711dd5552e26783daaa9309e410555478e96177aaa2d4fd10ad550e2c885fd077a16a2aa0c779103252a2a9fc6770b554b762dc85b71d5253ac7c452db87e2001c96e92daaa7b363ca758da8aa7716442d455398b724fb62b88591077a17f42d493ed0bbd54de1f88822aa6b4b741ec55338c264d8aa98c2f31d2554be62082df196554b603980751d2653ac79e552b852e0832a94c7e90ef5549ea9385770aea3882a93cf530b063912a92c55b0bd5548e15b951f0561548696b85a69cbb397442555138b0a544aa8fc35506ae54760668276aa370424a4b9519a5da04caa8ac5852a29545e0a2819501f5545636f95138c7e158c2f555118b0a1b7c31f5509807e5424106550f8ac61902a86c03906f250fca76550b802a008407f55098f024b5ca61550786aa0d5c7af94f31d7d541603f822c813301cc04c5503a5ae16a2a80d31506f153f63c492a2a9d70d54a72c5d1011608b2a6ec81710815106a2085aaa99f500c2d454938b7220e2743ce871a46524c5874e7b8aee0a5473d54058b7e0f6295acb171d033a046324e8788d24ad424a849b16253a0616d82df198139fe2bb8e7ba80a082a73bc51d016206f2739ca0505ba281a737c7490f0d39ae7358e6f1f8a19c47dc4e6f8cee19cc7ef4e6b9df63c0c3378f0c9ccb17149864e6187960dea705c57d041a1d2c9774dd380d630ee00f80a48ebb1e2410641539c1630ec13c81530eba39920a9c1531ba6012c9d58e811cfe17f4a7593b50ade382c61d82790bbe215c72ec789040d39663bf87870f064b9c3aa885107b2026420885de8ebb160c01f820d0f0e1f743ae83789caf507c0bd4d8b80ea2b9e3c38755013917ee2c8839082a7054c74384651cca2b9c2c38e8129d617ec73f878310a2382c2c093049adb135c9864ae782a63a1c2328e6508ba535473b415382a639ec23084571cca535c73b415395ce054c2a885890b0a39fc7328e81089e39cc6b685fb0f0e1f74705803b268935b61d983b91cd632162398ba580ae0eba573c1530bf61e0496b877f25ce037461d835515ce39942278e730c2653ec15786e30c7e39fc33594c31cd611cc21a9363099a135c01380211cde533c1d7855b045a395c5bac0790b7e0f6a573d4d502a753f461d827902a6382c01d85fb0f0e1d84074870d0e3639dc22d84451cca39cc15a85890c26362c0b78e6115671b8c348863e82a7037461d8e5d025a39dca6b8e65089e39cc0a994fb055d054e61d812d1cee054c17382db01c653f470583570bf61dfc3c087a525ae39fc55985770a8a16ac573863b29aa0f0c7324ae786822d72559c153187609e41548e5d1cb20b6c12d475d878639fa2fdce0b187609e4a5e4247808a4eaa0a9ce0b1cfe15dc61d827902a600ec106878310a2091c74094eb2609091e12394e4857b0d542e393ab002e08b2123c15301ba30ec18c82af29f639cc1238e0b1cfe30ec72e94fb1ce6) (ReplayFast.packedGroup 6 0xf9c1f280270ac610f26e0c5230a4237047d385251d5a0fb401384369d5b37047d3856326d9370629085251d5a4ccc6e04eadab4655ec0478e49048200dcabd8fdd0afa568c75680732b2a05a4989809cab471484292959f811617441f65595ab4637fcacf8f5710ee2a040a28fbd08d63ddc1e59594ab3f147c2908447089a567c7e655a784f21acc1a455a58c2a09d2ad1d5a3089e3d5ca6b84511fc5568e2228fbcab3f3f8cacdc6e30a1d2c76359850e90ef2a0443b8fa7163a147c29084212b3e2cb258ec5210a4a108458e4877a6da55d46ff86131fc6155443b8fbd08ca53547ab487790ee350454084210a3e14842468b2c90ef122c38587192b361a246ff88772b4355d47d355738a461494ab9559f881a2cbaacec5210a4a0f9c1f280170aa64b9243bc51f0a46148426388771f79566e7f1845d1f7956669f886c0ab2f148c2909582ab2b148c290852507520eac2ad801f07d9564e06680fea94f185432345f1816217c2546c3cd2ae12a06291852515022a32a30c465089e3f8c6a0d58b1f4d2a3e34e94a728c12a3628f85230a4a34fc6ab841115192a06547840d08322a02547c5230a4a35042078a8eab231ccc1ae558da7e21b0a3aec75d1b6e5634ac7c4412aea36c2ac6c75d1b06116c6db557d893630a23aec75d2b1a360a6d3c66b26e201a49c9475d8eba3704abe81451b4e147c0e381cf0a4203f40d095898dbe142aabed5751b6211346e555758a461484ac2475daafa37046d382791b8215d4ac493710cd655d4425875d1b115636232844f1b9636c4ac5c61326d9562629181451b060abc22784391b61561e0cd850cab0b033c21b558386ea4cd2ac0c1970a1d369eabe8da70aea0de43ef87d70f124b5caba8d990cd619c46e586e10c8609e41068d88aaff147c2918145098d55f601f8d88aaf7148429295798b8a0f92abbc51f0a421b942854da78a4614941d983b92ae2369aabac5750a461494a618da71b1a164c2d59573876655c602b83aaaadf042439782e7286555b635781670629182e305869904b94e2e28b84f90c4e21a49c5867caad70ce49b45569a87616a2ab3c3c50aea54faab2c051042d552e03a954a9cb301d42db8e58a6271d549895545aa8a4c12ab1c6a309c155862bb92a2aab717141f455178542082aa73c5d107d553262b8954328064a8a062c36d018a01c439f54998bc2177c31394c8a88f142c0ae8512a58b142c28992c182ba13a27cec72f25353ca62db93049d9f01d42db83d89d9305a42884eb188d219ac2644e918e1e1c1c31e86e89c7f199ca4c4e0580ae0ec26dcc22702c60c3a3c6c0c7050609743c6820c8a8336e42a082070efe4b7c3d28e049b73096496287ab0f0a08126d6c5410419368e155944685db364c176827d1b2d0bb671f8d9b05da36e42c1803f02a6111c6d6861308a636cca6d8d971b460aec2cb8051041a0864967878085db0ab41aa819705d938fe01f8583041a1dfc96f87a51c7e54f497392c702a6365c15d8e9104b6151c2a286030c1a08646d6800926ee13341ed4e9182a6002c10c85931b7938fe0a982f31c7e3812747c6131cef135c9bb4e0584b207fc2a3800f044936a62c18d8f807e08326bfc72f168b0d7c10ecdcd0cf904a6094821d168935ce2c08607041a096c3c6c7a50efd08566b9877f041a150429e825b0f1a08526b9d2c70f4a38125a2c2391b39087609487a91bde054c01f85830472364c6bf8289017a08746c78d97057608343bf92c70f4a096c2a286030c1a08646d6804d00a2368c5a2845b1b652d161aa83cd08e60ebc9b1855b004e08b210ec0bd0512160c01f844f08c2116c2328dad1b7236cc6e386131b2e054c15d820d0efe4b1c3d292e704b607fc2a38545042a086410e804d00a2368c1e68473075610d41f784cd09ae0f746d4482b879a01aa0bec1df02f9171e2c1803f25450bb6371834882531ea46f785c71e26366c09482311d2104a66ef8e8f1e6200fc2c18eb9051208343c188510b72178c35982af0b72119479a844f1e42184c01f8583051208343c188510f0a1ee43bf92e725be1e241b38d7302a607ec1a583570c8e190c2a9866b168a3cac7728f1b0b260aec03c882b26a24bbc3be8be705da091417c82fb07b21ca430481e5025239dc4204e8f9bbe0abc227846108ca3c847948e8f1e693a9636f8e9d8b0a191a5a2c44f08c23c846b68f288b8f1ea46f781c5039a171c6c9819b05060abc5a24e3382a607ec1aa8e32968b054c5a28e3f8576365a719c211041e1df439f85b100da08b22e3c7a91bde171c1578def1d7e0a0c0a9835506ae08c474982f317cb2f9415d8eea9bb30aec17645c7855e38cc6ec84651dbe113c764861308c23b3c14d8583007e08343c1878110a24b5c2e38e3f0d661b7c76b8e8d8b72178a71fc1530c86191c33585851da63b5c2c985fd0b4d171e76f8ec90c263a342e38f9d1dae16c42a986470d66178a719c15306ae0a0c7198e3f05762faa2e3c5c71d623a747528e8f8b0a539a71fc2311d1d38ce14182f306aa2fea6e6c7d110dd1ea66f78e210f52385a627c25d0f5a1df261fc72f186b19f443787d106c52d7639783628f531ea46c24ad3855a0d223d4c2390f52384c0a982bb06aa0d5c70d8c35055e08c470782f3187e55740ca8e3f047a1af472547a98f52384c0a982bb06aa)))) (q (q (ReplayFast.packedGroup 6 0x14842864f1f806e15dc29085251e3d3d9e01b85770a4214940b48f1fa5461e1c3c1875510a2027403683ed0b624c12785d57b012d3bd614e8d469d9f033407c4e9b879e5334ac04b1d87e25652559d43f013921563d282588a1f147c2908b1c899f3ca41f8884d25ce3b3a04bc4cf012e2acc7858e9b0b6e01d497e88770ae2147c290850f0d66178c42a8755013a05a4286450f899e025c5598f0b10ee15c497e8e9b00ea147c290850f02d202743ab88571e513a6e97e88771e1615c47188e9b254621dcaba8f7f0f0e1f7477a8f410756535c7b38f8508d62a0277ac5712aa93a6e43b8f951dea3a6c78f4ef5aaea3dfc30285710d724c8c14e878510b23bd43174e9baaea3dfc7ca860503f20db443b94610ae208bc9518e9b29261dfa58ec7df0fb21d5c428809d0bc605a458e52fd806e38c401b80391e1621dc97e8e249e173c2c01b8e4e9e1721dc785877f2ac2393a785d393258e1e94ac4887703aa1c647278f0b05a63a1498a87930b26086415d8edaab134e4caba8fab03aa1c640058f0b1c9e0b4c74293150f263b6c13e95878c1a0aec12d54fd8aea55529c9c2792aea3eac43b8f0b27260aac7278edb1a8e031c306877f0f4a096c15d8e84a7273c2c13c95751f5621dc385851f0e3214847f4868b0ae618143388e4f1a8e1e1442c862f0d66110c2878fc301e64dc299ec1970a3e1484acd53159e1621dc38587191fd21a2c338829718454bf61d58e2b25b70ef496d4ead8b2616a2559c4cf012e2accabb8fdd2aea3ab2559d5750a3e1484ac48ab29eaf15dca7e4ab3806e21dc2bb8fdd1eae2acc7b14f57806e21dc2bb8fdd1eae2ace98a8ab29eaf21dc2bb81f91eae3f747a08f471fc63b0c1b5860d0516351c3bf88390b7e08cc74b4f579fba21dcacb8dff04663ab40fc8577006e3c1c3bf87870fba2acc7a08f631e8e3f8c74b836b0c0a16fc41c4ab390ee1c2c38c868b15653c1e01b95609d5b389472a844d1c6d37fe30a82ab1d492ace6ff837915660ecc9c94dff878a0de26eac1ed0e6a0d8c97e93a695673d347e4844d1f35025e43b8ded012e2acc6f3857500720ee41bc87d50fc20fc4aca8dd49beb147c0e381cf0a423ab269fc51f0a423c1c371850a956721dc1f883bd0a3e148c2928d151a32338c1e7848d1be9025e6f58f57099e37b45598deb1baa07ec03a836b10ee3f342ba80392ae60de43ee80971c0616dc3bd860326da109c6f84097807215d4ab983790fae4b5c3ef87570a4a148c7e6851f0a4216ac2d4933d0a1e05a404b8419082234fc2488dfea67b55cc2ba803906f21f5c96b8fcd0b561b7c704866f1bff2a346fa4cf38bfa176a559cdeb038e073c0478cf303360eac6f3870b0e322a3402b8dff267a38242a8855d156533ce6f58cf31eaf0eac6f34cf390ee561c6fa80750aea00e41e283790faa4b9c1ed85b719e6380a6ffc075007221dc2ba8df5078a0de43ea92e707ae1f5c96b8fcd0e16147c38c85210c4619bc34485a5081a3582679cdf50a3e148428786df08b23822267cdff1eae37e46f684cf19e5561e5468dea9f9b164c6ea4cf39c1237e422f8de6899f382443b84cf08aa37d2267cfcd1be2133c1e78cf32a970eac6f54cf38a4214941de83f119e53f369b6855529a93d5e6ff8f571f9a552c1e795818e161c643459392aa9755d4aa5843f08aa3ecaaa5cfc908923e6aa30c5931ce13f367ab8dff1f9a55d4a30845f1f652a36291852515193bd63388ef4a8c33d5c6ff84471f994cb63388eee9fc7164c7344fcd9ec655d42248f469f7b55d47a34f8d819a09d27abcdff1fae55d47d08f571fba11347a84f57aaea3e8443b85230a423f442fe8d2d084234926ffc8771bfe4ec47ab958b1f42147c2908525150210846958d17081a34b27abcf5700ea3e342ba803907860de43ef8757013a3e9e28f852109ea13ec6954f8dab16023c28f81c7039e14847a384cf1a5613e427d8d31170a0d1c0d04f57ab163dfc7c384471e813cbe1d58f709bff562c04781c7039e37e46f6819d1be2133c6ff8e030ae216dcaa587f70f123744724c037254537fe6ff8175047637826ffc5211709351e2bb932c9a8b185406682ab04e921de43b8d471f7a35146ff8f572b163e9cace8f8d2b5611ac1f88e489e0f0ad428f81c7039e14849d895869c93147c2918525094234fa6a3cdff1a8e3d5a6ffcd452b163e9c28f852128c2111c6ff8fcd1c923cbc37195809c9339242c1803f1e0e3f8c14795a9841a56863c387dd06f15656028859707293f8e43b81270a3e148c1d995a9098a3ef27bbc0492755370602493ab1a8135166a28dc11ead351e43b81270a3e148c6a34dc19fc621dc093851f0a463ddc6ff845d1b813dde7f18877024e147c29195751f4e110c6e0cfbd1a8f0f3c2624d459a8a3f8a541c057267921de5418f5710ee51846ff95751f4e1104aca4d4588ca1134ad08dfe9a831c4c385851f0a42142c28681990dd12a0ead68fa715021084ad68fa71a823f8c6e08f8d0e16147c38c85210a4a110c7de868b27260f247bb83f11a8a351c20c8a82ab5b1484291843726da155400c92e49a8335042c495ad29aa3ef2ad6ca8108d656ae7bb83ab8a4614941d555a9aae60edc7bb43ab80ae0f2c1d55595828a3ef2abbc51f0a4256227eec58727693ab6286957703350f9e29185210a4a) (ReplayFast.packedGroup 6 0x15c1d65419aad20de29fac83d10c619f29e5c15701b53abe2ba8eae8f1b18343c653938936546a9c5c5c907d5220e2bd88829cf307a473c42ed9bde0bb29bec03729911d8e0398762a6eb1264ab74d73851635ca6a4c7231a914c162b89304a6df078ca0c44cf8076133a9b6c5932acd4cd62b89542a66715ec9774f298ae23ca2434c51710d13f8e2c18fe2a653047c16944338cbe10ca983c32529594bc60f8948aa59f077c9e5526583e250923e9c1f90fa52b962908ae49fc700fc1bc4fcd9f9a3f8c4ba831d12393f8e18f832b11f13f364af898b064a23f27d5c3bd078644527bfc0730b72088a7abc4d707d53be697081009db713b4a1b4ebd8086051407f4d8f8aea363a745c66728b5376613e8dd89a93127c9c54a658c9e0b22203c40714c92a660ae84e4950f07c429a4a85839207040ce4407880e2a1420584171a912a162038a8508122a62203c4150826101c5434e8580b2076273ece7d082a104c53d4e7d94f2105c6994e7986b64ca442e4e75876a0f0c9324e719ce246ac15090729ce30a2c14490c49cdb054c7818ea91da60bcc15d854085db0bb46ce4e69a80e09d2470c1e50265237e46f88e10ad9397e0ef81e903ca2802561ce5f01ce038c5614e5f954e03945a44e5b86360c745a84e11849e0a8a706c5d10116141c1f54e038be615b26f5c6150c7d375e04484dd07d5370638487110dcd36c6352825f06720c4c0e482cc8a53111422e845b0a523d8a6d3c2dd05b62cda6c6c3f11a3533c62778b188ebb219c33e4529ab163d1a267c29504190fb66f583690b1a075438c84cf012e153c6c68e0d2aea07e42bb8e7519e236c416987931cb618342948e690772369c3ae820d1d0a1dfc1f688388a53133c2948e790a9e025c6c695751cea535c6d8ce8b089a11247348dc11cf933c66788e8b052e397a678c1d50e32397c169827d1bad14a66f583bf0a52133c2918525012e153c6c69575262a39d4738846b07e233c26d3c03f1c1914a62948deb070a122c1e845299b4e36342948e7d056a3702294cda71b1a36c47388deb0a3e14947bb8e850a5217f41f88d489b634c546c68da7812e133e2678db11c22369c14a8eef2b16113c77c4da79c22562c6d885771bd6147c2918da708b6113c7018f9a9b4f3844ac58db1007615dc2678deb1e8e11147a6820d1b4e1e0496b85770b1a0ef42d54e11899e39a46d88577099e03746f5851f0a461484232845b26fa3f241ba93351dc60a24701d5090cd6131c03484c29b63133c6d88e2508ca39526d8cdb12b1638da6d8c4cf1a83113c71244cf899e15542c4936d1a8239542288e369a8337ac267855526da162470185871a8256746d884511d15133e6f594d506f601149d592992b3a3844267845d088a36c4ac58e8a899f15dc7c28db7099e3f0a6d8c5771b623dfc2678faa9c234dd471e8e3708ba562c72a4e039c063f5c2288fa09c07118c2258fb29be31fa43c343ed8b6216dc1f68e709bdb3d5c4254deb9cda37ac2a783ab1cd22a3422d8e789bd70eac7348a8d1cf255d42208e7495070ecc1c0458d8b1a2a0c2c985911cd9375e3c98e5a8bb71f6442885da989f06542864c0d83f2313c41c800527e91d762a795750eba38dc9d895771c4a111c72147a78a9e025c76d475d812e30343ae87a71bae153a6edc5230a4a55c26ebcdd7047e1eaa6ebc1d50e320b4c3c947ab8f5609f41478ebc8f573ba41418eb68f4f21dc2bb87a7007e56a23d3c54f10ee4ec42bb957503aa1c647f18f471cd20b4c77787931d86183406382bb04b61e9c3d592cf0f0a0864000820c8953147c29184a92afa2b2a254c49509522b22606d3b10a9d1d763ae8da08a9f025c43b8d831ba2153c7018577181a3ddc6f38cf3807e5402606c3b31bd6379c41dc58725e1153e04b8d830a4214949838c0d1c12376c6eb88771ba215dc0fc8fcd012e360c1b5854f10a220ec6f58de71b8237e435b8cf2907737440fc8c0d10ee15dc6eb8fcd1c12376c1b5883b25ae17f46f885a4981b374404b8d8310ee384460693331bce4c546f6936f2a924b6caa5536f8bfa15dc7e694cea66738442bb803f2b425522708cdeb1c2216246f34c0d9bae21dc6e88577181a16246f3803f06f23d5c3ef43ed8a42149404083ec9baf16dc2dc8ded2b46375a708c3b31bd64bc46f34c0d9c22374404b8d8310ee303415a8de6a62b14842929332a60f4ccc6f64c0d83f215dc7e6836d007e0de43ea88390c061f5c96b8c0d0cd619126f8c54f10a2189c2ed4ddb8a46148430286071be2560c6ed52fd908616927b3c5fd07e233da785c3bf07723d3276dc75d1fba36820fec1fd0ae2524a753c2e11d3704cc287d35d06bd025e04b957b0a1d1d8e0ba809c8a1f143c3b18dd09c23562c6f8450f9d4e1d8c04b88770a1e55d49b788770a1e390c7088e9b1c493846aba84471c6d143ead18e112b3a389401c85712aaa16e403980390a1d3abe1e294b528760de2753ce4f0ec7025c43b8f0b0ec63a9c7018edb1d5e55d47d54edb8b263a12757c5210a4a07e42bb8edb1d5e16c41f24f1f84f203fa76dc0370aee4c1a757c36d25be20e4567860d0c0a0bc476d8d451fd137aeab983b91bd53a9e3b185b9006e21dc2bb95448ec7025c78595a3006e3abc43b8f6725fa3a9c78f85770bfa1d8c28f852109ee13f46af52fd8a3e)) (q (ReplayFast.packedGroup 6 0xf0c1de91baad3333045b78af3197e310c39580e303b65a5e16f960cad2b34d42538b12ad131cbcb448362ad27035c21b563dac7a129c2498cfcad2342cc226909eac4b15dc04c5461a8c2589458384a3166d5a3e399836299e7160c679568d85ba0b9c56c564d83ca04c2ae6c0cd01f5369e31c868a994b164c73f4ca18e5e19ac3278da7186918062d18600973f2e7c18f832b16c92e7e650831d17352da65cf831f06562da25cfcb9f063a3292ac0d5cd056d29862cc95808f830c848a787c128d91c7650e8a608b971c7c38e85cb045a593404181d8ad1706bc18053378c4e127c27c933686470c8c63e56899b9a19fab40c88b1c7d4eee0288218949713fc9dd4a1dad0228741928a4aad0f070429b5685873612225bbc32106462dda50dc3270636286ab41c04101495a0618f832b143559fe1e1857519e552fe314872303d20b8ca5f94979b9a525ab3ec4b3029117de9bf888d0bed59ee0f281db143959e62e085eaacef0cd418a5675a0f2461c14490eeace7056c19d8312ace317a42b6566f90be1afaa21c4b72885596eb2d8af0acdb036421d551b8a061b9a52fd51b142b285452f82e5140d285617082e31429546e6118a3105ce280aa38d4712a36297aa38d47105c60b745175471a8e2308aae6c3352b9959ae1a080f3056d59a63888717066a599e12f95b30625559eab3853aaccb106465f4e73808201aa524ca491ce60b9c16f8a3c9493297c50a82db1491598e0df8538acc307c429d565f83be0c9ca495625894e5892b2ec6bd066530ee00a8c3aacb70b94601565983820b4ab2bc41914e159561a080ef0335594e82580371fe947368e691ed07724702b28c32118f5593e31a8263056159360439638ac9700fc01d909cac931cbc1af4cdd96e232041928cdcac8f0c7c5b15645819e03ea641c31f16c12dce30a827296a72d4c6058c8306422dcab21c72d0e5e3362a49c72f292559063888235062658e2adfcae305ba2bf23d1d5bf0f4558fe99494a0ac7b2c0c2488b0aac771294251848f165558e62e5822caa13542460556378b320ea264fc551193d58d66708b73064a320a62ac109020e3152af5d5ef2bd52dae18d832706522daa8b0c59322c158ce17382e3158958c61718c5a993f154c2fb4bff829e053464f4b53ac622d4c18e8bfeac630c9c18d8b66ac5f0c9c1948b9cac5b17241f4562b80fa01ec0ec5629849e514ab13c1ef01e6067c031805d02ae05640188203055d2ab655680e71595589625084a51a15588e01380faac430b7c532561f8402080c4c294ad12bd1ed63888717085e1ed2b07c2e7094e583ab0ec10505a157d6084864d094e0b94afa5519aa321a02532c72314c9586e25395f494cb076c25380e30c4e58323dac2670c411ec653287b50f6220cc3b4886310d204cc231867cac330c9ca364e059c0a0f42b0bc0cd252d5856ab6850cac27077c19588351b9a57eab08c55d0ac617daaa2c1db2a8a0d7ab07c0e303ca0cac27f88352a8b1f2c3e787670eea5512b06c1070c9e575ab05c2e1184558260e08484a91f1904950421d85ce523c314821cabbb13fcaee4d4983ce3522b03c0e32bad58160ad83372c07097c189560184060b3aaa2d5450265203625394a908ce203440955ff99ea1a6419288750d8522064108880a8d34c1c192814d28d1380e2fa8e02abfb099c18955fb8e46189c33e50a3a16e110485155f98e3e1c7497080fa9d370b8474d55f7a84a516274dc1e51d3557d6072862b2bad3a6e07083271d3557ce02380faabe31c2438b86330d1557be1ba8371090157b613182d0a713098c9ed51698942079c0719169271157ae09084868d07184c322467f8d061bd433f55e982ba0672af3c31f0d32579631386c2abc702dc0ec55bb890e56ec24055e1a6c613a2689cd130c56305aaefcd3d0c563092aeec6c30eee05eaaedc62d18450bfe34c82feab9f219c42f86292b9d57663d982c89ceb39d492883bd24654f2628393c8abaf546433e4a8f8a322a3aaeac027004202daae9c25f26115746088846eab93038c0728b52ab7b1c2438b95bc951f0d44547559b8b2216aa738ce712b3657248a255cf8d821be433e55cd84ee0acaae5c0e10265572614682a121d1571e1da911eab8b06fc27255c3884211baae0c4a7094a343aadfc2e705b631daadec4bb0d111d063a08136ab77047421d55b9a13a42a41dc90bcab6f097cab555b584be55acad9c1c905a156c60838a64ab5f4d7447044718c9a11c2ad5d37726a556a642f8864ab3739c482755898a06139aac1d2e1024956061cd85f68a1f079407083270a1e04d2abec16702be10ea976c13725da19f2812c03f006e4092ab9c12305a555be2588690aad3008403555658b2e5592ab3c1c1090d552e0e0853aa627077c1958834a5ff20843e44099806e4c4c04c41a9806e4c4c04d4181a5fe0f6a0bfc17f034e060209cc03b254504d609c81a9026955260a6939981ce4e62aa2c1af02f5550e5808ca705ce33b2a8dca3d05b228c2a84cafd05ca337aa80c28d20795336022806aa96b015424454ad82ce0c5aa4dcdcd06bd3326664840f19b1524e1af8dcd0d01522e02d847b075d5186250949aa8b7193c083929aa86f005ca1b545989665162a1fc7090e2e18ec345543b819a09ca04fc6712519026e04f8003013550de00f806aa84b) (q (ReplayFast.packedGroup 6 0xe6c6904f938a3a14647c94d819b5e36046d294db1b693f9e01f93449fc336fc11b8eaa9f6320747b08fb09f8f050402185590aae146428a92fb25c200c40b28ce69f63391c7f187d50fc21f7c3c4851d0a361f4c6fe8fb1009a015c1c98f749f6311347d28fe30faa4b9c7d8845f1f953ec62ac85570aaa147428c8043019e4ddc01884d700da0f5c7c54f618aa20ecc7b083c307820ed47dd8f75174a11cc7bdc44d1f493d861d985511eaa0ef41e38f391e96015c5d284731ca73d147b0806b0086394a7b0c1451ca53c3e02097329d130654729c4511bc9381e0408030908b010c30285190a3600dca5a877f0f0e200c3aa842d0886003c05d8f4b013a05144224de980fa4bec7394a8388be11947b78de9028a5ab240ecfe11e1e3ec47b08e891506381c28d85171ca60f3c1e58fc71ef604b433b85fb095a20743f34e539f623d840228f0f1d122a0c703851d0a2e5bd47f385fd0ae2106c729880087ab147428c85b707a917ee28e851b0bf53ec67878a831c0e00f47448fe10aea0de43ef8e538f12133c7294f9380ea0f5a744cdc926da3d826e4c3b328592a0e7f08e891ec23ec47c997350ff2147428b8dc91fce17f4ae28a83083537267448f611f623e4c28e85190a36161c7bb8a831b9201d41eb87ef1cc21f8c2fd8f7aae6b147428c92e707aa0f5c2db80751fce3ddc6e44a839d123d840258a82ab8b3ec47c98e891ec2147428c85871fce16dc1ea8fd5a5ce21347944fb19d123d840258fb11fba3f9c3de97391ca61e04a5a97351b913ec67448f6100963f54b9b8fe70f7a4b942aa8fe10bfa0f3c7e395c526ee3ec2ae2c5172b8a34cab9dc0cf00615716299972b150e14d438296452b893ec621f8fb0ae730ecc28e85170ff6106c2fe8fe0ae6f3a247ee8f60ae37147428b971a9d133a249b6c3c31fc13a260218e530a36145c7f187d50fb61f5c3f0881d25ae3a2409381451e1e3f1c25686771fc13a26b9b851b00d63f847448f0f0d264db47bd83cd1f8d5cde28e851b009a015c1c98f7aae373f8cb8d841cae6b0654b99c08101495c7e28e85172e3d5cc60a0943090ab0aec10285410efe151c42a572f8c6218dc701572d86ae197439054e78116539ab95c1f30a695ca61a286eeae4f196c3455723ae460a84145906aa053407c81483b920595c963318486ae47411414690e29a27344caedc6272bb5185e30d86170e415c8622f846520995c7e7f1971b08355c760ed81dd14155c6e3fe87d8ae3318443078720a92f07a4397949706c55c5e98686ad0ba20c5235fc69709e61afa9a3c31301b61abc35484349dff02c49a34efb9dfe3bec0ec571583e61ce498484b325ea14dc281966cae271dbc3e4835aae23196432b856ca6df07a416d942b26dd5c3e527970f192612ec644841719295c3e527841919295c3637496718bce59c2b85d1e123e211348e057098cb65c1e1cd888d03a2100a968c7cb25a15c16084864d0e5e0d8c3e58767102a219c47094a908a219f2238c109093611c2b81c1e3026d4d769ae968eae030b9c9685501aa02434ab7fce6b18455bf68c691f1051643e2b7dc02d26c55be623f805b075d143e170850eac6f1cec25d853287530ea4b1b96f78b361c82b77ca6d2ddd5bd62c38380ade71cec25f8536ade307a41b056ef996a0c6c64656ed89e6108493e52f38076083497980e8add707a49e7d3cf0171016602c83fcadd3184c21a56c98b461a02b45d6c924a151ee30a827680b30ebc02c84008f7b012c378479d8b9a0f92181c7cb0f8e1ecc3dd968b059106c61a186ee83571ccc2f78303049206ac0d8947a86071e743cd87bd0f8e0c0c0d3939687db0fb443b56e783e65b7625f949f8e7614ea737ce6f040933862c385ea99bb0dc4b6e4b9f81165394a4f8030973b0c7c5ce4731973e3372393c7310e4e3382b72cd0d195e0cac5be56e3ad3647141da91cead8f089cb6351438b06450ab56c1952d595a76352969cacf7078cb3d56438e56590aac4c6a32b1157b633095ecab630b7cad854b58afa39229c4c66127114f2635193c8a933199cab94433823a10caa3ac33f28e9342e2b9949899fb015ca5a4cfb99f6342c2468cfcadc30abc37082b2adbf1b9436f82b6adbb16642b656db8e5a14aa67dc49f19f55b6665f8c95063a2e22b6bc9d7084227aab6ad21f07864812b69d20527d2442ab68c871274a116c22090b8ad9f4ddc2839644abf3010cafc56cd876a0f0c90756cb826e4d741ad569fad3e2de2b64d27f089e4312b63c1632ced5abeb6396af20a55b1e226846520915b1618e8c929653123459456c384be4e52b60ce3f098d45d62db85b922e955160719544a6eb07949ba540580f25012b5fc44508ae49f2b5ec45d08aa110c85953a9a752556ab5dc441226d5ae62bf9144ad6f41ec844844d20fd4fa66d493e91fc5573615b95cd05615ad62bb9290a28715ec2ba9142a49f15dc2be8583249d5ace01f8e7ead635ac4232844f23d15ac68e48451237d5abe2279136ad5b011cb2256aba2324114228912299f7124467d4b0799f6124c58356a99366104c4db4adb85ba2b6ab53c57d0ae244ea98ec3f5263959b630f966ca66b210c99a512f87e244bab52c57b26715a8e58084a719d958f631e858aac7758ecb1e56a185ce2c4ab4fcb8908122e02622c2df18895a7619c8314ad37) (ReplayFast.packedGroup 6 0x3de42398d209afb394c1c98d6d103a11346e28d7d0a2a3ea422c8fc108be3f3c2328e01008e0654b568143027a58ac0524d6d9b0200fc01c8d6c9b0320742b984591b0236ac2e281bb089a0de43ea87df0fc21e242fd85eb047a08ec7148db51b5e36446d24e299c52399c6c88e351dea3c8a6c8c4731b21399e71d8ef51e4d38a67148ef51e31364628c851b0a2e348469186a309ae1ce43754d81847a15cc3f684590a3a14646c8837908ca000c22683d71b5e1fbc6c087e30bf536463ea92e70fce08cc6c847ed80723e4c3f683789b5708f46d5857300720de43ef823b0f1238bc77a8f1c9b9f36bc6c0cd811b4a15746da8c85879a32121c9ce531eb60e4c11e8d9f103a373c79c85fb0fd61e2411d8e231e2a00dc12b4dcf847a367c40e83cd1e9608ec1198e231e2a3a5422e8ef51bca1dfc97387e71e7e115422185c51e9e3d1406784d7086e0e6c1f247e78a3a146403c85bf07b90e4e7118f5b1ca620742b983931e9619bc3f3878125ae16ac2c98e668fcf207471185731dda0a5c1034393903a0e4c7a287e71bca3a0c3bf87e10bf6372479c47e7819e372475e8f3904f217ec3f587891b9e15cc1064393903a15cc28c851b0c0a11446f293351e7217ec3f587e70f121d1c216800507254cd602b87589ca706ec40e83b307860ef41e3837b1e723d2c02b8e231ca6372664284730aba10e49b593631cce3b046f280bb007635cc15d8eec872754ac77641bb837637241c952fd8e7214ca799c4731ee93b667ea83d49d570ecc9f54e838076545a400c049014912b628e851707aa106c3fd87ee872706ec40e8393095a2002424c65b0d1112b61c9881d0cde122c0dd84ad0bfa147428d851719d6349468d8d331a7256f4b844801900212b44248e4d8bf61f8499a484990a620a47b547ff8ffe21242d74d47804203ea256c587100212b47e088538092206e1e786f0895b12b440d87e10bf63de4414c3cb27d512b6337851b0a2e12b422a844308ba049c7e78fa92d5a3802400d42d100217f42c38dc51c9a20a41e58f790bf61fac3c48d47079e3f3c22a8fc09003161c2b7851d0a2e50b420d87f90ffe1f8442485fb10023de41e48fc10cde16ba400c51d0a2e106c3fc87e10bf6214c40083cb1c51351e77a8d471e660a840cb8e009053161c28e8517105239342fe841b0ff21f842fd8e291b7f0f2c67548298b0e15bc41480451b8a17f4378885387960f3c6d28db50b2217ec33787e125f920a62c3856f100220a43c092d71e123a0c33892c2905315bc40085871a8e09e4150828b1c023aac76c48018a3a145c2fe841b10021fec3ff8789109e21249d985df0bc2150c31485a4872706ec40e88531b7e0e4c7e588292687012c2318dfc90531bc422a83cf1f750e4e2c38e4710523f6c1c993b30fa609e41458dfd1daa3aae02592c88727391c01b85871fb615bc3bf87831cb21f8440188511f16011437885871fb615bc28e85190a360f2c7ba83910726150c2a2800b0bc610b435994f51f4920a601b8fdb0a3a146c0b488291f963aac3bf87870fc21d5404e8009072601147ba905b87961bc2755c0370fa64c8c6fe81971e5920a60b480370a32145c35b850110521d5c3c494ed26463aac1178f2c9ec31e24a5a48538376161c7ed856f103a3d840b4905b10a63f2a82dc5190a2e0664ae28f2d0d7234c42828d3690a7146428b86b70a02209c42982310bc616e47554fb79f4a11446fe4f61837601242c38fdb103a147428c80a500da02047c585b707ba4b9c426934304723cb273bc0571b0f0f343acc043028a01aa0ddc759037620742c58d8704763c547118f551aea3d842aa85510a3a146428a85171dea1dfc3f092e70bf63e4c79c8f3f1cee3d2c1e68ce319d2339ca4583f70a5e416a7b7c5fd1ea93a2674480a508a23dba7d8c3cd19d539de22e84431bca39dc7a2475983761d647aa4f9f8b724f027b7c0471bc937de22484631e8a536c6f24759837620747a7875908aa3d2a3accf4f0eb211247a247598aaa3d847a787591eb6118c6f28f610aaa536c79c8e230bf61fac3c4823d1b3e3bd411d8f149b9f00dc6c3c23d1b3d1d6628e85170bfa112420d8f450ff21f842fd8f3908c611546f294db1e9506ee40e8f611f6206ec3ac8d87007a117c2aa8fcf1bee1f3422c87f91f6e1f842fd8f6f089a536c7cf4d878eb23d842b783790fae1fec3e6845f1f9d1f3628e85170bfa106a3accf610f9a1f543f085fb0eb135b611e8d868f9b3f8c22f8e408eb31d6422f8f6e8eb311643ac87cd0d8a113411e8dae8f9b08f46da47598ade3d8422c8039089a0de43ef87890eb21b1471a8ef504763c8a3acce3b1dea08ec79346c588e615542a8936300420f341d741bb9f6220747b085550ade06ec362803908b211341bc87d50fc24b9c2fd8f931c6a38a47178e3b09ae11cc21a46c5903a113440e8f611f6206ec6c385550aa615bc28e85191c6a35b471784591c761b1471485fb0fca1f843f887d507ae000c1bc46c5a9b611946e741bb9f6220747b0858b26da13acb8d856f007e0de43ef87890baa1bec0d681bb0dee17a46d480b9053a1d643ad885f0f9a1b141b08cc2ab8b146428b85070a1234aa9b6c56f1ec200fc22683790faa1f7c3f092e70f1217ec77a8f9326da08ec78e536d8476147428c851b1e463c6426b8ce71a2e))))) (q (q (q (ReplayFast.packedGroup 6 0x147428c851b0a2e10bc6c087170f9a180c30a86131e2a12149a9839b07ea07240e0853b1a022cb42528f831f323b34063842d100a1fc43f383d71f263a8403696411b691f3638b95ef0be606ecadd839b074a0fd43e685890702006c66e47cd837614645848e030b0a188468487cd1ede340a6c0c42f0a323a0c2014d099b8a3d2c1e38f549613146428b801b13c214ec0f9806a8c433d6c7e0845b088238049bb8fa8895b0dcc2c28d80885f12b4200840307361fb420183a3073610041ef83730376145428b881d0c4215b4217860f03a6121240ec3730c26135c2b6853313651fb60dd85170b1216143f6881d1e963d541e385fd1a1214cc29d81f309ae2c2477695c0903b06ec2c485850fda145c6e28ceb19d217f42998fbb09ae11047d247ed9eb63f0422084531f52135c7e744ad8376145c38f8f1d0fda162425684d707ea14cc79183d119d112b61ff839b074a12b23f6c1bb1e3a184c38b95ef0be617d440e856c895b06ec2c487ed0f9a3cfc7a58f55078e17f425647cd9b8a1f341ea8f8b1c5e17f4b8f4dc587860f047dd47cda5ce1f543f787fb0f9a3f8c72347ed837616142c4856f1f1e3d6c7e08fdb0786116c22987ed1c023f3c6e28fc72d593c7638b8f1d1e29207628b881d038214ec4d9481d8e2e2234310c9b7131a105c458442f8d4e1c84200865f07be15b21c9c7090e0e5c1a0b0c161006106ee40e81bb072610bc6b686211f753c9e70183fd08060f7c0e897250ad93c8e7918f4b076a3daa791c3bb07823ce278ec71107ea52dc2424f1983960fdc2744f15890612040e88ef58e2e100a776d49f0cb6582276cd41f06bd372617384ab1b913a0e1cd8ce714ee105c69646818a321a046738519082e29da340c5191a59188622c8f54885f0e4c28c851b0a2e122c310842f1a9e2a4c6af84171a0212dc25a8b2d0d02358271ac3fd07fe1c5c2fdc1d1091110be2fd8e351d0610bc1e683fd07fe1c440e584e8885f38d42fd8ed907fa38d41ba86210376145c744842f1366380a76cc3cd1d053a2628d85171a453a0e310851719d2188473e44e189c2138c38894489c77038c71d4e679cb24eca730c16727c538ee0da81ad03720c949af817a9c6b147428b8d190c4317ec3108e3b1c6a1ed4726c51b1a5138d671a96e70c42146c58786211c6a1cec71d92f11c9a394e28d8b829c9b1884245851b1c9a0cac65c4e4d81c606d40d681b926be292a71dc6210ff938d6310848b0726207428c851b1c6a12f471d8d53164a189c6aa85091722038c6e482e7199938ee31085fb103a146c71d87b58e721ed271ac621103a146c71a87fd0a0638ee69386271a511fe628c8e288f6b140cb3195888c4312bc0dd837b0c420e4c40e85190ff23d54281844d19ce3e941da8f328c4306ec2578393103a188429687f88c4312c425985fb09160e4c0dd881d0a3a14640d68e3b25e2393468e8b17137626f45c58d3d01c6576c27f8e530e2e1c4470187b5085e188464b824d28d1394e1fe840108e60e8c0e586a709d139363138b19171a038c6e482df2932319a71dcd2f0c4e34c2353c6a70d5615b271ac1bb07261fe440e45fb8bf60e4c40e8fcb1c6a117c7aa4e358bf60e4c7e581bb103a4d0c9724e299aca2a5620b8a949b931bfc0d681b90dee54626d5cf75076a3d52340ccd30dfe06b437b82e70d023734b474d0b9b56357a3fccfcb08be118c7aa837f1bf91f9668084171abd17ee3fc881d07261f9426b8fa5079e17ea3f2c7e50ffb146428d8d208ff31f9428c851b1a42135c0dd837b072620742fd8fa48fcb0e4c0dd87e50ffa342c1f580170ff20e047aa47f98a32145c3fc4d0b8ffa1f946e48d0b1c4702241f54df78a32145c6d7cdaf1abd373e38b83f5091137263fe85190a2e14bc6954daf9a0236ae20b8a929a171ff43f283e51a1611cc6d581d70e3e100a6d5cd0b08ee1f9428a81d9010a3d5a6d2c2df261231b26c8c47b07ee0762685c3931ef620723fec81d07261ff426b8f7a8ffb135c1c981bb103a1ff47aa4a83802e588a422ce7d19d11ffeb54899a8ffb4ed47db47e58fca0f7c40e851d0a2e346428184b11a3e189c68e47e58b9217340dd85190a2e1f941bd87f9895e34aa3f2c393103a14543f2852d1af63d5439084751ef51f9628c85171a5517ee2268f5487272a0c3ff87fd0bf620741c987f9108a3b6479f87e508e636aa422ca830ffa17ec40e83930ff2388c3fc8d0b1bca21146c88f449a1717f43e987830f02214496b8d0a8fff1ffc541ca830ff91ffe3fe85fb103a0e4c3fc8f4f08923d14642855d1bed1ff62fd881d07261fe40dd87fd077a1ffa3fec5fb103a0e4c3fc81bb0ffa1ffea6a8f388ffb39341c947e59e8a3cfc6cf80811d1117ee40e83930ff217f40dd851d0a2e1ffc6d284ad1b5e17ec3f287fd083536be79c8f65008a0e0a6d2c3bd078e3daa3ffc81d072617f42b9851d0a2e36941e3866f0ffe106a6d2c81d07261fe47a58a83837639823fcc5fd07861f34b8f84590ff21fec3f087d71b4a11949a2844d0072373c71d8fb1150536ae28c851b09ae3482541c44d15063da26d2c3bd0bf536461e68dc89afb1cec29943939afa0e4a6c0c5c50ad935f60dd8d6d808a4b921c9ce53103a15cc28c851b072635b46be803908b21fb422683791f823e3c7d487d508be1f847e785fb09ae) (ReplayFast.packedGroup 6 0x6eca6f847925e2049c26483a5174a17d4729851503761a143f287950372122c0d680e302621d943b7851b19725c3c69484ff27411f9635185030e42071429c46818a36339223cd2f10376188c37d81b5035a1bdc28d853b0a6607cc2818d0919562dec5818cff07af0cac66e43d5861a146428d8cf915160c3428c851b082e3542186c519061a070c0e883d507ae11e429d84af0962201223cc5190a2e2a4c6b087e508eb196c25a888c87af0f5418680b5016606ec37f8519035a06e437b851707ae11d4680839b08f21a0424587ec8d03145c28c83d507ae11d4680839b00d21a023f6cd6d07a11a060dd86230a3206b428b847d18da3284669447d9c7e59b4984447993c2278c311858907a2122c25b8b2d25da0b7c1728c6d185a199c03394a088eb146428b83d51a160f5e18681c30a7612bc34083d5861a070c0dd86230dfe1bec0da81ad03721bdc1eb84750a764bc425784b3096214e4281848b09d611f41fe84790f2a0f5469689e91ae2137e5108417171111f60dd94df07ee135c1d28e3f08f733bc6298b0116f258846764475861a075c28a81bb07ae5c6428b84df08fa0ff41b9847b08ea1fe43ff87ed1e4d1fe618683d709be11ec23a847d07fa0f7c33181bb0a2e20742c483d08d630d8c6e6867a88f70f5c18684df08fa196c3338f15091611ec25b81bb0c461bfc0d681b90dee145ca398c610d622c4a23dc1bb0a2e537c23d447d8e1e11f478c44df83ae074428a872109be0e6c5cb44df8912137c1fe43d7861a07440dd85170e2e17d42f983fb090e12241ba861307ae12d425887f908f70e9467443d78e2e0c340e883fb091210c40dd861306ea121c1fc85f30bea02d405981cb07ae4bc425784b32b121fe41d28b0119da2de46248cee87af145c73e8ce913664a4a186c1bb0c461bfc0d681b90dee145c1eb848b061a11ec63784b7096a0e6c1ff840306e60f8438b89b3162634d497682df05ca318460f80672c7d31be23d8b978a2e2112584c5590ad618fa358c2df25d913862c285ea88f70f5c5cb8b0909660c34978848b08f60ffc23984e11cc213ac35849e996322bac5558b15064a168c9aa95a90cf11ac60d686f71b022c645758aab15e62c5419295e727e24e5a23dc3d7096206ec5cb864316120c3425794df09664bc42d0848b0dfe31bc201847908f627a46c088d916322aac57984ff2c265a341ab95ed095a1ac26c0c1bb0c461bfc37d81b5035a06e437b8d7116de0b9c9764d718c46038caeb82e7198633746b3c32518f9337627f8cdc9a5b33bc5bc8b01191213fc1928cdda88a292a637c1bb29be167c6778b7916023126b078ca6972f2c240dd830d07ae12bca6f84b109664bc424586230dfe06b40dc86f70a061ed429c81bf020611cc201859f2a862de4b038b0096130f5c25784b119da299669c841714f927a623c83f50f291ac628a872109b63f2c7a78fcf1c8217f41e1971e87ab2c5c5c58d3d1c76325a186c5a107ae06ec28c83d5061a10041ff85f306e211cc1cd8df709621fe435888059c5234123fcc5890702006c2b646b189661ac428c87f90b4634b23fcc48b0376188c37f8519035a06e437b8f550cf23e94436844f0ed204c4588442f8b463cb2186c3d7091606ec31186ff0a3206b40dc86f70a2e0c3425784b7096a10bc6b08b2d2cda3694976430d87ae06eca6f830d08e60e94358430d8376537c18686b08fcf0b9c65646b18a32339a2d0c5f50746100a186c30d0b3f0fd41d2cdab07860ef479c430d87ae37dc259851508060c341ab83a50fce3d521d2c3d7080611e428a83570e4217341d28df709660f0c7a285a11c463642186c403074a0f5c6fb84b30b3e1fe41e18f45061a16862978f4f00d6112c0218de4861b0f5c20184790a2a0f0c6ba87210b9a11ec25983d50376146429c8d912a221b347ad86b10bfa52341868b2f1aca2e5c6378d670b4229923fccf5507ae100c6fb84b30a2a35ec3f3cfa5089e111c6fe8fcb008614bc6c892e1030e03ea2cfc5190a2e12c46d743d587ae06ec31186ff0a3214540d686f70a2e185430983d5085e339c2cf8633097212c46169309165a31b416b8d711e0a5c641de83f51de1167e28c8ce70ff21bdc0dc81ad0a321bfc0dd86130c2a122c31185150b3e1f9c402971907ea38fc2d095d7162116862d082e713cb0b7c62448058c26185430185190a360d5c0a98d771ade031c216880b1ae21eb456a95868fcf184c30a85190a2a145c25981191b9e5c641ab81531ade31b43e6c2bb1ae1167e0dd86130aaa14542cf81191b9e5c646bb844f06f635d22cfc51903761854245859f162116869848adf05ba2be22cfc5190b3e0b9c16f93091891167e0dd86230dfe06b40dc86f725d910be24584af096e12d41cd8b2d1ac238fc6af8c6d05be19f443787d12d1e334a1eac3d70a320ffc1cd8ce7037610bc30185190a2e1fc46af89e513d212c46b283c30b42167c3e694d71e7e16dca0083d48f9b06ec21783c30fce1f32217c1bb0c261854301842e8fcf06ec30986150c060f0c3f347f18376184c30a8603085e17f41e187cd0fcf535c76087e70a32146c79f8f451b3e031c21692d31f251f9e28c851b046220ec79f8f451d2a031c21692d30fcd1f36a6b8f5a885f146428d8f8b1daa3e94063842d100a1fc41ea87e71f263f847ed43d78376)) (q (ReplayFast.packedGroup 6 0x17ec596966d1b4918062cf830d0376188c37f8519035a1bdc28d85170c06353c3008d010726122c33e886f0fa20d8c66946018c06167c28c85170c02334c3588d5e8c03167c308886b10b6180c38085190dee145c3008d5e8c2306ec31186ff0dee19f41e3867a8c07167c28d85190c06354466686b1037618442c28f088c070c3428c86030c42340c25783928c43180c18687390b3e19ac23d81bb0c7e06ec31186ff0a3206b40dc86f707aa122c25992ed165d180e2cf81bb0c461bfc28c81ad03721bdc301848b096619f443787d10c424bb457c4621835a1bdc1b14603861a167c23d81bb0a320e4c3018cad0c2216242c286210d6306ec31186ff035a1bdc2fe86b08c230c3439c859f0cd611ec31f81ba8c070c3439c859f0cd611ec30181ba8b3f11ec18686110fca167a308c30d0c221c240dd85190a2e358434397091b5d1f9630887070a321cec66b868116620b6ca4c8c708d0312cc08c81f32b5605222cfc30d0b3e184628c851b0a2e353c39d8d528b3f167c18687090376146428b8d610d0e5c246808f05078e3bf22cfc47b061a06ec28c873b0e72167c1c98d050c070f5431f459f861a1cec28c8d65095e2a54682447b861a1c2438381bb0c46146430a861308f6167c39d87390c06122c34085fb073620142cf86030376188c186861508f61cec39c848b0d0212cc28c861126121da63b482e705ba2b7a3b4c9e515f11846186859f0e721cec0dd86030c46185423d848b0d0212cc37f851903721bdc33e886d0ed2184457c970314b11f3628c8c8b15da32742d18dc91f4a112c7e546818e0e1bfc28c81ad0dee146c6aa8ccd1aa61f345a2851b0a3233343f2875c8c070c342cf87390e7611ec0dd86150e0e188c37d8519035a1bdc28d86031aaa33346a986812e5613ac3e687ad0fcb0b749ed8c6a8f9b146428d831906560c7c5c892a919351eb636193f12c911a0628d85191aa63334592875d094e06ec308c6230dfe06b437b8c348c070c342cf87390e7611ec0dd86130e121c1c2fd839b090a4bd49a981c10a6a13ac30194df1a11180e0dd86230dfe1bec28c86f71a0a340c6838c57160a0b7c253867d1f7621942fe966e8b3f145c23d8519061a1c1c38481bb0c26146c6a785fb073636ba23dc59f061a1c1438481bb0c2611ec27281cb0806146c28b8d23073621122cfc30d0e0a1c240dd861308f652cc54c84e5037e072c20187070dfe06b439d87390a6a190c245859f073612cc3018b8d16f22e245558b6316de2e2c2d182e7063e524a301c1bb0c86122c2cf9573091606ec31181ad0dee5a643018b191a7a319c07182e72c19180e0dd86230df606d40d686f70656180c3088cdd162d184624586ff0fe1180e632960f15b1167e37f851b1a52349c5c18cb90ffe1fc49c48c5e88f7146c28b847b1a4611ec18681bb0dae13ac28d85051a5234940dd86230df606b437b851b170632e4195836127e24d5223dc30d03761b5c30987090e0a1c1c28a85fb07363c6420084dd0b3e4bd49a986030e7614140dd94df1a1211ea301c1bb29be145c6848ce88b3f1b5c38686870a5a167c28945fb8bf6100a2cfc39b1b2207bc2654479846255b21eac1bb0b123422186c30d0d0211e42848e53061a0f5434084790c0606ec311859f0e221eb429c81bf03e61f34a2b84e50c264d8c0168e030b1218423e6c6ff0a3206b40dc86f70a361d74b038b248f5b1a0423c830d0a32146c3d6459f88f21a0418685190a36167c3d6c5031a41167e2cf830d07aa1a0423c86030cd606ec28a85330a7206fc0e181c503e61004201971909920dcc1ce83c90c221d7435183df09ca5bec2b6475d8a32146c66682e7164918460dd85852c7a06e437b851b183632e474d8b0e8b3f11e434083d5061a06ec37f81ad0dee146c30885850eba1a8c28186ed0b3e32e23aec479037616242c2963d0d020f5418686ff0a3206b40dc86f70a36223461393872c362c92308c4790d020c340dd85190a2a146c3088ccd1306260428187b50fca0f7c29c860f0ada070c2cd84028c231bfc1ea86f70376188c186868108f2180c33e886f0fa206b41b146038a32146c24584a70a7614cc0f985031649167e31183190dc6592429987cb09161d7223cc681061a1ff49788e5303760f54335881d0c7e183c30986110c0637ac32182790a32145428d84790e42054c6bb8d6f018e10b440587ad0f9a096a23cc6810ffa06ec1ea866b103a18fc3098611061a167c29d81bf09d20fd43f681bb29be11e23f8c2dd2c25167e34083d5061a146c2cf93870ffd167e186851b1a4a06ec1ea866b103a18fca6f8ce50b3e1fc23fec30d0ff92076340830d0a32146c40e92f11a4120761868e53037616242a88681061a146c4f49387103a33924f4c3d5061a146c3ff488d837616242a885190a3633e440ecba507491ffe65c8d292c1e2c3a3fcc6110c262a623cac1670d5e0c4a3b7c87f0ecb1f441b043d587aa1a061868e8887ab0c340dd86230df614640da81ad0dee146c1ea93870d0214ccb3087651a424e1c186851b0a063934587830d03761bec0da81ad0dee146c5c1862319ba0c64196832b064a260c603898118fe18ec319956d1c0608a4b8887948ecb354c5958cd11726140c1eb8d5c8d03146c25d8d2687ab0c3428d83d50d021d94693830d0a365b9c5874765861a) (q (ReplayFast.packedGroup 6 0xbcc75f8def1c4200dc1ab835529f23d0c17a82790b02095c302878510b21ee47758217044219c47a942219fa60baa10bce21018a0bcc75f8def06ae0d54a7c8f43006e095c2288de3019a1bdc7a481530efe4b1c96f86050b020db4a9681fb042e20e41088222842f054c2a1821f042e55940268d871e6d03161ab83550a823afca7c8f4306da38846f780372a5a0bd413c815303f635d41a58eeb040a1dfc3c3878525be1d543e18221044a091412185bd0e06083c16082bf0e92031405d82770c2a3d7c3ae816d037a21041ac86b506611d761998095065e1ad40f4929a8e0737bc17a8eeb06aa1c341ab871b1ea61c0c15587ac8e07023c18c8355038a07341ab8de3033605bc5ab454185ea09e471081530e063bac15d82070a7e1502381c2f504f238840a9877f0f4a3bac15d8855000a07fa17ace2102a60d541ab87e505ea1c0c789828317c91c0e17a8e21045e08e411d8e931b3a3d6434dd4c525be1dfca5a42f58fca38841aa869b1b3a00dc17a82831e2608bc11d8e931eb215f4a5a87870f061d54428870306921acc7464703845e3a4c710803702d253b234dc23104721d7217ac3570696054c6ba8e210fca3bac15d820517422f9c3bf92c70f4a28bc5f881e9015a17bc399869b04b6002c0a880c1043206f43bc85950f9e221417a96f08d3702b40f485450d36182410c8703107a221402787c70f3e1de4b7882f704911f961aa83571d7e541ca7c945d0f9b553c7a147ad9ebe1a2c3388c3c8ed3182494d475daa623c4a380c03502de027237dc57d2a8e52d237bc35506ae53e413782ab1e86110c7af46b185763afa340d2e100863be407f818725f5188631090bf2492113c93c4621a146116c22292408c0307940f48a108b3f390c3008f511e5e21dc2bb859f0d020ecc31085fd047a3f42340c8770b3e18047a893151f0e20ec7e892db299118862cf86011ea24c547c3858d0b52210c42587e10f124a8c00083ab2a6e3dc2300c583007e21dc95187870fba0de41d983b91bb63dc22cfc6011ea2167cace8f868b3f167c2bb88768b3f36ec03a86011ea200dc0fc92a30f0e0eac7b88369012e167c3a4805107d918066dd86011fae562c7d0844f012d1806232844d1bf255d47d0459f817e02f476895971f4114c639482e3106a1f2cae787c88a3b08248f891e1089a11448e093b52101134e2c394f688f707cc0a4443189da3b6c417886087af05740f88505033d0c362798860837713d426941b99042204a0d6c51d035a0c3431041ad87ae14c4218830d037606b40f8850925e205743fc86430e0a139c31f855326324994156819c835b0f5c2988431061a06ec31186ff0a3a06b40dc86f70b3e1ce429c81f317022c3465b847b1a39167e218859f061a06ec31186fb0a3a06d40d686f70d0212cc30045318b3e10c4186851d0a3612c468a43d7837610c428d86f7035a06d428e86fb0c460c342cf85050a0614c4b4f84310a06167c34084b307ad11ee173847a8d03146c28e830d1a2914c625784bd0a61167e0dd859f0cf716246b6459f8b3e0c3428e86218a32345a1ebc30d0376188c37d851d036a06b437b83d68b3f167c0dd84310bf6342418686230df614740da81ad0dee338c03483d68b3f10c42cf86038a0a2a1a300c3d7170117ee39c85030a650f5e65b8d1f07ae2c322cfc30d0a3a2e02298ccc51a862c6c1eb8b8e82cb140c081416182ca058228ac0411c0d11ee07184a72bad10c6186851d0a2e3462217c76f0d810e9635384ad09cd0c36217830d08620e4c1d28b9688630e94744442f83760c34343848b074a1c1c31181ad0a36145c6918d35197a39f467484b7194255cc63043d58996131c1cd85fa874b10bc18683d50a5a14c439c873b08f61c140dd86230df606d40d686f70c7e162421884af096614542cf83a508e652cc30186011a7632fc5c4960f1629180e69e8b1719822da466e8b8a8c03168c7aa8fcb088e3e9228ac3d503760c34382870d08f610bc39d87390a5a14c4a258431096612bc31f85890916188c37f8515035a1bdc0ae8d91074a33b46539543186910c6321851b1a4e34942188e5302ba2a64a0b8341033d10c628d8d290ffe13fc25e8fcb0b4633921eac42f061a1ce439d847b0376146c21886011a4a32e469486030a0a18fc5c183d50ffe01a467246038376188c37d81ad0dee146cb958a87161e2e0c173832b0d625664b24460188620c3439d851b1a4d10c618687390e7611ec0dd83930c7e0f5467681bb08f60c3439c873b085e18fc1ea83930c461bec0da81ad0dee10c43008a870b3d18061ea81bb0c461bec0da81ad0dee14142cfcb79194e33bc1eb8b00886310c40dd847b061a1ce439d842f0c7e0f541c986230df606b437b972b09d614145bc8ca719de0cac3d64431837611ec18687390e7610bc383863f161257bc1c9870d0a2a167c08c81f32e564d4c0a4843109b25cc405988068b3f0f54aa1442f861a180c39c86010b3e19ac23d87070376146431f86430cf614b43808681095e1da498495d32cda0aa4310842f19aa105c52c442f8a320b9c3e68b33165e0c7c21747018eba12f4446467b861a180c300859f08f614641ea867b0eba01a4446467b8e0e1a041c986218fce2c12308d3092cda4bd2301c5170a320c342cf86011b5e146428b851b1a9e1c24383839b2886) (ReplayFast.packedGroup 6 0x303c615831d084205b45aa8c2f29ca4b020c9c00d1eee0042061c1931f8a030c76594fb1f2e003400884511be6547c2aa93b48327030c7658279001a00441aa8357056a162430a8db304ee38e400c93ab07063efc10b8f8082db3c9474f82f3001a00441b781530e2a0d543868fdd1f7e090494c92f90afa16e415a85510ab25c347e28fb90c0e1ae42c989771819030e0b680c3049a0aba0b6c00d00224ec4061824d0561030e11d8fbf045e3a7c71c8279047236cc9d9878310a216e49828fb8801b00347df823b018638e40c98ecb007e160c0068fbf1e4a084c0b68251050608343bf87a525be01cc17982250f1a4d442a38f971f02097430984d7017610ea109ce3903263b2c7928283001a3efc01f815303a6075c0e281cd1b6608dc74f82f310aa3bea0b6cfb51c72064c7658283018600fc2c18715039a083422384610f0e3e5c6f9875529821d8c27394eb1d3d030e71c81931d9600fc2c1800d1f7e35e40a9834b1f8a0a2c3038213047e3c9412b877f0f0a4b7c3d288590f860914359862f04a2181c17987e7159e2fcc12e833306620b0c16285bb0b7a090c061816d1f3909160068fbf048a09461198e9e848b00fc12b878708be3ed43c287c30eaa1dfc3d292df03263b2c303828b1af2054c1a5807305e61f9c5678bf326a2097416182c50b7616f41218f8101861d744328ec8847f003411ac23b1f7d084e71c800d1f7e36cc109823f1e49084e0068fbf046e3a7c0c98ecb007e095c179877f25be4d447c088651cc9064ea7d8f97032611347e24193a9f63e5c1aa8d45032500361aa82351f8a003476594fb1a8a3e5c0c9c44f1be5003671c800d25be1dfc2bd803f04260832006ce39001a023c1ed8e9f0af60ddc01f8129042608343c287c3048a05a40c981951e4a3ed4179965c848b0f6c74f857b007e084c106878310a200340478377025208d47e28e8d0d66091479282f30d7a1e349a88fb51f2e3a3c7c0424586aa2b4a109c00d011e0ddc09483db1d3e00fc2bd835504f20a0c792819306921acc7cf92a2801b0f6c74f85b90af60d9c0a98db3007201cc71c800d02d253b43a8875525be1e1ca628f7f04260832006c3db1d3e36cc71c886b1e4a01cc01c85b90af60d9c6bc815303a6075c1a581c5039a21b496f94c51efe0be417d824504264ecc9e187870eaa027477d82bb0019084e0fd825304a220e4109873e90db0d543bf884d041a569c746486ba9d20a0c96f877f27650f6e1ed803f1c710f6e1178f2506aa53947c082351f8a15ec43582311b6638e403a85b705064ecc9e1877f0f0e4b9c3aa83db013a133419294c10f1a3e5a435c22f1e4a0d54a728f8106ee37cc142886b011e04a2435c57b1b6601d40b7809d0eaa1e1c1068e38846b0d542268f9729f63b2c4358e3910da3c944398e9f29ca08d47c082171b6521ce71c803f089a3e5ca7d8ecb10d6181c2bd836702a607ec2dc820d0efe20e42c98fb890db38e401f844d1f2e53ec765886b0c0e188c2bd85d506ce054c0fd871506aa1c3418c86b926461ba43bf87830f4a21449998f8129d63a7c2dc82f30fce20e41088bb690d70a2c71c4865889a117c7cb84d71f69216e12791869097148ca054845a80e09da41ac5550bd520be3d18b389057010cb9d481d83920c4a403c31d276e0534a3c48058df20c023ffc6a92bf91ff62a8855d0c8d1f9e30382f304b11f9632e86908f9b421c22791c6842f15f410b47b9ad625ada3d6d5db2bbd1e7eb368e3e8efb0f3ca16476992fe25f4018476191b623640184703a932132237bc6f72c162c5a37bc2e305ce2b1a35ac1350d630794a1545dd8aee081a2cac2071be256522b3c5c507d5152e5798c4305ae30122a2d209077a47fa176c2ed1b091506ac181d886b359b4a6082b085eb5c8c8d1828921490bae2c1857723890ba62bd85750afe4a42111c5752d7108868e091e1089e420210bc0371ccd08161028d2709262c5a102c491094e2c3a0b5c5670ab217aa095c551075d031632e82d08183098416640998cba4f4a04ad41b0335003601b82050efe4b7c7bf82430b7215f43c188510f4a4b1c3c481fb01324c7c0ee8725012a0864006804f0ed21df204ac5450b2a096c42080c1037900461ab834b02a635d471082f504f20314789822f047208ec1a083431d2636747ac952d02563d7c04a8eeb0b724ecc3bf92df044a1e0c42887850f721e1c3aa87a52682090c122857d006e004204ac12b1ebe031478982f506aa0d5c75f94f9054e1f32008c5b905f20bec30382bb04b6004400580c110e6085c04a81df03b60ba204ac09503d22d62095c0c51e2608bc749823b1eb216e411c8d9d2a5a388417a827927661dfc96f82250f0621443c287b90f4a054c9a08243048a15f401b834303f635d41a5835705520ab475f8de31dd60be417d80bd0576096c2a586090e7e013c10b816b02564bca10bc1bd0f9e210410b8c51272e177210bc7290e460baa062c2f504f238840a98355018a3a4ca72823304623cf47ac8d9d0b6e15f49d9952d006e4f0c3c386b30d721d547af8701013a378c0b48325055655743588eea818b0bd413c8e2102a607ec1aa8357018a0bcc75f94f91bde3d0ca96803706da085c7af8d450c2a378c13b816f017e006401082050efe1e1c39f876100a211140748f371e92049c4154217818a)))) (q (q (ReplayFast.packedGroup 6 0x3272662c3bd248d32b60fc803700ea4fda655c31f12fd328e1b78c6e993b328c80f4c8783f215f42db94a5041931b6183836f18da321c88d836f18de0dd41b7923b0766009400e806b0892492c225909d1956468464e92ba9957155c6d180990f2532761b78371245e09f4103877f258e32748ad4ca3846e4602650c38f085931fe0fc837506de48ec1b9923506ca183406388390e7e16dc2df807518fd3276028859704320ae415d87932341321e1838c6d06e20dd42239257077249da63fd181203e08dc9244c6d860e0dbc1b88c6ba48a49741dc928296cf15a42ab8c6a96bf398428844fd96ce2d7a183cc7f18da13f46438307121224d42b4802f0aae0dbc00e83750202191c07386e3193742ec84e84472161321e183802f003a040461a4307926a0d1c18385690aae191a635c64718690c1e2b4802f06de0dcc643829704fa46a4937924b04ea3f8c17883070faa31ac8c24c878ad200bc1b783731916470413a8fe305e20c1c3ea92df190d322e8c6828b23e1321e8eb935122ed13f663f8c6d190e0dbc9028fe30fb221441ba921509fa113491144fd8ad2155c3238375242a0dcc908836f240a1acc99992210dbe487427e92a4990f31b449a8c7f051e33cc1b791c098db31b413c93e918ff0dbc1b88373225a449c1f883d113260ff41ff88af133e1c240e184190a762672638c36f06e20f42637c577248d31b61b7911b06e248bc13c897f248e47048ad85910aee081c3bf8781258e4b5c96a8c4898d74b7c9a8481d84be0b3c166870f10391f9e017801d0fcd315e2f7892698a31c3c382868c9893165c9dd4c3586de0dd49d2924b184f4304227927a981b1a2c4ccc70f0dd1247e24596d089e304644cc44ef89de13c448f42458a0613f211fc245047d26661b883750966120a4b0c37306ea25847308998980f0dc41ba81070212255c71f89d293e338fc4a644f189e227da4e5c40f0832272a487c8f71c7e243a278c4f113e130068a090e7050243ea27ec37306ea558a277c4ef09ee13f44f144ef922a13bc4894bf589fe13e448a4bf38232120a5f3c4b517cb196caf74bb781ce18b4aee4ba38a0a2e425d0c37106ea046425b8482973f07ccb794b9d86de0dd45cbd275248a113494349f586ea127425284a3091e23944fa82f513a52e4e0f9853897230574a2b4b8f83de03cc0cf4b7ba8ee453a5b5d5a51116035408144358c3610d25b4c1ef29192d9e195821296bf084c5b594f096b307bcaf44b57863e4cda5aacb55053a08fa5aacb5520a60a1c81f4b55850a0a7c8764b478db61b443904b45a10a471422791e4966718ec3474b3186764eb2597c2d31657166c3338ba4964b166c32d8ba4857b5c8c15e474185b61d02590c5c10b861c8258dd62b2bc52c1614b828f24452abeae48aaf01ce2b3257ec65d15f31cdc3484aed8c76162a573d63515ce2d9c1958ca295cf0c745ce4ae3832a2a1a56fc5532a1d1d0632a81090e824f72569c7d910a2178246dc73b2cc1219643288db05b60b5c6054a95a23644c4227904a951712846ab485590aa44723aec11d0eb92966a728335173d27a6309843a93cb1c5c384869087b702cc1ed4983a49e450c8908571223d25de31886370ad9250e89d8671227d027e04f928891b72b3416a8afc911b50bc446908b08b2425a446c45b08ba482a439c32d190d21b608e848490d746fc22191c890cb2fc457182e1189921668528455213d215642a904b2272033c9b948558882114c89980cf20991f9e0cb81008f1b00e41bc475d8cb612123a8d0a108ba494235dc1f30a7518be01e83788b7b15d42c994188b7743f4337910088e3028454143e3a27e442c156904a87b70f8c20043838dbe13821a5c40f16410cce44593088663126c084874108e10bd608c865b0972121215ec2f5224509762c9953e84af173426d83ea84ab185c21d42538b12191a128c4d708750916145829d054241a211fc23f05120a6c8cf423fa12e0a0c83b4235a44e119490342258c9a1264b64416dad024c22061c5530ac6191a006c00d1e4a05b471c80c3006e08d474f807315ce38e411294b51f7d08d6006822f1e490896006823b1e49030e0068f25046a003479280c302db08e46d940c39c7215f40618355001a3c940b4834902da1acc0c9c5e31ec2215a0b6c3550b7216dc74f94e51f0100360068011038a073418c816d1be6064c11f822502de0ad46d9423f856a066a112c22501862d32112c16d1be60a6c71c4213a9c22dac5bb8b5e832705b46f980c306aa0d5c7e2829f1c7200ec2c0823f041a1dfc3c481931f7e1ae42288c0112862fd45d18f9729f63b2c05e860705e6084a0c9c16d1be63f1414f823f0326089211fc319001a004438a870d0dd2161c94c871506321c34374816d1be63f1414f80c3001a00441aa81c5039a36cc0cd816f168e11447cb94fb1d960af41798e9e844b05b46f9831901860d540e281cd29c636ca0b6ce39001a00449d8835501860d5ca2e8ecb05060c6438a870d1f8a05b47da86eb0d7630920b6c00d002205b47cb80cf1f8a16041aa80c306ae5174765860705060c6438a870d1fba4a5c7df86e91b661ae4600803704ae21ac4a18bf5174609543bf8789042738cc74f416d9f8a0d54061835728ba3b2c1418319001a00440e987150e1a1c6c20f84851fba3efc37486b91802) (ReplayFast.packedGroup 6 0x38d4278894d135210ac1a8864f05be0fcc9fa4155835a26f4212837106e60dd493d925b1f5a14b41f883b51352264471a9387137226b42158155102e52a25abc00506e60dd45ab4b67800a0dcc1ba8b57137a277c2b485570c7e0dbc1b8837306ea4d8492189b1084226a471a89ac96bf00141b9837516be2592485c37106e60dd42348e3509e220e44e6890b2c4223724bcc5690aae18fc4de836f06e625e44ef923892f300141b9837512f22d5e730896492f315a42ab863f06ea0dcc4fa926b06e249541da842524de25e44d88991084212bc4d649798ad2155c31f837313ea0dd493584470a1625e24f8c64f13e127d64de89df8c4e27024bcc36f06e60dd491b9269089a49c2497c4bd01f5220600289bd06324e6444048cd8e1e1baa440c33d068624ba002c9bd12f21a641a7837106ea277c0028ba3136214644408e3f135a0c343e28155137122064bc89df000a26f42128ba31362253432789d3135a13c428c87230d320d3c21582df2bf6218c41e8c57137100164ef89bd12f21c8c4408425101225fc18f8005119a0b9c0f2949b2bf5001644085690aae001431f8979137a189c1b789f5084a30d425e890106e239d24fac02f003a03ec21281450005277e4de897913be26d24f8c2df1a91277e4bf869903da2d5a4e9c9db03720c324bcc0051381220600288810d322702440c005110213fc4e04881800a26f44e08723064a189c361887f0fa24b3c4bf4005800a0dd45728909000a0914212897913692106326888110c120960f2968e800b26c44e987390a12001429c897f03e620923b2c72f0ec920964de872f084a00bc012802b003a24243b084f5063a1d961739544800b00144dc41bb8e5e21843b28824800b274c2848909000a25fa0aac72b06e20dd462b88410c9a193c4f889ac800b26f439589d31362055434e831d03be13ac01780250056007445996f1085a1f3c07187c50ec200140dd49db884257424e9c9b513a326e44d0c419116525e69d1897e92d34084815844d2069253e1b8837306ea42bc1f890a691f722bc20c899e91df20c43d9882d1136253c47d874d015a23ba47dc14b02aa23ecab595b7049a56c447b494f86a623ba49dd03d20ba0a2c832490f866a23ae12f82ae91bf146c28c89d090d70c949cf483986e20dd44a78e3f1385202e730897890130dc41ba864d0c9e243a401d70112fd1efeaec87be8fef111491e47f3887e426a3f3c7350e5227da3a3c86b08b211048f44621839205222afc3c7246110962af848b06de0dc421283d113ea2672212c48d0849157e212855f00d2188229fc1f30a7d1886212855f091e1244b7389a08abf157c249848f11ad157e2458c7088531c1c29d44258abe10a424583dd17ca1092214c48b0852157a212c42511ca127c475455f891615a42ab85650abe188446f84a518e22652310c62113a601a44ca84a32dce276a310c5690aae15942af84a1093a237c03489948a7f1ce429d442d9cae5bc2215c02f004a00ac00e8760885357bc383837106ea109eaa58482884b122c5f284a7137905ee0ef814f02f5108e34b87290d850f761b8837517e50e66a3b9306871f120c1c6c7072a950e2e0e787208713112c230923a870f1974167437da58e3122183c15b061d031e90683b9243d004e1da80128007000c18383b506e2004e1e1925e800b091427892ac800731b41b2836f06e20dcc1ba922f246a48ec88d87e7000610a4002901f194632b4028915a800b0e2c1be8c6c80070e2c636836f22361f9c0fc837524760dcc91a8371245e0c1c0178365018e49242be85b7000a004c0018037203e4a5c49d83890ef620243fa842d070e0f721c4c6050c1a0e22009c36f060e446c06392490afa0e2c63687e706ca0dc49178373246a0dd491d80050b6e00bc009820d001201d43bf901f252e24ec6438c7f0c0a0e268d082ab249500162db857d001e0014215820d190e1dfc1c492e707b9031e1c58c6d06de446c3f3837524760dcc91a8371245e0e341be901f006e031c29f85430a8e08343bf87e1100610b400583f10731031e1b7911b18da0e2c1be901f006e25a43f381f906ea48ec1b9923506e248bc18383650026031c21591a11bfe492c2c0820d0efe4b9c41c838907b90df6015801d06f90e36636896906de446c3f381f906ea48ec1b9923506e248bc1838365071a0e1c1c784250846109c1ee87f518de1dea213c36f06e648d41b2853f0b7e32b464e438b98da0dbc88d87e703f20dd491d8373246a0dc4917830706ca592c84e80bf084e49244b4838b002614fc2a3820d0efe200c650873e871715a46368c3506de109c924951117ca0dd491d8307099a10841ba836f24765b5c20b88b8802707e4310838b070e004c39f880b0efe277a310c1f907ba18843fb87f3071e1e243a389df9b5a10b24b4c36f06e6333491a462180261fdc1ee4427986a0dbc88d964b18da1f9c1b992350ad2155c2be820d0f062144213863f0d664bba213c30718da0dbc1b8922f06e648d41ba923b22361f9cb258c350c420d945f286391276321c3068423084e46844ef89d1055239849028cab12d124ee1b78371245e164492346218ad2155c1b2836f06ea19147528be50c4224ec1c68423190d1f9e1b782790fce427461a8b6705361b8c90247e784f20dbc3f39205051e4702666c07900ea)) (q (ReplayFast.packedGroup 6 0x16aa1bac6590b390dce9d28871123e309a1aec7292b1a0d721b8c239033d0dbe1948b8c86cb08bc18b424588b2110c91e40b188aa114c21f9242805f13d427f84fb1ac500ae1928c0e804b080c10086af062d00760ef81dd1155001627484e30d46144a001c02b016200ac2128003000a009400e84bf00d500ae4e8897f084a000c00284c1097623940f28c07005e00ac9f3968e821f07949ae88e0816302c40178413021d02c647d899c805f02c40938025003a00bc03540b1816210ac00288e7118a12fc20a89f28163267c017c4250006001425d89f3000a1304268802f005610941b9895b13ae239c088897f0e6a37548b484f909da24644fe93c913d500be01788e706e20dd471f89d7021225fc0f280050cba00ac2128025003a01ac09b84670ece4b444f9402f81320012015c005084a00bc001802b097e02c44f98415118902c601784130161043e20b88c0821b19544ed40b1884a000c002802b097e230420b802e805700ac473802f082e225a017c02b005e235c4578005085612fc086402f80d200ac01788e50056043a017c00506de0dc425d83d0805702c40028425048a000c4bf84bb05b60b8401588a512b610644ab402b92fe10940018005097600ac2b2822d076615a4017837106e619740aa8387020a0744126827507fe11b4218846f06ca0c7c4fb88cb081e27321b2c7e703ca10941b8837506c21f2c3e387670f7659348a784ef06ca13c4227912489e30014335837318921e4496387e910865654a61912e86cb07ec1b2836f06e20dcc1ba911521b2446488b92cb00a2312405f80791ffe1e4401a874889df0dbc1b88373297a1dfc96392e718924fa48bf8b75245913465f3800488df22a44b7840f12cd11b639b8da6886300142128003097612d423688a9113a22e446088b527463bfc218889b0f4222f45c8883309d64e9a236c4250006001425d89cb138e10444f9410d821a267219fc7b70f01078638886ea816325fc16d80b103c22294491833f12ae04341ba83731cc225541788005084a3b6c2768831105a20543cd881f18e212d44a88109084211bc23686f90dfa134442e824918921e3c3cb9350867f001421282450976000a122c025024e205a0f0c97f05c209140f088a0848b09144bf82e103c20cfa233c73b09761a4219fc127000a1094012801d081e24f400184bb00d509164bf82e103c224dc002824503a20552122c37306e20ffa0f0c245000902c64bf82e105b6078405880a706e20dcc05680af12420cfc49440b183c2029c1b88373113a2284058833facd21012058c005016224dc122c25f070d078649180ad1149055632e82d2821b105447d4005937a0434277837506e6001473081e1021a119c0f389bd0e5a145c093824502aa1094017836f003a0dc427880fb1012244c19f88691062219c33e862b274a23cc2638e3f11ee041c47744f1800a0554a3a824d0d4a0dd41b98e61021a119c0f389bd084a13c42ab96050afe25543e784ed106621a22abc10d024e09142128569005e155c00e837106ea191407f82732d8230d22bfc467021a200c4de44f183ce1cb432781070f610016002896489df0b9c4bf41e1937a04344bf82e7137a119c39681e10219119e12289b4884f18ac1719496867f0cfc27684fb12250cfe48a84f513c5043e44b841911cd043621383b3048a055400289bd084a00bc012802b06ca0dbc00e837306ea259444789b509de1d8473084ed174226b4405864d116607ac4348831102a203c19f846f1212143405281af021a043c91e902b007202443a2873f11021d4c3ea921706f21c042bf8466867f00144b2815b02aa0cfc4de864d048a26d427784ed0e5a10942b4855706ea2054407886713b62534adb8645126a18ac90d867d0522119a213c245084a109c2618002884f09141b8837306ea38d4203424586e20dd412281550e7213c4257842689e309142788025102f0074035424582aa142440582451352205c0348991081622ca40bc909005e0094015801d0ec203ec071894e848b055427785091212053c40589ad048a237c4de802f004a00ac00e837106e60ffc49389b91166029c1a981dd082e2644034876102125502405d2ab09df00141b9837512ca39844d8442b884a000a1f9c42107bb11bc0d7933a82ab05545af89bd13be05545b389790ad2155c31f83dd07e20ed41f984ef06ea10ac93e44ef800a0dcc1ba84ef17ea202a215cb6702aa15a42ab863f005e0dbc00e8375088e4e1407d836f06ea4e14212814517390fce2b485570c7e00144de8425005e0dbc00e837512160fcc2158447173a4e1407d84bd134a2584b76899488571094017801d06ea49f493d8461217203ec25e89a509fe24021f9c5690aae18fc4de8425005e00741ba862708be113423289a5173a24bc85943dd86e20dd41ee845f089a49621eec37106ea0fca0aacb6712f215a42ab863f06e20dcc1ba815513ea0f740f885390e120ff44d483f107e7496c223926287bb26d40aa89c113ea2e445b389790ad2155c31f89bd06de0dc41b9837509f2498c9c2927d07e203741ee8e3513425b5a1eec3dd084227120aacb5702a90f761b889cd138e20e44e189f111ba2e841ee8993076a0514856415596ce25e40d685690aae18fc4de842506e20dcc1ba89c10a1626c439186270d2e055421089ad1c7e) (q (ReplayFast.packedGroup 6 0x2b9200ec8b1136e007420c89b2803b092c284801c84972414458892512fa092c0ee80ad003a05dc1018201272a0d4c1619309058a1b0c4b889d5029a146c17a874d0f8e0bda361c203261224940ee80ad003a08049ca83530ad600b49cb87c7035a0bd43a6814b029a1d244b542f584061e5a162c203058624944be824b03ba02b41a98519029e0bd4162939685eb2494056820305ea0bdeb78872f070e27e217ac2030a3224941a982c585ea1f3a161c92512fa092c0ee80ad0406080400e939506a60bdc3618519029e0b144b8895913f21a7439782dd0c9e5bc43e78303037a0b0c8a542c5924a07742f78733272e1f1c3cd87bb269221740a7851903ba24940568203040200749ca835312c6252c162914e8d870bdc0bb801d0e5a26bc00e81770e7215ac101855900361a8c16086eb0a7206fc0f981032c8a5b8432242f7849600740bb8739040608049ca802d00360bdc361897112b2279c35185030dd618e4080893f049e039c83446c3882e1b0c396c503135d1b0e39c856b005a14cc29c84bb096206fc4cb936302050bde492897d04960774056801d02ee1ce41a98519029e26dc39993970f9e105c0de96e705ee14cc25d84b118aa235217bc1dd005a008c014801b09d610b4071876085831ce49fc424b84960c744be424b8406080400e939512c5090e9c788d282ef26cc4db8419116105ae4a2880312e500762b582030ab200740b58176834f1a5434b86992c3d05ae12181a7003a249410182010e521b0c0b5889f127224fc0f496f10a3617bc3e787c70f36092c0a582c1061e0b3c3c8892c8497249444f80ad06a6080c12582f58f2e06f20b5c01d0ad6080c2ac816a8487069c00e892506a6080c100898b128227ec46489dd100a02b40f4851b070e257416a81112d1e1f2c3e787b3037a58a40a5830f12e9069e00e820304024c2417a82f70486052c18781a7128225744ba831b1011069e101801d26120bd417b8243034e15ac2ac87290d860d843e3816b05831e6c101820102960c3c4928353113e24ac49f892d269217bc34c82f9107a2174160918685ef080c17b86c31d76398c7738e1d057609f449542f7840625042bf92a084870bd41019309003a24941a9820105ee25044fd88c912ba17bc39981e905aa5a3c3e787c70f62090c41e831b0d2a0c444ba42f785ea080c984801d0ad6156436182f703be4b3c3e787c70f3605ac1254243924a0d4c101820105aa461c8a591710586090c0de424b924a0d4c101889f125624fc05685ef037a092c16182bf230d0bde00e82f50d861ca41019309124a0bdc950889f125624fc47896f10bde15a43e387b119ea24b2361c3290e590bde00e857e85eb00742b582030ab205de498816b8c8e4a8200ec92506a6080c016820100360abc158817702d6262c455898712be02b42f78725004a0c4418787b70ad22614a6086950296251c47e8519003a51344c080fb05ea2c220b5c17704060ac4157892502d60bdc40785ef0e66080c1008fcd061e052c188869505620abc01294c10f6e09e44928353005a006c07d8b090fce0bd4361881703be0cac46489dd015a513240bc92506a6226448680ad03d25132407c917065627ea3d8c7c70f361f3c1a980ad03d22174163c2c703791b0e28d8519139d0bde06e82030ad203cc453897111a22c240f48387128a0b6c083968f0f961d9c097416b82ee080c15882af04020bdc2b480f312ea2344584948502d625b217bc17704060ac431182af01ba0bdc4fd88c912ea247439996f1004a1f3c4f7877509ea05ea17bc2f70f9e1f243ba885f0d8613fc10084f10f6205fa361c8f9122e0094a48891085ef1ca4b7892cf113105de10182af056224941a98177131627ec4648733015a07a417b96f10f9e1b0c48e814d035a105c0de89a3020a01a416688ed020e2572361c177119227ec4c5873304060abc15882f72de21f2c3b381e901ba03cc4768b09070e2574360c10705b604ba17bc98b03d2249405682f106a6080c7e680f311da2c241c3895d020e0b6ca37968f05e60bdc3e78eb5037905de0bb897c82d707c4405819502d609020bbc2030562188c15780dd0e520c7c0bb86c110fe1f44b7883611132079407988948d83080c15780dd0562188c0bb831f0e521a6410086c30d821754120880f113207a40478925063e1ca444c80ad279d203e27580f303162c2440588d9290a26ca405c73b0a7105de18f87290d3208040ef92cf029a1f3c3e4877510be05dc3d886c090130b5442d48058ad6080c2ac8279291d1cb6396856910091f9e101892b12ba0abc07987e6900b0ca419588f09007080c1c347e9807253b23f3c947065623d23dbc20304020c44187870f2b651ec62ea87a1811e09023cbc10505991e463258cf485f7414413f90ea858b0bec16182c525351e3e1a28b8e8ea707a4b474749a6c605923a2c4bb295d1cb64988941063e24b2364c31f2de106e60dc88608d8f19544e9467d8406080419e93948bb71a8c375457f8ad6156432345698406080419d83068acb080c833828b2081155e40282c8804b059c01245178406080419c939489e31b2437986c689df038c0728b4c8267193c08387670f66219c09995b10cfa0374a5144d18d0a1a1c390446fa3224654337918c887f150c2ed443196564f4a215c461089e478a212c5930aee) (ReplayFast.packedGroup 6 0x1a320a8cc8316d9044643e87c510f620541f9402d8caa5742014c63b0c6615b2012c8d7023a120a00dc01b003a00941a189be804b0094499401b803622c2011c1ad0e99006e0128925015a007418c802d004600a400d8933136e0d0419a85ef0e4a24143b4896303ba4edc0a687cf0f8e1f443cd885d035a1a644928353040633d40de815111ed01de7fd90190516401a012c21d022201dc48b81dd02d62564237817711e60fbc00e83190406261c11d823906b61f3c3e387c50f7610f4012824f260e465486f85810ac900964b880250cfa279c4fd8799278d01de0b5811112b2224c237821d02ee007418c8925130e08e419d834703d20d6c4b889fb0f961f1c12786990f661eec18182ff06021bf43298e79041e01da0d3c2a120cd044601680230052006c088876882a30b1c442411182d6252c00e811102ee08742378151124a0c64ac887c70f76069c0da87cb0f6617bc73c946f04720844107801d0632093c44889bf0d3201dc18041b5803a0d1c48241a788de007418c95910f8e1eec3e78775043a07a4178823b02d605dc13c816906921cdc4a5814d003a0c6412783010d2a1b9c275934c82230074088833d12c50446492815102d611bc10e80ad02ee007418c8353034e262c4ae897503d256442b488f10f9e247428c814f037a041c08888ed13ba12e434741a792c605440b5846f043a23cc1f78203040200942b481f7034e052c18b86950e2206d44c2814f11f906d60da8725124a17bc00e831906a615ac01695910f8e20f432a821f139e10644f0843b0f21087e0a7890d082e200447f41f7803a0c64492894712a623d4ac884d528dd069e2b480250e4a0544237821d02ee007418c81f7034e23f40ee8bb683ef24942f7801d063256440fb86ff0f6107de00e83192b221f1c3e781ad03d21c9449285ef015a0d4c0de883d020e044434b89cf11c6196c25c8419296227820a8c243137501de03b81af124a080c0fb824f02a2087c164919521be401c3288581006e4b620b5c46f0486249410e80ad11e60fbc00e831906a6080c984880302d627e44ec89890bde146c0f487332b2251bc3e787c705ea06f417e883d0c964f4c46288e882d70ae400e8319124a200c0b589f9131200942b4867d2b2251bc4f6891b13fe13563e784f7029e1a5c3e284d488df090c101846f070e4e3c47482e1131111be23782d705c2251a237c21d112a01a444c846f082e25ea44cc98705aa256244ac8d305aa233a237c2d511f1090e23782e305b20b94121462982123a9a237c62b08dd15961459193200e3e7ca5a446f82ee10f400e9101047608e48fe90190b7252d43c18851260a47ea21ec203040245b486a828b22f50876101843d118e11bc4519309059e4e3c45b864b112a126c172821d11f511be23788bb118610f4463872b124a17bc00e831905b2193c54788a7003a0c642b4867d1156226446486290ab31a5c27b835c88df10f4463817704060094453846f0ab24e3c45182d9049e465486f82a1028a15922acc43d118e0094453846f0916080c44a88ad05ca228c47d82cf0c96087600e834711560874464446f82ee080c2378895115a0b944519309116e126cb7e446f82ee080c9c788a305b2093c237443d82ee200c451843d004a229c45685590d1d22b61278177003a080c44a82d711f6465486f82a10aca08ec1a381972326232435b918e8ab31564461443d9186240421e855980d222b221ec9011006228c0bb82790ad600b42ac801b112a0b5c48484b5087a03fca6a87b89213008c00d806a920305dc34748fb913205dc13c802d0036225407c80e10aca4222456c4bf1159237685d9295213d15fe27b88dc82ef0074011801b11f615fc37181772dce58dc035457f84f215fa47dc2790ad6156432248bf8e7610041fe81c30a7612ec25883ae915b23ec45f8413115923ee20b8419133523e64518417129123ce47989b691ef192cb0e894a91e722c420889a691e3009433e89ee80b7016c74248ef82ce1abc19a960291cf444c14690e091cb02d40184339867222e41148e910ad9237e05180a1024123760a7933b25fe4c4a46bc4811d16197c13948d5aa520e52468c6a30dd1232e38b87090d1507e60fc8e6e918b03941708493021256bc1ad45af868e068a2d6c04b299514f62d7853d0b5923062cc96f6837306e408640038006296245ec00312ed22e600196709057000c41543a580060e9228ac0030a2922d6001970c8d4f000c35341618006058204ac003012922ce001941a915f000cb8848a980064f92452c0032e5d2286001941c913f000cb1f489d8006589a44dc0031c05225e00194a0911f000c9f74887800650c2440c003267d21c60018886834b000c0d2486180064c8242dc003257d20e60018afe8243000c0904031800600c22b6c0030ad920b62d194b88aaf1f2c3e387b30f76155a40bc02d003603fa121c2030486251a407c3c30f1920260f296ca871707341c546c98e521b22122c4550489201618c8b54844b1cac1124801896a5c223f3c2ad275d088e2c182228f6f15dc267460183da18023cbc0811001030608d80c08f2312c477647278e6a1c9a3b0c3392d850f6e2f983da8e9b0d44a2d474983b6292a396c2e32cbd0876394821c8d871ca4af342f788ba5afa162c31b16ed055e0ab96548587077cb0c424ba6c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e8cadf882e9123332c16d8c68910f3964a5a41818b6e0602442c089010a12a2440cca9082232c243ec46b04e521ee35384e690ef00dc705484d85120a548c6416382c61a360af80308caf1a3432b827290934b5c29e47bb808e04ec0a085290f7602940c183e4908b0b6c1738c6481b7046c06d480386ae045c0ec47f58cba130457c423f847e239c82147bb803614a4023888f01491ec639c85030a6d0c0e27f83028f57189c27f84f08f4f07cc08c967c8f33072c99892b30be6100a3c8c40d14211e3e2b992c28ef7526421c4769804e03fa3a6c18303b104762429353023a03fa390c7210e9a42e422f909a8e9b111c22490a48e435a448614719894e4f82043c08703b1016e32d84b50d210146028805a8e27014446044d180a21342385c05116351bfe0288b2084ab014412a468180a22da230bc051168d150602885408c0b0144422459f80a237a22c6c0510d0115e602896928a9f0144734452980a258aa292c0510c2d148e0289718875301441d4452180a25cb228fc0511df112a602892fa88d70144a03443d80a251fa06bc05101ad0fb6028888687cf0144a0443e580a24bda1d5c05111010db602892e086d3014439041d980a20762181c7232bc90bd607184a72d2d0b0e0ef831d1db24e8211bc1df064e5c4c16141d595f6123457b41cf80a2016c1d641778e7612c44244097806e00d4820405183aa025c0ea8051039e147c29181771b06563c6db957f028a131433583b310ee1634b598d8882ef07540bb859f0a3e1484627854e83fb17f498f41d580a200f40ea94fd10ed07563eb92d70faa1f840ea81fd00a2148429288770b1a15d42d485fd1c9e0fb4abc8e31163a38ac5468e3d2a7e38620fec1fd00a1075602881d503fb0f0c43b41d5839e4fa402840bf894230a2028c0bf008a4eac0ea80bf0e16014438c877d0d1221dc28f852503fa17f47f4866f151107f60ea80bf0e16014438c877d0d1221dc1d5851f0a4a35343378f7d1b1a3e541f38a8108d63eca0eac0bf0efa21dc2c683ab00a2148429295ad1f923db47cd8fc306d218142fe8d8d1f0a568c1f28ea30b62075205fc0bf046e014417a81fd1b410bd60bb859f011e1e9c06e8df483fb1bfc0dac239056d02fe05f8f4d151a3cec0fe8f4107e210f40288f63036a3d742bc82f50a4a21dc1de830285eb16dc1f88525076621dc2c685fd13921dec46a87f500120f620fec0bf1e9a2a3421e80511ec606d4ad1957b1d2e3d742dc88770b1a07560fe81d4846f21dc0288f63265a073c028870b0e321a2c61140bf8a520146389823700a2368498a8f4102ee167c2928877017e3d34abb8a8d1eba3cec17a83bd1ecd0c0e2fe8cf685eb01a411b40bf90ee1c4c385851f0a461c6424583030d2202fa11bc71300a2368498a8f4102ee167c28f8523046e3d34abb9371151a13147ae866b1e7621dc1f683b30ae216342d592e3163908de28f85231d0e08dc0bb859f0a3e148431c850a846f122c0e7870b0e3212a43488c2280a301443898f4d0a3e148c43b8303046e3a1c05fc06919f5014638980bf012e00d402840bf80ea01cc17a4051ab161c4c7a380bf151a3cec1f680511dde21dc0fd836d0e7e1dfc3db8e248e2705dc69f859e8dff05dc2cf851f0a42313a37bc78125ae54ea294c5290dee3d8c70484412aea3eca37bc52908b2110c7de8de68cfb2c1c329c48d09422c0a328c55d0c8910f61b383691e750c0e1d983c506050fce066846e83ab213498241cf87e6075478881cf1d6e09e40bb859f1c320a846ee8097019a4a5c6cc41d587e6073c75b827902ee167c0ea85230e32149430a887705a61e4c1398021087a386437194a70aa216241d88eef1de618a61dc8cf2839f0fcc0e782831c31073e0e783f3051238620e7c3f30c52073c6ee42c9802a513a0e7c09702ee167c99e824d059208e40e7462987e63ba22b5c2d5140915a650282d5140d1596066827908dd135602180691d9d0fce1f9843d02ee167c26a86e32b1609e42a7829504fe38dc70a86150c8e16246a044d589aa395414c8dd089ab0a5414b8e0888df010c08043f38e320754169846f07e605dc2cf80dd04f2025c26a82971b96585c77144d581ba025c0bb859f1b12585c70a446f82ee167c3c9933d0f56385413d8e1e887b10f42378ddd051e3782237c29505363ba221ece191ba20a4470f43f3850209f472a437d86fa1dfa1b2c2d718950d6e02180f8868b0d941a443039e16148c29295711e750b2604b82c8860311ac34942f59e82568c74b42c9847236220a8c15116fd08de38587190d21087e01d8e7e83ef079431441cf9b960a2c6ca41c789f22a5a0bbc17709d6071c0e78303033e1c4c385821f0dd61bb40d0823726b635149d88523282e07dc290830105ea1eac164430382ee0d1c10f43018a3e29e428f852505ff34642088d3283ef13ac0e7821f02ee1e3c0fb42fd85b63182121c6f719822bcc1728c0483ef13ac0e381cf048607da17ac4ed1839087e28f8521043b087410f8d2a859338dc2238e24858f12342508b0e848713ac389870b0a3e148c1a286ed0dd655d47ee86391d0e4dc47a684471f35087e2798d36843b13e42768d30842333c458841778a4205dc107c4fb09da2e120fbc345033d06d630286071e8e565c76141778a3e3e9c5c3416b8e2e1c242fa85f30052) (ReplayFast.packedGroup 6 0x354068896104e117262e483ea94232c54692849b1a7128361c186df15bd280654c83488b9b1cdc34545c98b92173217fca0105fd281656f84e094034cbc53d840f1a350ed61da90aa93ff37b421249fd818613824fdc2e72c151b4e1d586d300391e465098791141902fe24980be8b970ffc1fe81c303a2172a4fcca0b162a106458949f7984228d420c8c1e93eb1544a9243b793ea47141db91ce91ef17a447b49f5877e0f148dd49dd807e27724f9c73711ed27c639b86ea93df100c2f2493d86ae24f244ac8b311291a262f4868893db141c0d149eb868623c244bc65d112d279e26b96e893c7278c5948b3493c7124c54549e1a48e42f4232928a93bf13ec27c8b7e92cb00e44b249dd806e00ec7f942ff85fe29e24ecc9d929c9276ea73879529c927663ca959e93af111c93d41a98aee06a24eac32b18f5274e21c82ae926721649f497211266414a344c7370d1117fe2ff86b493a3080406c94f9044e00c24e7c1c50335273692293e92271272e44d840293931c3c388859c938f0b3c330863e938b2e2469d832b197d20d62b188349387282c53e849b14e92706b298035200526fe14e93e8937b07040cd42f583b60bd20fec57103f9109e2488426822313cc088459f80f6167a04ac01d012926ce0f289b293770ed403c491988ba246209ac2e5026920b62be8e8c8d531cac41642678d52099a4c0c61d130126e608d93d4936f135c2a983eb004e155421d49b580ce018400d8030885b0774216459f803e167a4d9c4912e0926c60af93468ecb129c3b248a18406228244bd601112d087e2c9821e935f3a1c00649ad9982189c66149a785360a74844494f88a6253a48bc5d11192000a42cc9a7122e21624d4c1ef27021d0a4d3d2452496118c84e49a5934a41ec22291be929f11644a749a58882116c83f4653893a194a498c44b1262490a4d1d36b09d1268616682d30406244a454d6011151267e1708b0a9213242416a9630933b34d460f82e3197923f647e91b486cb0d944ce8acb05aa2b824cec2db05c22fba4cdd4d105aa0b8456b42fd85fa2c4a474c34311d1265e06a81d884cf099c188499581da0522396c64d0e59264e4c9899518120c8464049959cb60c9c5fe499396e2396c5b2499182be0c3a468c265061d21ce37788d10a1900ae0158bf6858b0b1443947ffa9ca1ffc95e498b824212124c4c31d1919079e0f38af2925f4e14497939d0e41261e5a58c030656305a4c2c65b15f1212e42583688a630ca42984689915e1a24365836893030c24138497f8e221bb238cc1db0e3125f607780f7006125ee084943292f31194228920281eb03d40768030928b1c4c4a2436b86d6321a4bbc01d0342068c02188b292eb0724046885a8a8322cc2a0497388720dca4b8c31502be21f4188496f8b0a18fa176c2ed025125b6592868a92d70f341ba48c982c2388a2afc3e51191083e1078d2b09ea2e1a1d8c01f0761004e2af8013198a48ba2afc3c10776157a47dc8c311f6259e01f8ffa92cb00f47f5496387824c0a331c6630b390e8633183a092c30d540ec40db84c2036a4afc4ed173116f601f85bc92bb0db4af945bf84f2190a1f8c5510aba18fa03cc5bf00f20fc4a9a8b1c92b720e4018836d0291256660f8dd51809255e33384c692ab1434468851292a7254c5858ad705ba2bc2092c65b0249254ea9782db05ce316a16fd2b505be5a3457942df85be3a024a8c04b2de9248e18b86a91245253e48b90c28d1322bc344494d918250da4a5c6af295925267d595c7225120be00f882e8a4b14949b1433386664bd24a3d02d0ce240c24a2c051075d250601380b6927f148c32285510cd11fc632787f0927b244c1b4428da202437c1469040927315749b1490da1fe24348434937a1e60fc487a493586da0fb2012c78b004924ce2308465228124c62308720925f1c84232938486cb30241b28afa8b87170c354856c9097212c331856c914f229c66d492d9ce20f0c15e492b9462280c16d8a2e92530f1c88f4927924e44541df911e924f0f141db9128924b132cb9384c487430e842ce41d583aa12842498cce838f13b40e349238d5a15b204fd49d013d248606b9362908b4044337901485bf211416f8c42923f247c23084632391247e8e1846523ed247622f9082923711743389282923311942319244922f116c22e84572499245638983ac92271994330856c89cf1a9c0b084e68b9b17341b44911a59a1a3a486c2892325242e89d911b0772449a417c02702491b76415882e826b129c07281348da71b4c36e83689213310416c8cb2920b020c05b48f391e624149158673243d24163388677244524060f7819a91ff2ec416d8abe91fb0f0c8d748fb8072230a47cc8f924120efc8ff48f9876e0f149074545ad9a151247bc8af0d1523d609e814303b123ce8dc91b50cde46c2478c8e90e1e11b2476c65d0d1523a631c88e78e6e1ba2471c1cb0386067a46bc70f0e0a1a2a46ac19103120762469c4c10cd1233e1328030919304940ec48c7a3720a8483c48c58b22230e2ba9418918304fc0a381d891770a6488948b791660762458c0cd006122b64568a0301ce2802456c0e301ca2862373c8610dcd22ae1aa82650a5200c23a1c8390e85229e16c8c4a91470b74611489982c2139244ac08d0061224e14a8299227d20bea7c82b28f47)) (q (ReplayFast.packedGroup 6 0x13f69b595850aba21ea24cc02b0c361c8224bc1cb0386066a162c76901fe216c06682d0842712ac24c8a0e82a3054424b89d505e20c940a8402b8056084c27e82c4881b103420c8a56805713f40158212957f5b945738abf2cad2c7e2088cc68f231e4458f8411166933fe6ea8cf9acca2952666d3011999239605988e499ef30145b7832118f92d8618d8b60943739f466d499393ee264c5a98419143629520f0c70903c133c6653832716f13376384859c919b1c1c4664cdba53a33aa662ccc526cd335e9d4957899ab128c2478d588cc70e8c3314c15996e1212609cc15146610646094cd3a262113489f4c2b831e061c0ec4c0f994e0ca46774ad1981e30ac4d98ad08ed3005c3b44cb5aaf2556c9328a8298f331e41928c3c8373325c6938d2f03723192617c18701ee0764090c08d024124ce18f835c911b11642208fae900b03f4058888d19a220144994b9b8922129c5644a7194e2343420c8d1093af1874a4444358d4610d24c4c16f206513e611185810aee49421d0d11319e6482a188c71107410916188830f0e0a06fc29b40b18162091224bc989196902c605884f908be125a27cc0b113ae492a276c4ed09f230ba5cbc119090a1c1c6694b2da5ea3a1a30dd56d2cda186a122cb97048a4934220927c95df307c27d8b4c8c370c44187861b2af908d611a909095c32b845968aef03722c9a271c15d09c52e565cd84f31729334e387871710953346b36956d1115333e41a85112ada09c2666d0d12b2a44aa665d2e9189133166628ccd1995331614d8cc4999b0a2467991969997410c679908a998b0a0c679906a996f1c3c38b871b10952b2e00883c100191c2e2e28e22892f112491d40bf93c6125c05f84191595084665e96c5170d0646579821126f106260c881890e1531be63785de98eb09ec1478e1298135a2c9cd90b5089a42825fac197270525160e581d712892fbe3398677206d2dc64538c2318120b745f743e787ce2fd45b841cf80a207640e780b30061229e45382d505c631d2656cc53194e0b746764cab92264f4a5f4cca714c633b46728427182124264848be8810f020c0434be997d2308a654c01127d21ea25f4cbe905ba300a5b8c3e716e1328e066854e94ff196cab745698ad224aa53bc4c92932254a1d8c3db07611b1e53f8a4f148229d43638a76983b2fac5fd8c1b183a1b1c6124ca1a00a4fa48134c9d894a128c58b4c9983e2132429d4c8d94fa29541738a0a990f0a6c841499ba9a2266c57882d71881320e70b82831d6531fe2008b21016a0eba633ccc318ce0b6c58c42fd85fa32f2217c729085d267e3ca850a930f31fcb19899f1845247e1968986923b247c83d891d2111320653782e7141131feb2d8cb298e302141f54c6fa62e0de24bac1d112e931b604281d898d347dc84182a121f5315e62b8b3798d22cdc57d4c6985ca0b8466d479da91255b43ce4c5b997a5a8469a4c57984630241738aca966f0b8c59b443f86f210fc4614c5590c619e2628c7cd23cd313e87990d5219201e487a4c4ba3864fa487d4adda1de4fa48d744a185aa2b7224fd6950942127c58b48cfad8e233c188486d84ee53e44364c35814602844544c298a520292613c7472e15305e2be95470419301e871828122452ff6114967697ef4624878828b23912fd6114856c97e70ac4a8e82b697cf00541d747ff863a06ea292c22f0ffd0016286852500092f96611849f094e2b2a5dbd1c119e643e25d1d1af19e643ba5d0d1db0cde477a5cec2ad269d2e6658a8b91941610445864b05960a2d1a5c7d0fd27d247125c2d0f927d247025afcb5f20f611748e44b7f8bfa14f25bbc91305a52dd695c878e96e34fec2b6466986d21c4c3344b69802a351a5b3c6d706d12d962ba857b23f12d7e22c845b21111dee3bd94f896af24bc13b4845908a40625aac1c126fd2c16582910b052644fa463c8c721dd2d1e87c91b1053a47c2594c92f04e92c8644d83fc92bf00bc27c895e86470c8c6614b0b86360ca464c432d961632d41968b6c9433054c9f48e0f1c4e01e4716493b87863caa3fbc7f7213923a649d8a1905120a848b748dd8c72314447447f7a2360a248d047f3a52a1fdc22b87f28fef4a543fb88dc940352cc500494f929e216258dcc9919860c745c64b0b86520c9c5bf494b929608bc3ca4b09adaa0f049534a6d94da5bbc60b4b07a44217f490f4b03992a32fc18f8d3a95ff5abcb554af7888611748244adf95be49fc22290c495bf110c22e90b495af29542088cb6957f1cc4573841914392a5e01b8ca4951f325c9eb8d2e951b32e4579849b19812a2e898904b08a244fa544d1310c1a43924ddc9bb27d247fc900915500f245f24ddd10521ae440c86589bb220d2a0668e8d1509362c3253cc0e701ca2aaa1b7c36f180a2d341958c248d13179c3444a59a246446c2219118847f201411f436f86de330c1968b6e86df0c9c1b742c7858e348c2498b12949742748ad821f248d28de821845b220528c639e86fe937b07244de4a2f82c213a21a5c79108320d2a4cbc29b1b511e7e3cf84c69263048424283cd091124be0688996924f4bd41e68e3e87430e844304721925e1c8423189309217249c48547e58e761f9250cd50121b90ede1db91cc9427421487e82892321125e51c8a03092e28da128cf570ac609424b0cb730c2a) (q (ReplayFast.packedGroup 6 0x457c33b8a9684d74fa4102913e84c7092c1358cf304c60a7e01c8ab30f1909ae13582070efe1e0496392d7053e312491883118ce21e3a14fd15d22ae19c4acd426ba23e433488a867116ea3122131c44d2001092e1258ca119e633343c6424ba246457c919837d040d078611f82b104d603541199415047a170c7ee80f70036092c14f826305fe4f241ac80ef01ee23940468031073e101438f81e1031e30bc188429f91722fcc332897505a5092e06a826b047e0ac41199415047a17a42f385c31fba03bc00d824b04c6186430f8ae52af20a7c95b96850623131c74382df2e150a7e11f82b1003603542e180ef04d6179c2f48233282a092c131861f15ca159c00f80f72af2239430c80dd09d6063c36d829f06221c7c2408540862311ac18889ae853f122c16f8cff28e6590c65e86b51625092e5f98c692932092cabc426b81aa08f414f92b1046608fc2e180ef01ee006c13594f7011a0184018426b81aa08f414f92b10466170c11f80ef04d602344da426b8aa608f406a829f256208cc41a823f0b8603dc00d92b304d655b45f9946707ab139c44f426b856220d47ee83592af20f545f9826b01610f5612f96770e1e1c4420183d507363a1c16f8208853f08f41198835047e548c2e180d50036061c285956d17e60a7c41a89f529ee28c4353866713450a7e41a850b2ada2fcca9182b10e7a03bc07b801b09a60a7c61544d38596134c42d45c3856e08fe034823e853f239417f423f847a170c121829f047e20d406a88c724ca26444c98fdd26ee309c3a384af1839264e11f8835053e26447c685c304860ecc9848fdd15a222ea4c8c0d504660a7c18380cd0ed226d2463c9f70b8708fc41a829f25423e344fa801b01aa08cca4485c30b0e090c1d987ad1177440467991c8853f035411e8497052608fc41a829f03e20f5c9c094950ace10ec12187b90b0e59e42008a56900b3094602831f17f50a7e4fb8293853e201414988bb20850a4e149829120a50a7e46389a722020a7c820406580ca017c018479f8e0e32da11fc06901aa14244fb92a1047e1e7c5828233282a222c596947c8f3f08fc06a850913ee4a8417f8233282a222ca3e8ae504d7131c1cd879e847f035428489f705fe51cc11f8509160a08f424b89bd27724e4211fc0d50a1227dc95082ff003608f42f485e7034627b44de86db098e59b465b968481ab298411f8b9b01aa2d1c1b788c681ab03545308b9b05fe4a8400d8991047e179c2f48c6904d6264a634c9130ada226c5fcc39d0b392e6e11f806901f9264e5a38993118d2d1e06a8a61047e51cc1718cf91339298606a823f13ed29462e18314850f46c48f882872319264611f80d500d22b0407e823313ee231c4c9956d0a1a083c6344805852a0a3c14b90968bef526426345eb87360bfa273c3e105fd136e4fa94f709cd134e169897509b60f8464f836881ab298406a423f80d2294206acb9b056e01a42fb83b3003608fc06a8233047a019c6688804848b0b3c16687072d0d035611f8b9b056e01a42fb883500362b040338233048a09cc3c58271004e03549fd83150bd61c3c1048931040908fe5cd82b700d217dc00d823f046608f40339499132225cc2c384d319c20f2cb3c897507fa0b4c383853b037e4fec0158a570486231a4c8cb4728c626d21c6c2cf071a0b3211fcb9b056e17dc1198ccf047e2d1c61189b511e626440154245a54208cc611824517f12e6e03480672b9a2e6a668c4d30a6625d4a094b9b80d217dc26a835b019608cc1878b9a97432e848eb4b47a54236e45a34bf9805623ca5cdd2a1168f00ac4798c228bef2b9c52885f695cf1ce49c345f78e7217dc53086ba954b47c48d8829f210117de2f385e914c208cc11e82430bee4a846688b471ada1d1a2fbcc230e72006c07e8aa5196e1ce4299853b0da207040e285f706d12a965cd8aa5202246c40b7908094c312f452884bd01fa08cc1e78a6115ce08fc66887b895cf298425e84af17f1298625e824294a30adc02195cc890329842404a1d8976236a38ecae7082e1c7450e8a51063a28925fccc2318362b1c4d98c0495af0ff41ff870917f1290e56b8cbe82672e44b3d8ad7136604cc2088d1482671cacb4789b30f9604cc5214af795ee44dc2229052957f075c38f8400928b070c4a24731957e2b9c209873082b30e742fa83fc811b05640464c15a9125852188c31103a653ec60a4d0988020ffc2fa83ae947328e46094a0f8976283c2004d079a3a29f42088d38986307cc4974b4f913610025a4cdf116390e3e1c78480946328c42f54aa5969e2a944d98b48928313d469848f9a1764a1c228927489fb56140ae84fc838f071c4a04573803620d4a7b8b2105fd031e47c80c724090f960c6818507c90ed61e183b489f30064ab4422389f2088c8918573223d28ee4728402947328e451d8415186128e620b8413147134161aa826e9a072a0cb22898a881b103452e4d01844e09944da46d386ea1b4a663c58d03351456472851507fd300e0e1853a834306840d14ad19846576c5684bf9838614e259accf319a52a76a7285ca881b103452d4a9388020bfa4a0ca9d09e62a4a2a0c0f70a810c46188884a8a3f222428f89410201295e60c8c21082228d2507c1c3293d068607f80cb034127566158b6890f7028405180308c372fe4601831d1695) (ReplayFast.packedGroup 6 0x1c2438b84af2acd25961f78964936705ac20149658bca45da369d601059e18542b644a193ba25921ccc399259d07b62508ac883cf1b4c0f681e6936332f458982e1183d26be16d82e117d5269e95d91c323c611048f5497f8e1225fa4d2c5052955048e1fe840303a2048a4d1d36326d6034c0a4499f854e4b224caccfb093a33524c9c06b19fa58ec264800c924333ac531841119c502de02980b68703264c8b0925e86a30d441a68c40825704ac1c045998b324c7223bc4771241264e2c8859722c92646447814892ef51d44cf49758e121c44374423f847e334c52c495f82262652110c9a50441064e2be8192929f44ec2fe913c927f1a9448dc7390dd1191e3478af90c8d186e48f93690c3508fe11f8a5891231c4c1d7461b8c3622441938b6090e309944d846ff84f20d22365c6870d0a1bfc43881330bea1b2c268485b8dbe216a473c6a511cd23fe6788c108cff168c33f48f788720aca463d5f1287e226a45ec58906fd22d600e8a508f3f1e7c13948b1a38610ac84148a3a932026426146518aa2194244ac2e926712246b288b6c90fb1c34a1c486d85aa0b8c63b482f91462fc23cfd6110d550c5e0e48349062e080411388388dab1d9c9e646d38c021b4c0f18a5a86472c2c19146d38c02079c57d40b9836e02e2012ce8b004910362068cc908322c7a355cd0510f903e60c280f88d4f0cec6a2468d9cbe2a9a344cadb15e9170e22591be8ae7472414591888acf08ec04644e98cee3aba273c4412091136e3838cdc893307a49c680b888eb0c3c6dc868c889b0da42ce86a6886711c42a64383879a272a090d10d233a09f48d9408d8242161c046837d87961fb2090c38302420df4046823d04660ecc00d84330dbe179c36a8635117201a4033844d05be2edc24f820516aa14e2219c1212a260df21c1c37d0242281436a8a0d011a0ecc0348243176e14cc24f412186fa023411e82330036534c4f293570d1201840338383119e18cc033806900c227942c289f529ee04843568a0f1c0908d62bb8e5d0b55048600d94f7093227d413c83b3024208d426d820f139a0b1c32d886d1a060aba090c01b26ae10cc090847505fd12664ba81548867142c28994472582170c4e94383811a2794a69801b0d1227f41bec08d0d1e0352046c3cf011908d60d192b101de2252099d51309c21a1c34286fe811b08d42c286230706122c11e82330766006c046806100d2019c1be8279086612642f386cb0c6a15b4467844d05be312c56e93652db204cc0ba8b5b16de193c72f8c3e8267122c541964501f6032c272820f0ace12bc0ac8132889b161422686350b0a52640608c692a66335a24cc4332a2608d2219c37d079a08d42c284bb0c7215ca1bec069011a08d41c183b301fa10cc2c2823d0c8a184c3078615059e2b041be8175198a2d32219c235079a006c25d89fd0bce22f424c837486fb312c8d98c8721f5023611a8585070608f4119801b03464adc9588061079a01a44bb81f109d2131c21980ef136a02342e2879f09ce0df2219cebd08661912274c23d070608d4030897703e207141e686870d0a1bfc274863909c113b62768c3309e630b2274c6ff0b0a006c4fe88bd0da612662fa82fe87ab43ec67991c2846b0f3c1ea838301aa235c4f884c1097608cc03395cd01fa126411a80fd05262bba24cc0fd09310f5611e80d511ae0e0c25a83d5056210e454c81a301de4ac44658233079a26d4201957901190f5606a83830976235c4f88233291220d44484383847a006c41784b509760f5434386850dbe1614a7b83830a26142c4fa9447106a1aac37f95e10b860714a4a43d5803620bc42d88d7097612d41198c150a16144ca2383d509d210e415888aba54227da1eac01b10b620d444882b717e603dc32e83d4912327dc1498f8d2541216e2f386db11ed20bea8a80d4880b101444847f3a8fa0a4a3cec48b129d1e3e2f2879c8e8f31d4641473d89161fca390c2e71365198e2fa86628d5b1cec53f45ff8d5a2ff22edc2031161170e35389a28b2b1c1c49f40038402000a2a0c4631235145e10188aa8673145c19c43a58b0a0e92296c01d116913f64af8b9489a713f42aa936a8903564c950446b852650ec950444d92ea2dda202c2e718890e7e47f8bba86fb131c1ac8488824307240e8812082eb09ac0ba81731fdd0c4623987b884d741e48d981712015098e066943b13ae09ba125c52d0e4108fe22c96ba8447048c417856683c31ce428185da82471c2c636856681ab08fc06a966b01aa0784284823f01aa0adc0f0823d04663f7413c83b3106a048c1118bf329121c14b3083cd05be313c9f4914d22e646f403c91ba844708f4091823f01aa0adc0f0926506b208cc7ee80ef01ee03740f8801b12ea098c111824a84c7504c29d424b803609e4158825f057205a41d9848b136a0f34036808d137623941258b8f14862c0c2ff8b908497098c64684111605048e11f88352a46035415b81e124ca0d647ee80ef01ee07c40b4801b29ee32d42e292b30ace0fbc472806d003e07640918bf30a824abc2579660824715bc13c83b30572048c135824b079a309a125c24b062243c48a6859523750c469f4844d21ed09ae1d98263079a09ac1be8a59040e1e0496b839f0622491c221923e873f456c221915886fb081459a426b84d6492c891902724a2)))) (q (q (ReplayFast.packedGroup 6 0x2762c987eb0fc21d3c3c488430432083416c842481370b4404681d70136471c8fc809d02da063c3ef8fe321fd02760eb808d05a2026c8e39017007202743ef818f8f12171c87f409d85a202340eb809b238e2d94aaa91f881370b4404d809d03ae40348e285710d66063c3c188510bfa17820c7c1d71c9243c204ec2d103ae026c8e28347235e063c2fe8c21197e0c6c5308c9481370b440d2808d16ca026c04e816d0916142435985fd1a6632fc58a843f0e6a00f435a416d81460b440eb83b327fa5a6a04ec09b01460b440468b65031e0d1c28491b5013a421473e862f0fbe1e244cb90fc813b0654a6591f3088e479204dc2d1011a2d940d2816d068e1424359816908fa405401c828723b627b48bc8e0d12fe068c8f984890faa1f7c3ed87d90fc21d5c4138851013a026c2f185e10012150c20b94e723e61acc0b484cd15ca1fe428094db081e0e548e7448980723c0c1bc84470766479426594c10d46134223ec08d068e0904168808d16ca1acc0b484890bc6215c3c4847d050e171c7fd447d834a05b4168808d16ca0d1c35986111c1a1744045897f2562068c23e8ae507d51226168808d16ca06940b6818f068e1acc2d885b709121844706897f2562068c3b485f708fa2b92308d00f078617f4569878c8bef0fac8ec44898b6e16c40d2816d05a2063c046834709d625fc95881a30ed211f457283eb088e475223ec41f0c2611f4a6d89ee88fb4f24a6091d4834b05b4168818f011a075c1a3848923de47042bd81a50bee404423e81a3282e269a2fbc1d705a212248e0808d23de15ec8f6823121f245dc01f85eb8b7226ea0d2c209068e00744c281a5130a075c8e091ef0af608241a3901108fa504495b86830909069605180a1284619140d2861313151226284848915f2196c16344898a12127a0b6c08d068e14244cc85cd093e0d1c04686ef05a2075c0b691ef2d4a47c40eb91c108fa40440ca932688fb1acc0b4828723ae38344e99176850f01d4999940f27fd05b61438509068e02344cc85cd098e132c0b6870d0dde063c2f5847d09121e2c455447d803a07240e081d111be331a143c509068e02344cc85cd0996131c98585eb08f905b62848347011a4c2c4cc85cd0bee1844374869f0d4a0b440c78877050e132c26385eb02d90a1e1438f8d1549184624586111d0d21de2848347011a26642e6818f17ca0b4437784eb12b11f363b493808bef02340c783470dd2142435287f313ed0b46168818f10ca14242e5c3650a9626bc20c8a0a870730d495b82d285a3142416885f7068e1cdc32e868b07061b3432e8c35256e05521c1c737011a063c1a386ed0cba0d5c61a8155039207040e88cc685a32bf4121818f868e0234168818f055e075cb1e89eb003a142450d82df04c226d40508241137a08ac5bb42d185a2141c0c78347055e59b404681d7130627ac13c85090706132c1d985af040e1e1c3ee85cb210e3f9c83d45cb84f2075c4c18507068e0abcb3683b30b5e081c3c387dd0076172c8df934523cd172e0eb8507068e0abcb3685af00762d1422787cd079a53248dd45afa08243c422790f687070b44283818f068e0abcb3681d704410b460c7808d13d6075c1a385092e52238c31a863d05a2172c1c1849f0b5d0e0e00e838305fd172e26594610b5f42048e0846123d50b460c783470b5e028c00e80a1011a504444f89eb05bd063e0468347003a03bc0c7887d05a202840c5818307d90b46046818f2e520aaca3a8347282227ac13c85090d664adc12082d129ca127c16f88770996172c263418f81ee2a4c2b196cf031e061c0ca80ef011a27ac0eb83470a122a9c26584c7003a2a5c1f6871b12612a9e00e8aa707a2015c54b8030954f5184006801d07da2a5e11582409527063c0c380ef011a27ac1a3801d0a122a5c5499461001a50dc1f64a93832a02341a38aa7068e02340ca8509003a075c07b80ef152e0f4402b803115660bfc9de8a929567020c1204a97811a2a5c0ca8347154f38341204a97811a27ac28484c709960d1c00e80f701de0bfc47293bc95270d1c00e80f701de23940c78187011a27ac0eb85091d0e00342af963d2c9e31a253fc567143528c627c943492eb5b7c0d141d7848e075c4ba858914612986118941492eb25d40eb8589068e00740d1849725ca090400b8e0d14fe1624200889b2c721854a3a4975a762075a43bd1ef21f2475c43b901083af0d1c3778a97276a154c0c3818f1526090400e897503ae020c3249475019a0fb24bac34712ea1bbc5498a6104812a5e1a389751526090424b86ef14c338345304a93868e4c2c5188553261a4fac4ba8a7f07960ff253fc50905fd29862848a928b970bfc1cd85ca94b333e465e4a5781d64f2a300c60106c529462848a1a811b0d1c284808d143526663838998939f07344e74a3181464b92506c37b0de215445f34a0594aa105c65f46e78ab6154ca1186e688ef11dc0ec49f1806e362c72449d393a61fa24f6d4ed13a7503c74645bb8b7619dc3399144939b4d8c05844e7939a116c27349cda232111482249bb8bfa0f0c63747ed8fda0dea1c9c9bb0725220625d8467166622ba41fc14f2695208659495d504e9204e4408a52824b14840924697892642021c9c4af07360e4c60184028367193434b84212952204c40a8821107e06cc99d49bb8736) (ReplayFast.packedGroup 6 0x3022340cb8b1a7a33041cc8c968ceb168c65f8d3b18c61fc45c4466d994e314c6778b790fe233b2301c2f711f113de1e695710966101a0c9d053032642943368cf2832750b40c98ff7218a0f2c8568567218e08c4a9c9064892b180ca1092e48327011437890c5048e431c82983cb26fa42b20c0c075296a06042db89f109ee064a1c8c5910fc64b5c3fd83910b4a125420d466d87864312309c5770bfa4bac37d461188720aec00045f784fa00022f1ce731ba6014c02a88d48a9b072c9598d0888e329f45058a5526ea29d20a1c4e70a9a011c0ca814308e1139e11c808f0bc637bc273835506ae17dc0a287f30562531cb7f45f78bee1c340e28611032a14e2308c5e30472023c6f784e7056203f22fbc23909ce17dc0ca870d047a25522fbc08f0bc637bc273835506ae011ca6382390fe60ac46118e6b028a532c5608ef71e1a112478045e389ce531c38681c50bc6214c29d45e389ce1c3429681d3079e24920e9c1d30e36003474394610796121a296c0692859142e0a287f32dfd139e273850b028a14b22d4d2dd1fb114b638681c50a76286a285c4e70a160654023851d89f203ea285c4e7038a1c3429c8a1a89cf4ec404783b3002233cc3d444cf83de5b72136c4e7152902de0f7826d016e133c0a4450789ce0a5413e906b088241ba267c1ef00360cec5989381014620e2266ccef194e0ca46084479a65601d4a77426d81d6056c1aa81ef04da0c3c254807b06764ac2187c01b07d909b605b815b032e02649ab83130f261a3a131c15b04c60c3a05bc15b06aa006c25f84b9016e03ac07980f111ea2394136819712ee1e3c21c8e610a161cdc04c879e84db006c05b80eb02b60d5447a80f111ca03cc0f7833b26b2026423c826d0e225844a1d831288f31c14118831484db0cec3558231060d02de0f7801b06762cc49c080a310721a0405b801b03de0cec9c08b31014620e434084b902b6067c25f897708721304472826d099e133423c850a899b056c39b85070d4a5c5c26644cf8e121c442fa83f9258a229429644cd928a0ff207cc0cb01f105860b0843a85070a0c9f4444784f2030a207c5fd21f90e5680891ed23de475c8e085750b6e00e44dd434f806e27fa18ec2b70526308a18dd0d521fe54e487942bd93060af44868a1311d212842f541038e2225ac9ab4005899a040c18e800515e65b6418d8069194d0c6e20b8a5484231334081831d14aa159cb6c8417194d040e0818c892db200145758a4f072a2c6c20c8ae70421040eb6c8417149d001600281030ace0c165028ca682071334071844726ca129c17380052db2043c1ca8b1b0bce17a418c801d020a041c5bb9556800b111c9b2840f099a076c1828623094e038c17a9557000a0c741739393191e4c246a296d9210e17f4b444005adb231f418d8305099a111c9b28623072a2c6c20782f52aae5564071863d024e0c64a4c80c1197254cc08184eb0dae20341a784211a8a57cc65d82cf059a090416087170cca07242928004820725fca088102869f4d9465c864d2db2133407184a703b6049c1ca8b1b063220342108cbb0582084426388790bfa42fa081d49919720b4c0e48bb90bde0d3c65d86a316ce040a1a7c34f09ea1462207c72b2db10c1618c8127099a0c6c15b82b1019a093428e8c7d14aa0534b6c84cf177257cc2078304899f0c641ca8b1b0d2a246c267451d86360c6415b80dd088e4d94266831d0e5e0b9c28e84ab89561ad228ecc890b520c641ca8b1b0dde13ac223936518fa0b9c266831b149e0adc15896d9019a09343a987cb0f9e1ecc3e295b10832555c649964f03c2246c21d8c910d2a20fc253851d095e323a2d4c5671911111e223839516360c6c18c88f0899b133451045198d3a146442044cd872a2c6c5b796d9063613342808b870e724d94208841717022de49c383931556169e3908b82899b105c20c8b79099a2e1a223c3951636111c18d45878e724e1c1c982048a031064510431b99ee14045b1831b1699140618e832717f5133e0f38211072a2c6c18c88730e6e127c18c839516361bbc27593652db620dc3e884cf2e022aac18e8aea899f5b6420c8a54899b12ec244c56711b9111e31c8319003a17a42f389f2881f086c1204395872a591c5b743958656359a168ccef194e0ca49f44287838607440a44143828604f46144001a35600041d983c323460a1c9f59008850f46ac00083c723520f0c8d18045077a469423e919521da45240a290770aee133c3c092d70b260a1c8d685fd0b4e19d4336878310a20a54093805700363b8476e821703fa469c98285e122de022c2d985b5006220f405d887525e605bc1814287a35600041e391a907860b42000d0ed081e00fc01b91a320120a1c876840f006e402401d9077007e468c0008033003645248d585930aee3b7c2fe85a910861f84223847d234a2c741ca91a707de02043cb80b70f32062c49a447d80ae0f2c0354447881e43b401b9009007641dc76f87ba881f45248d5859321da15dc20791ad0bfa111a207c40f047a4022207d0ed235645242c98577081e111e6f685a8881f46ac2fe91ad081e10fe11d92a0881f46548a491ab0b2643b42bb820b1cfe1e1c33b87dd23521e34168d1a30b0e5352143cf772359075e2bb86f70271069632e85cc831f52d437d87810a8654820b6c0891299)) (q (ReplayFast.packedGroup 6 0x1e4c4464259851e3aa40a98ed31cda0aec179854704b10736141801106d612b40e6835506ae37bc17481290562142a0e6c12702a6164c01c81cd028a13a400641cd8072023c0e281cd06ae066c2b3833f055e24242ce85a318461d1c176459d82a60d541ab8b531c363ae413e82bb17e10cfea7d81c5039a023c0cd8355000a0cfa256c36b00220d540e281cd06ae1c6ca6394d3097e13041748145011e00e40cd84ad29f653cc2368731067d12b60a284c10cd6049c0e682af05da0f0c30d436b850600441ab836b0c0612b415785670786266a256d4d3095a159c3ac44ada98e007438f871b00ae542c2ce82790c6612b41e18a188c070dac141801102a60d541ab8ac1055e159c4a994650f460ee402b85a31e2e3b1474c82bb05e630f21b5c28306aa0d5c38d94fb06d61476560856709f209dc30a82b70086264a1b5c35506ae531c30a82770ace13e219fcddf089e3c82176c1531c363ae4ab0833f1bb10a762ba880e850700441418e1b127633ca141c011053a549c1748355011e0904a72860306aa35141418fd91c963cc41768ed685070d546a282831dca386c75c827d12764fa2141c3551a8a054c3a38283028a14741b592dd1c8a3e2478193c513e20aec3598169064a557228ec0431c263b1c9f489f1076605a428e428386aa351401c8153001a0a0c2c9836b09d23aca141c00d0e1a1c6c348874702a60d541ab92dd1c8a3e247818ed3278a0a0c4f882bb0d66128c63c436b80720bb471685b713750bb61e1828285d30bb42738128853b00440a982e91bde1ea4094803f09ce366c6de8d931b86371c120829d0b26181c10d836b2a790ba600887a10dee0d541ab87f305d24b747228fdf1e561ae49e242e986ae0d543f994c7011e1c3438a86e905d20adc39a8c231dca19c479a42e9802200e41aa94e50e7a054c2c983570fe6010c0a282e90e16386c79a8f1b0c4a0daa39ec1530b2600347358eae8e6b0d540e281cd03360adc01542e986ae0d543f994c700225394174870b0d7239447868f91158227c40b495cc8e1700441aa94e500721c2c9f488830b6e38b2385c3c300211bde7ec8e4b1fca3cc41e189be8ddf0d541ab82a728b9180e18c89cf0009118e47283fe84a71854129417388c605cc0b8901c88c72624912444b92f24dea17bc60305ee118c225927a8dbb216448c879d08c24a1a362c27901f91a7e1a18240801735cc00582188b5716441df85aa8d3b1b14a6a4251936e4b9400b801904a11a0e15495a48b3f04642949682814b2a0c0524267866a099a0fbc71703ed06062be81808b3715ec995459589ce1eea28ac4e70b3d042e39c810a88fb011423e41138226295a250c3770941057e0af88d087cf062c273874c8717226c63f42018402245a191c0410a290b1640b82c4857f15ec637426b803a0f9a133c01d119d08461aa897083ef1c6c2ca41cb8e7a326a0dec323100905d6665959482cf059c357967682473fec679900c82171a8ca8d410585aa28fa070c17504d6404c0b79082809f159c082823d14a22de46538ceb0e6626342f485e7021622bc39b8a1b2dce2c0402786910d5a30442458ce501c207da085c23b194e33ac3998a5116f2077c1b087cf0eea286c085954321de4f4467991ae82171ce46538b932dce14fc27585030966339c5f4817b01ba5b7a082c08d11fe08f4027c5e906f608445bc8ca719d6298c0f4834d0e66263c1a1801d0bd2179c13c8123012602440e584112de2338c3e787c704661e6c5de80ad0bde06b442e8267191205340de8105009e2ddc62982bf021607e4877426786860074133969d2ada22e4385815884230d0c04d80f312e9072e1198343003a17a410882672d3a55b40e5870b169e2482091cceb14c60d0c00e85e904f232a4119841919d2248439c85090d06084435282672d3a55b445c889b037e0e2c2cd81228d07406c6798ffc875b1214241859b07591a0613c87fc8c2f08c48c1451b995e106465843a38786424a1c2d6e7143505662fa83fd0746092c0ac8551157e166c20081c30ab607442b08b7714365b9c1c2949f0e76122c1b4868b0a721a5436686410a36185c5808ca718a633940f187408a3729545148a75148229ec1a6851a8c83190439987291a75190665f87251985185e30b8cbf177232e462183530a35185e1a68617162a2c3c55b8ad90a37146c32a85ef29ba4f7a30bd36f08d7105c631424b8496056450d43a7997e34e416e8c62872b0adc15ec0f528c9092e2fa840103860ff42cd8abf049627d439c86170a71092e2a881590bea0ff41d38401016607440e181cb157e15842ae855b072a1944125946507da2ddc33a8145111e0334235853b0a7e1c141a2424b8bea10040e183950ca205641fe83a30c8215441bd855b0aba07442b08b770cea11ac15e82731302036427c89450496052215ed2a1125a08bc48482bc8c830e542fa83fd074e056420080b3157e39ccb4187bb0aa21574284864104720a4c33acc21182219b620b8a34872b17d41fe83a7074610040598159157e0e5473996830f7614241f89550872b07440e18561072a122c10280f502910e562ad855103a215845bb837b0cda0b7c26483948cdb156c2a881d10ac22ddc2ad856101ea07440e180630062055c33688710c920902336c56106860cd41f886dd0566093433686810cea) (q (ReplayFast.packedGroup 6 0x4f60348a1a816f02341a380b6822707541b282e1091a07b205bc113016e026a089c113027a133c04d84970a5104f6089801d0c6e026c12081ef01d604f445794110456061c187413d813607bc08982410e6e18c431b86390c8e04f4043963908920da2089c7372622007431c8041013602840da8099097253ccb748113081106b60d681b28a4706b4aff4519835a33d228bc1ad0ef1141e0d6883c89b31b643678368899f26f43718a8488db18d431e889a87cf2fd44cc43ad879e1ef21a8c05528c90c1e8fb90fb0516463a176d1f50bfa47ca13dc79d10b21b7413d90ba84c726d45d2424b93be343427f8b7c80a329b4183891e808f006c06780470062092c13196ad2c8a14dc02887072bd5098e0f981f12c8906f60de946484af01ec03e86888497222400a950a84432c94348419d8a0a05740f8819c837b015402983e6830713640c141b980724d120b6c08502d906d62ca82ec832f216c31c88cd08d90626260868e82330a5497940158232088400a813f03de092c2548509097e06d4aaf83eb097a12ccb7480410232065c3be81bd06821904245801b055e017444e80310a2e030427581890d8e06e41fe85ed04ae098c6738ce519120d4428c4263adc6168c1d34257897a12fc5a28cad082e0e9a0dac24b002a142425f84b3097a04640cb877d036a06f2125c0150efa065c25e84b3097e14240de811903de017403183410129088628283d704722d620dec64317d21eb473a41998e22095c2004197802a12f425984bf03de04fc02b8ba52ae2156c2a681d907ee092a08cc145002b01a41d6942d0a1207bc08c801503a2014c32f8149120a03cc0788197099e06640de948904c61c3c35c4199aae2031c5f44015875a005422f822103320bb602082ec84430eb400a845f03de05240e48901023214142918341075a50b4267934f06e50456110826d0a0e09f44269070802b006c00a801f022a18243a1445f803603c409d845e8cbf07bc00d81d100a602cc4c845298036018c02e845e875b07bc29a41198a0a006c0f781190f4e03cc07580f10a52014c47283ad26ee157432f95f68ddf142432146cb8fa25bc2350c57d27824a8a224c6a10d9e503217bc44905ee5af40c9428d90a23ca20d3c28d034e064c1448000834f0a2c0d3444985ee23e40c9844921611ae69e9806a8d6355c45d2855b02b2375c1fb85a88b3f28845c084111711002e005859e8d1b002c5ab430f80160c3a344c00b1299178e00585e28cfb002c44243e580160f920b6c00b02d9021e00580868cd3002c410463380162242312c00b12b9186e00586ca8267002c099444d80161132111c00b0445182e00589d48c13002c615460780162e5a28fc00b0a3d06260058188839f002c0e74605801619a22e4c00b0b91180e005892e8bd7002c425455f8016157a2dec00b12b516a600588c08b1b002c48a457980161c4a268c00b09a1095600582548a9f002c302452980161632291c00b0af113f6005854e8953002c294448f8016148a1d4c00b075111de00584a8887b002c21e40d78016035a1f6c00b07d90eae00583aa86db002c1b6436980160da20ecc00b03b1062e33e84a5091e2c9a0c1c00b08ed0146005818312fa062c028402f805e13f213dc46104f50ee613e829520e641ac1dc906c8b3b09f414a90728a8f0a5c0c9451d8016010c1f6814101f5142e0ee81df14a913a631a863d0ad9139e56382d515b112b64d7854a88bf002c0f788b6881301740184405882e102453943a3800a096a1b5c16901fa0d5c3d6864303250d5e0b480e314f22b1a1aac33510390cfe5d495d317910bce1788ace85db006c4d442e988b2116c0c942bb80161c1c3878717062a328a12dd0930506422c022881b0506422c022905b211e0f1c12d90950bfa0a0c8458045208615f484685910576169433792cd03250aee12d90950bfa410c2be884710a20aec98f90608577410c12d909526fa08c47f842838746410c82a825b212a424c2fe85bc84f7117c0c9425ba126410c2bb823d1fe200dc2b392a30f0e1f749e8829d211505fe147827b052240fa05cc1dd02fe1dc43b987670eb602e40984215867a24fa0ffc00b186213e20e9c5bb128643e20e6c05d00c6058a05ec00b0dbe04ca005c00b017a50b20e2c6710325054e35888e0825310143448b22817b002c1e780bd0e1a1c6c03494d903a502f6386800b038a0f3c29d4011ae3a59ec346400d80ba018c018400b8016003409484e71b7900360058153017a37ec781800d0dde3b4c15d80111c8a09f46d4877f258e31247b980570f0e1f74a93878d07661d6456540bd801a08ec0088039001600347228d7b0632054c7ec85a908ca3f7c1418ed3051202f46d48c1708c24f143bf87250f4a182c7819355057621d410a825b03fe17bc3048cf48017002c70b967f0021002e006823b002215d4006822f0472002c01c81cd1c9617ac707400b85d21ea400582971b8d0a0e1aa83572a99002e0a98593002237bc17487a9025200fc10584e70efe371c6c992c70576002a12cc5752879003600882830466003411e8e171e06365c0e6c03f2ac21e1c3ee829c801b549c0088355039a3cac722803f25461dfc3d2825929f63e8c00694c71a8a0bb2006d4fb050600441aa83570e361474a7d8fa3001a0bb62278dfa801b53ec1ab8145001a) (ReplayFast.packedGroup 6 0x71c08996eb006e0a921edc1e701ba08241b288650e4e13f420d8767106210640e3852a82d7000c00b801b166600a40b588af17f1000e00b806900c2006c2ef803307b626d42ed80cb0bda25f415682790be62004034806107664d5c1898271153a000c1e58a0f058e0014b6945ed81fa02dc06140178bbe00cc2f680170bee180c02e950a8c0701ac23b845f019604022fbc5ed0386527c50d43f78aa2157432c8646816702d41fb8159075d005e00d8017016602d415e4017803605ac4d9840100ae005c15e45ed8bbe0514019801b00d613e402b950b0bd7231c51d45df894200d42ef877d0b85177e24584a1006a00cc48845c3aca600ec4e0403593ba3ffc01a90448a030d5c12d43078a020c1a2d3c1e9071d022604481d88b3f1974454410f8212043a240c921080b101468d840b14f5108e18e88fc871f1ca43b7842287030534a2f418f8afa063a18ec24706390d66424884e863b50b41e583cf008a01a496692e50d1e23cc18e855506b212046114359863a23cc34780690766007413c82b12b9a03341c0859f15c64994b3083590e120e3c51d830e8b3f0ac4347806900c20074743887b04823a2c6808bf287030e0490f823522150c7634788f30639166e04382408aff09e44cd456f8b2217f4461439584b659d414a827f21c1080e1fd80d50dca007442d82d081ab166c2b786e50dbe15fc06a801d286e0e5410182b68b3715bc2bf824307f515fe36f81a48adf17a4372801d0bce32aa2b5d4811a1d15664cd886508260d922a6c0fd059604aa2a3c53f14350fee1fd804e8a6f03f4561812a87f70ecc29b85e90bce0ecc372801d0db61b4436f93d12dc615e46428ba5284a17ac1fd8e7d0a1214bc25995f90f7114de9e885298412258c1e391c48a0312dc60044fd89fa106450144fd89fa106450344fd883215aa20dc1310212041c5f682e1188d0de62089624841308241bc83b306f64c3a1bcc52909fa47048f6841b23de17f41bc441b8ace013c11d8ca719de2e1419491b086f315ec28083790fb22144293859b0836475a280c03f21f1106e2bd91ed0a0217f43eb87d90ff6214420d931f12c914a673e8a1b23da159c8f785710bfa13f48e085010fae1f6496b885125d6177a280cfe321f113f61048d6c88575b9c203434b86961e420c6c8b10856170a0c2c185031a076227dcaf31632156458841f995e62c642bf8b1081d31cbc3948d6a812300d43af80e9012207e2277c4171a710c6e18d90fc89bf09bc4eb827286130da418484fc89b31c8460d43c9879250b2267d4b52806184a25bc2970bed0d8e39c86df0a650c3e5088a810822270a168ca490f46105c4a9412b82563fbc187907b1eee0c3c83d812b1fde0124378830f06c641ea095d041061e41ec1689087210a15c42fe94b50df61e042a1812b2a050c3e1bb908520f60f0c8208fe30fbe1e24187412ba10a0ecc1de812b20f90b462b393d120f642141e193d120f6013c11d904105a241e2255c4b711a50e7e00d85510ab632aa095c04500ae04ac50d87a708f90d8e1e5908720fa0d8c7f7908526fa41021b1d085046254e482f430fa082171c83d410d89260432165c2cb061e2aa2070c0e100b50bbe08495c285cb1b3436b8368844b0e7c55882ee83b7076c17295ca80b712ac5b7802d0e5e133c5558a2103d20d8c3e5886700b62e0c5c4822500d22de2267c02d00b6169a255cb6f005a0b9c55580690955016e02d84ab89be2de202dca2100b62e1c20c8b88805b2e24280802c8893100405a88be80b70e4c2cf402d970e2e2c5c48a21082e2de425d96e715562dbc39d8903120e1a3c02d87e517062d6c16d88250f9620543d9945308922e342b3849323da00b49ef91ef0b2218342ec85d728811126555863901fa13bc34b44098e5e12aa1fac1bf0c410e2621c94990f150d1e5b49464861f038c0738ac48597038c0728b4a84e3159c120420f828a080e02980550c1507d6a6f868e83db412c232913e803f3274b514017802e007c33e806a837b16540de8dd2839713245c984c2836724240c0d471082a2dc205dc2950a8d025e30a82a9067a09d40688271089208e430a82a9067a09d4013809704e2222c97a86e316d602ec36c86e10d9e080c29086e707d601a41028243030102ee05d830f0c2a0aa419e827501a2055205dc2a9017607b208cc4fb041d02ee30a82a90dc606cc0da84390b1215bc0fa84d90596025c36c86cf067a351413a80bb004218cc11c84f9024e05240f989950412046410783890395083e9228cf322710466485902918d656e40b8811883eb1c5c30a82a9067a09d400c80210d7106ce33384d9012e3a2c15492f511161b8c30a80d908764efc1fa86cf0db2163400f962c812f1b840d986e3047208bc30a82a9067a09d40138b6b111635140c386d904061acc2048603041e07d427c83b30976090c373812307d64d9c6288097068d083e0d986e305520cf45b58187061e1b6418c8b931436122c1d987f5041e27dc1ea899d26f22dbc63e954919811026371830f0db2070c29c8409092f01a445144098c2a0aa419e827501a20c3c20484498e2e0b4a204c6d90dc6070c29c830f0d9e14844ab84d8868f45d4350430f855207b619e94f2836b1854154864483670aa430a833d04ea00649664181a1f247ac8f790110302475a0c3c5090136))))) (q (q (q (ReplayFast.packedGroup 6 0x128401a43c989361b521c8c3bd072101260248494835b13cc0d643bb8aea26ea092c12506d10e3e25b8572857b006c15e4375803a11d21aec25f05990ce61408299207d0b0e1f28b6884ff04ac87e82a123f500060c9800104fe069a11bd4cf0f6d085620790fe812711fc49c96f880ef01dc25b8093200907e61dc890a835708f491440ab8ec219943308338815302ac054873e8337016c27f894082cf4b3c195941f0e91053e4fc8b9902be016c0a78b1915e60cac505819b02ce0eec58088d9035612ec347846713ca1f943118659089203242d3802907be2c420d5c3bb16020e4c587814f1632057c02d8af3259e1f1c0b38b150e4a2c5c12182df0c9a2adc2f7851906aa2baa0cdc14f1632057c27f805a82cf053c58c815f00b62bcc96787cf0eea0cac27f8167162207e427d845102f5059e0a78b1902be016c27f819b15e64b3c3e3879b06560eec5808167141612ec58a872503562bac34c82c306ba117410441ab962a0cd41e4956c8337053c58c815f00b62bcc96787cf0eea1f2c3d7832b2e3a2b1c0cd834906ae51b431682a3162209344a5419b829e2c640af805b15e60cac0cbc37500b5059e0af805b029e0dac58c8b170c4e13fc1dd8b0115e64b3c19587c706ba13ec3cd86f90d32584c575820502ce0e4c10d8ab70be22c320afcaf31416057c5638b9903d2085458b83bb1602053c58c8393161e0814a5f415f962a2adc2f7834d03e20eec580814f16321c9446c834102be2bac34c831f0d9206ac3e3821b0a0e09c432580a30142227c5cc8ad90726065a0afc34111b2056c0af815704e2066c11383ec82bf0d04050823102be26d210ac14f16320ca41dd8b010e7612eca5789a509d62c44316838e832f1954587417d848602be02d80fd015d053e46c82370686053c0cb89ea829f08dc04d805b0a162bcc58b89f907762c04027814f000a36c410a8ad905be188c3278c3f0b0e2e620a7c9f9046e0d0c1dd804f0136016c1608b1109ea053c5058b1515e61ccc9db817d0f8e023c3cd82410793086c9a48ab687770eec58a423793f208dc58b8ac714160f245808a0b15e62e641c98427161d08de505823716020f2620b8b148777105c5054237877608dc57583c913f2159c10a43c980b618e456380fd06ae0f2412d832715e50f2611b833d15d508de4fc85670792042c588805b2e3a12ec11b88dd158d08de02d827914f21f0407e8193050208dc57943c980b618e456380fd06ae0c8412d86e32c6d0eee28489f886eb03f42804351919216a218dc07f143601a424f820905db27e4a3982e719f2316a07ad1cf0cde474a03fd42d005f00bc3be8b3306f900bea16807f097613041e4801b05fe27dc07a804b27624ed4ac985ad1196235c2a992a108060ff49d7802f18e103d6a16807f097613044fc89f701ca04aca16807f097613044fc89f705c203d20ebc41918c502be1ab812a80ff011448840799e1e08f405780792d0601fc4c191db23f247148bc85c700b61dfc3c192df10a208e4a8291b480f35a0c03f877d105208248ed91cf22f245441dd8078815f075c1d980af2d06095c29441d7ad0601f403f80af03ad0a36146878283af08e411e8cf31746471c00285fd26b62712057ceab03ae0bb4047968300f620a41ff85fd1e5229ec68d884f015e290c96b84990e5e14f2183c3c704110bb617683cb297620ec3be81bd041247f422e812a85db1df40eb82091eee47441df95530aee01048a982ed02562d2409c41d783ae3ddc8ee41d78efa075c1e58a0d297611f40de87a70d1e2e84a3941d78bfa554c3be80410412472c1e381d702560bb62ca80fa85b3082422d812a854b04ac14d91b685070a541478282843b0a6414b905083ab104c52d41c7948a104c5234105820a294a0d0cb71083203fa0c8ccb1082a33620b5d50913f62b341718b388247106462b4113a71e19847c640ff81fe313460582d919bd03fe436882e81d30d849cb80e881eb286c67c84c1136103262a584ad09cd031663d8ae905b630da05fc48f1d39029e39d88ec81270a047fc403396be0822017ca9916d22262003cfd5000d00b600d8462804319f407a401782760d42001c01700060f3426084b509760f3c245801b0bbe00cc33580a70196033c06680c9018a00841fe80bf01de03fc57689eb0a2600b41ba852504e2248c15688d709ca00bc363809312d103fe2b38016817f005c2b380bf0bbe005c00184c101fa03fc1f385cc81ff005c00183cd098200cc2ef801b014e02fc46b80cd019e032c25d89f725424ebc272821d060d02fe2ef80170006130407e83cd079e00cc00d80a700420ff406480cd018a009c25d8687016e13442f6848f1d3a0fac35785cf076602fc4fc84ad063502fe6799025006e048c81185fd10c900862ef80330036130405380c9019a03140678021096a12ec24583b30e2217cc2fa88cb114a00a407e80bf03860fe4517821d258a068418c833b07aa12b40c88ae0817f1c4406480cf0196009c1ff860909ca4e2a053c5eb01fd0226472803101121002001c68f002e01a4030801b0bbe00cc311800302d603f4a65959301fe236c05b88b301921d749ab80c50066564c3b48567014e0c4ca0640a7806603fca6580fd01ba0c649d7843d1402029c1ed89e303aa1ccc0e382ed022602fa0e3c1e703aa0d843e587af09da) (ReplayFast.packedGroup 6 0x486423989e680630c742a9401d80820c74904801d007e0ecc58481d904ae015c6c3803100d6096c0a384f7089e486423980b301ad00fe887831d2412171c3c387dd007e4d140d5433984b60c74232920885630ac447983388aaf0c74887920919e6154e1d981d9266a2c2223fc01b008208c423f454b96ca18ba2a3c0970c85151613c86ab000113ee48e95330319102e2c481b4873302ccab841a78e72069a1cac699060505ee0bd8a1a837709341cc417baa8633b465681bb14c60b8c00a805b072a05ec608439589d6102cb95417b802a05ec18c881d02a105ee0f4872f06c21f3c3e4877510be05ec67780dd072905ee0bd93a119ce23bc6444395921e1b0c64441bb995a06ec64085090e725c545c98a6f143e299c275850305c6077c5348a331b621ffc52641bb8a121ce465681e92a865c545c984eb0a062fa46728ced19ce36c4644800503750d4600d81cd09f64da20eec1dd03d22db2142c06306a1071e0e38415082e31ca0bfc39502fe04ac14d828521bd0a768748567053a08f47fc429d848e438c1e1829d0fbe1d5c0278ca7048e438c677823b04664384869832b0fd113b600d84ec87cf16041f341f580d21df40fa44c3932a130c1044443888a110c0c9453d95ee2a2a280caff01761ee2225c44b04b50ba64f082e90ea107b628081ed223514d6a4c843928c64d8a295c2cb04b512b619e88e688af03f4256812a88ab053c071805a8877115c22a81928307060c21d445f804e0334065845f2819120e15384832b2514965438e868a030ba4822845d2245058631f86d70d9a18ca049c5610aba024c0b04037847646bc11e900d21e208cc8b98567238a3c1c3c38755006e01cc3b187012386083c09542fb85f643fa27ec29504fa41d227dc2650d4a5b1c00644f5828a151a276c0450061139e1f28e8689cb53fc31f860f0909138e29985350e0e5962269c3410481131645283aa8317194c0c544ad955a038c0728b5089430ab41a2418d831a04aa24fc1e903be288a24ecdeb138d09ee01b88868163273405880cf04f512563a5820c801707cc005412f820e04ba214c4b30836033c2149352890f1314104435f81fa2abc0954321829a0b840ef8327020e093c2ab835f0de61bd43df8320890702144cf447f82c60c5212cc59304b111d602b863288d71cdc606446381fa22b4095445f867a4da2226c56b14dd021e0a38087001910f619a8344862f1b8c4b08316884f349453a84191a45106e042846e8817526420593d305a6131426481c11015102e383865d0395028e05180a1112d101697f86c887ff13e4a1b801b00d6227c47280571de90d7608b835c87db12cca2c87070d75083e107875883b3101400996e3129207641ff823b0a8a102c20d801b0766286c50284171842318c1f6881d1a720014173815f802a057a20dc3ff047615144a483b300265b8c0ec8405003628d45208a1b29320fb440e8471002a00121ffc94900265b8c0ec84050816106c1ff83fd03a21c5c169846b1481106e50283b31436006c0b68427082e308463180c129320034692814f26ea106c69c4427803628d452080c129320034238841b8cba1cec4638aed089a1722205ca050766286c20582db097e053a205c2b9074e105c52a82dd14f90fb639d865d0c361a2a1dac16b082e297a0ecc01303b20a540a283b483b309e41d9828f052a15140ec83b5876a0fb2164c759028a0b221f6d099077a42821f5c5dd1b5252f485043e5a9320b7a094ca490f461044094435baa6623da0ecc4f928ca0f941ad41bd8b2616448b1409da28e06f43be809c82c3076406b8160813b494c04e83c3252102760de809d07d61d6492993e9017647f204ec05d07da064c01d916b00ae499c02681bd07d647f405d859725220f9c1de809d1cfe3ac434943ed87da494c02b92670c524a421f6c3ad037b4a3494883c7228e06f481c9291013e0d3c8b541bda5220fac8b58593228e4a340de8193078e00ec94891fd013e39ea1f5d14700d24a448fe83eb24a60ecc1f680bb27d10fb61f59253007e22541d995a123fa0fac92980431b1e09e4ac984b687d747f41d983cf08fa4a3404f926725220f9c2d588430fc24b1c8b5869306023124234861125010f9e2be96b487b7068c07043b1862a272445a4185830a0b2219cc68f18450cde19b881c85771a644994255896614fa0d3c6e907f61baa000c1a700020a5c19c42378c5633b20fbc5910aee08da0f7c0151979073e2ad83b08227185434640f389a6138a078d423281903ae08982d2810b0214079814507ee1a3c07580f1002a07bc00d806900ba005ca6f88b3039e004c66d4181803628ec203411d8d9621fa042c14500d200540b480f3023a017400d8595111e117c00b81ef010e03ac07888e5010a22cc35c83db271e0cec15d4085810a190c0c08d13121240648fd91df220215dc4f8418183020824251849d1a96102c54d411d81d603c4079801503de006c0a2806900ba005c447845f010e0214472941527920f6c0fb811d132a06cc104411d823a121c9bb855d284907de00b87070e1e1c5c2c68255090626540fb820907ce24244a8801287b7017403486b9271e198433441a1834251c204fd49d013e082217bc0b112a20bda1c0c4b719150c86190838085df124c17743d58afa4c7a069c6590d21024e0698092806b)) (q (ReplayFast.packedGroup 6 0x40e001868e818f0d0c05bc0030e6e11ac46b8a7f0ace1bacb738202812f0d5c02d40038c6e000c34280970756134408184810006025c26886a30c6e1a141d5873702b205b42e440978c7202dc08280c70c6e18c424a81ff12fe025c0018685059e032405741058c6e18c424a82130007031c31c80510c6218dc3239411047218dc001837d06f5000e31c86310c6e191c1fb80c700a2504404b84fd0b6226149ab80b71afa016c001810503b23394674848d0231000e028805b1afa19ac1d980691c0a03f41ab82c7000642f40b883bb0391041639b8579284a2c9409f40c784221b8c31c80b7018e01a40cb40c784221b3436f86e30c6e18e405b873704de14841b484d10cb605cc0fa96e7053a22240638c1319d6041494f429d89fa196c143805d083610aa137c2110dc618e405b829d02e703f40b9826f04b50a763188637092a10aa109c4c1097e101a108c6310c6e084410984950e2e119c2404213842618e451a86310c6e084424a8639183218e42088c208427084c19386310c6e084424a840c842702dc02d42118c6e1b3439b86e30c72084405b8004818f0ecc31980c6842314841b48211045213f20eec21303b90a061928394827f18dc2624087827e021a111c04328a106ae0f481aa80170054005408d811a4c420eac2e7081101260248796835b1c8c0d641918aa61b4a08ed6e714fd035e0c8841703a902fe4fe811d01ae29fc111801500a20ed412380bf03b2091c02883110991035e53f811d048e014417b80d7096212fc140841708c6029c16b428181fa0d7c55780bb03260a0414e831588722bfa06bc2f7023a035c502831502d60d7a18ad62f093e014424585d509660c542988d38862b356c6b5864d05c618ac6bf40d7940a105c06b841700a2122c2ea84b3062a016c53e850b0a610c565508a251522168c39642f7823a0ac63368c20823b3044028848b05620bdc196811d097e08ec0b9411d865a33ac2ea824b067229c49bc87330c5a13c408e8a6a85ef0ac453f822383fe014439d84b1097e07c44fa92f11196029c11180588563329c689824702f622ea137caaf082e22b20ffc5670901035e52f8462817f4cd40ec40518ace08ec0ff8a3903fe08cc06b80bf056209bc027805084df07fc11980d7017e0ac41378063002a01741ba853f005509be05f868f03fe308c1da84a3041107fe05f80d7087d072688d87f7149502fe05f81a786c629fa05fc64314fe279439d80be81af07fc18a81a70ace15640ff82f704e615742aa81a7046609bc11d83150ace1e2c30c88b50392121406b41a7862a07fc17b82730c3218745b994b1158220d411d81a6862b07fc17b82730aaa158c2ae826f0f1615cc2b38ba5039a1554119823b07610bde06680d10ace29fc23d84f884eb224c05d904a83ff159ca4c84db03fe145c38382d327a6047ca3293d112e507fe17b883514fe06fc0e081c305a61c3c0ff8275046608ec18a45178a7629fa1f9c01507e50bde26d949901aa0bda26dca7f0fca18541b1946a85ef10e417b43f387e60522161c2c328c90d4e4228bef128d0d2ea4182e706950ce628d8a5285af24ac2b482e105ae28f216ac31d2205071e9898a16838b0714095419183222972082c339020a071c20982d514b50ce620b8338815b0d4c0568516873b0e7426d45dfa506117494745dda0963fd485f90a926fa42f22e6d03124c2027489f937d25150f2653e8a7514aa0f24a14421fa51244f485f821f22cd171e48f817283bf00ec0ef401b803617aa032c01b00c90a1600d8284898b006c26240878036021a006c01b001903ce00d80f289d3006c274402180360082044c01b011116f600d887a88db006c236451d803614722d6c01b12f9073600d81cc82c7006c0b14597803627ca2c6c01b1101161e00d8a2e8b07006c51d432380360c8a2c0c01b11c915ce00d86068717006c1c5456d80362c822b5c01b1279158600d898a8aaf006c2de45538036244a014c01b005114de00d882a874b006c1d2452b803622ca27ec01b115d125600d889a8757006c1d5448780362182239c01b1071119600d856c858b197416241df892a20b20b8d0bf205e05c494240e983be03a222dc0e30c4a04aa0c5c5371baa115a0c1d1db0bfa477206bc18b090d00ce019891d0f72035c0c142fb921a13f417d441b8036156c2b183af13950e0e18e80c6867333ac28d841905aa3162145c3c519590a0e06780430836532a12ec31d146e096c00e831d0aee0a0c8d787b70f024b5c8aa83c704b90a0e22d825a84af4b240429592845b0d9c99281b8833f47f4145919282bb0d040f8815d0a0a07aca33819e83d70d041c141dd9412126c53341ab83d6078c0ee8caf002a2bc20b9c0fd0a5502f6249931a80eb508c3219369045901ae18f825a807f06d40aa8b7280631cec4b6401d863a48248878cf3236a01ac00e8031034601d4914831d241240748878283042e00fa03ac06b063a00742ab8339034648ac03a80bd161101d600e901d00d6155c0d1831d24120ce491586df0b0a53dc909807502d2443c2c1829e80d7155c03591b5063a482400e805b221e096c19c828302e648ac05e8b0927d101ae18e9209003a407402d910f2452155c12d817300d6085c9f4803f807e484a035c55700b6039c12d403f863a482458481d90062096c19c922b089e) (q (ReplayFast.packedGroup 6 0x13ac0c683d1091601940c782df0315063e001816f016a194426e84ab0b520fe41724065924e09a403284c6831b1854a1183e90ca216641cd86051372098a078c0030dbe1b8c05a80f10307022c12040b58dae1b8c0b7808d1e1e18d431e81610d9a1b5c37186df000609042e8808b0bca4af423686630af215ac2018a9d016a276c132820109da019c0ec8cad098505be0b081870a19058628194e70a121b8c36f8f0f048105360f89454827300ec33b8e7a81eb08bc81e40f3817608748a340cf85aa4424227825a81270c644758004812309940064071a38a01be67990fc809b037401bc2d9001d00ce87f802311f6150c15f40238072259a007c049001301fc50d8049238a45342c9807f21e20bac019804d03b214a402b87591ce604ac4ee900d02721dfc3c387850f064b1c3aa87c310a200dc8e385fd019e063c0fe93050bc246f48b985490b6616d4391822f29ca108c178829b02de1c0419781a90012003c038806f03d208640118090809b012401991c5229a164c03f90f105d633ac2fe91c70126013402b91bb01e61dfc3c087e125ae208c1cb8425082211a40ee8037041103ce724823d2019024e02491c500fe33ac2fe91c7006643c41758e7328ca40340958e490efe4b9c01b900d0bfa471c104845d2392069c2c2823322e60de4a7b9405237900ce03f91c500ba018c0f98015006633ac2fe91c7006e08cc11d80510a7e14ec8d7870504ce0542019c1f32dce0764294875909ee12cc5d280b30aa21574049803302c2063203fd1c50ace471c2fe83b321e20bac8a68ead099e211c806885104620f548b9404981e61df403f814d01ea012418d40f581ea50b20afc483063903d603483cb0766082402292cd0b760d4c07a94b5099e053c3bf849b0fc21a4c8a8414d808a053496682090b760d4c0cb8ba0829b0c6c10482b50b7601e4253815e80ff03cc0a68209035a01fc8ed83c7099e403c12381831a720ad4347407f81e606d403f8045122234e203fc1ad0bfa4054a5a91510efe1f8403f8a7d0822105caca8ced0796473a0d6c14d041206b487a41b580920ad43479472835b43f41e38b7f10864b1c3f08247042a43f41e38ceb079643cc0d685b921aa018402290c918920c04aca82b921ee0fbc11789d113b106b69f690fc829b082412385b7029a085487e8571078e36fc1e383d3126e43cc2c883910b4a1fbc42183d90fc20024411414d841205340cb9015035a47ec347807928e61174571812a835b08240a68197056a40520cbc57d04f505362fe83c706b23ca2079c77d01e5052e150812a81e7091c07991dd21fe05340a5852d08f9052e123915323a214b402293f30295059613c8b72829b01a412383cb23a203cc8ee90ff008a454c966814b848e47e410483c70aee011404e868f013e11742d5812b10861f84349830108d2479c12885252c8903ce12390ff01e6053412391f901e608241e3814b08fa537c04e868f013e117422680210255052e123915323f208241e390ff23a22c743f587e10f12210c212866b013e16240a588bd04160a940da82fa829b091c8fc915304120f1c2bb83cb23a22c743f587e10f12210c212809f2546052e01d93b1025503ce12394d7013a0eb412390ff02561f4c3bf87e101e6474434e845123cd03ce12391f9077a2c748a940cf8ae20a3495140b182d20a7a056cc5f18c231741c98c5281131ccc216405f80be0ac43158a6480bf08dc608402183e60514021805f08ee00844af8581090100860a2972b00be11dc0f980150852051409d83f3090202cc23780cf0f7a01442ca80210112309c11f84b70ce9022628880030dc6508c22f405f828a1aec02181f30276032c38484810b06015c04440218d761c1ca2c80ad0d765b9c384805f01e602c4201805300420f44088c1d917d103ce03487bc80bf1aec3848705015a07cc1fe80b10f7a1fb4025855500be268c2c340b187a21202056c0690d7607cc3d88057075e02b42ae85510e7607cc1f8837b13460dca056c057075e15742a880ad0d761cec38281f30f6200541bf83f126d602c478c836d1a1213741f0851c815b01a4ab8408194b20204284805b02e632e40b88cc101e6126c084811110321dac0ed8c05024e142c52a871905be2ee4056814b029a56dc63e411182e233040b98cb901e62964040864d2952107c088816505de32ea088c1bf02e632e407981711982296404087390c9a0bbc65d85030a7103ce0a78a5901022b9c1824081860a07d452a8a59032e016c0af81e302e205cc29381ef151a32fc6608cc30e4632e4afa8c05022232ec282834107ae4994079808100c216b2088c7230c9a0bbc0d681110d7e20442fc8c5483eb05c44d64197860a05a46618171198205cc65c89ad09fe07d40ff8069029e038c4068421197623bc63e81970eee0a020ffccc302e23304621962100d2053a0fac17100d20daa0b8ca590e76281465384bb01a629645028ca70976236c0fa848902e107d652c8a05194e12ec5dc8cbf0bde05cc65c87e51886195466186410d1e296425d949f037e236c02d873b0a6613ac311852318fa05c40e4c5ff0051065e02d850b18fa00149cf417394b2290c5028393194d05c6b73856700b6301407384bb01fa053c0b88cb9092642fc65f85fd217905c61c98a42827f0cec3ca4119868a0c4a082c0690485) (ReplayFast.packedGroup 6 0x14439c825517264e1c37280650d62076200fc739003e159c0278b9300425b7a027c01f0bd2179c2b380c70686091c39c85091ba6080c97e85390382013c4d081d905be39dc1ed406d80fa053a00fc06f00da1ce403886350c7a05bc366801f04aa4e1c03f856d090101fe2bc838b0751007e03780710d9a142402d80c7068613ac036814f2e3a01f403f801f0156599a00fc0811a721ccc53e814f01c60b7c632810702a61044102801f0726347203fc08101c6188c17384a716ba1cbc61f87cf0f8e0bd40a9864b0dfa1dd43cd81b7035e05e4047869f04360924ada8ba880fb01f402d407180de142402d80c7068613ac036893f00e2053c03ec0e3010200143b28d3914fa2ffc044407180e20d0c39c86e9127e142412a9387000a10d4010844a80e30d0c39c8071270e1ef415b40718a1201bc1a187390dd21a5449f805b018e13ac0a780710482086c04080050eca34e44038c9680e3016c0a780e308660e8a037c73925fa14e40e18343018e06c400d863d0dda121c0e585a1090101b60368343058101b639c85030a72070c0df87b500de1b842b3806d07c21202037c34303c101b635186eb0dda18d41d2955b0bea15e4201403b8036008c0f680258796006c011803b04f2000401284390a7900f68278299228900ee01d801b0046074c347803d209e11748a2403d98460acc15b83cb0036159c01e9051088a44d419a80d929f23a2c1ad403d85660f2c019801b0bfa14f421c8e8b00d21e8a01dc01b0046074c3478033227e412c4498c2308a244c4159861f01b20f2c00d835b1d165602011c0330176006c2b3803b013e008c1d9806f007a0f2c03883e700d901c633885fd03ee4982036c06d2516085c313902d03be185a01ec033003600ec1d98567013e01bc1e58023017604b4248803d042e2fbc11c82b7029e0c6c1f68c1a80df01bc33b82e880df02ec174867127d2492a01dc03300360ecc01d806f05d2592c05d807080df00cc05d801b0d1e308c01d856707ce0adc11c85c3041a1e0496b833507960acc1d9821f0bba17343bd845116fe49da01dc03b006602ec00d868f18460acc15b8567045e0cd422183e7040e1e0c3bd885115be42dc0fe9062807700cc05d801b0d1e308c15b83b3007601bc1748071994a4162037c01b0ace117404e843b00760f9c05d83b3079601bc56f85df0472094481b8e6724e501be09c845d037901b6945926d0a8211441289276807b19cc33b8adf087649cc128928e807301bc0074033801e006c104844108a600dc2b383b3006609e4034806100724fa487f403984f2003c1bb803918964fa4b5690f68073003c2bd93e90086003c87b8ffb0a6e591403680b08067006c01b800f041211041d9828321ee33cc007402d82d60e1c43240238256064c0e286732179006e0118a7f00d200f41e783b3029e006c4fb808105c2003c038807f19e600ca00dc27900d2008c03383cd00360ecc1e7803d004629fc0078b8f00fe4fa4019401b8102053c17f82e705b651cc00d80c10315008e2b38023097601a412184bb004601a40a7802d1a720b9c040402d879a00f425d802300d2053c03382df0102030417389b514fa104468e802d0b06022c38b96690d3e134c1678c971a7a06ec02d4023801e12bc25d8069007a0f3c1d9814f007209e49f48567042a29ec69c8d2503c60cc401188c5171d00e600784bb00d200f41e683b3015e14240ac85670f5a406404e91d323f600e42b7403d814612f40a784af0976023c2458081014a13ac0a1852f007a5a0c02d955300fa01ec071845b0abe0b9c1218093017229f201ec0a50286028c25e814f010207941d98567095e12ec047848b0a12190406d800f025625ec1e4836716ca18bc01e80df1356126405487d481b702940518505097612bc25e83cd00c201042958143029e020416f82e7048634e453e84111a3a0c8c06d96e92aa1029604080a3097612f40a78041091604dc06e80a50a1207c432085390d6a1c1c16f81eb048504de04083cf079a028c25e814f095e12ec09b8f0f2aa62b5c27d82e71a0d04de0518061008214ac0f88370814701a40519473029e0bfc1f78567011e122c1d98a5903ce590c17386010d6a003c5b287cb0f9e18bc3b388330fae04dc3fd81b708c221a424c841c81470bfc1e6848b096a1304213814f03060184191955314b20b8416d89f70146062e17e81d71481060e0a7810914b2079c404897b063202dc32041738486058606082de82b312ec377407f876601fc6798214821f0b9c0a740f18696103206ac4932c9902b607282e10926043a032c567017e0fec05b80d51959002e0058a1b00ca000c0ac80ad00b211b45f440ad80ca140c12a84f913d238d42348ceb0a12149c00183ef0c4633b402d872b029e0bd40568b2b2ae5002e50d94df0a121b5c36686e30dbe07640b0801d001603c402d400b8dae1b34a6f81d90af2142400541618d9a1b5c50d94df03b215e42848161001730ec1d7800b1ba5058650d94df0dbe142402d86cd0dae1b8c00181d908ea0f0c1e380f12932003c90284b305a103c62bc850908ea05cc0028241064e08a427482b0816b105c2098a9a811b446c89d894f078633aa032c6d70dc605bc0468f0f02c2286c001816f016a137437180f126d2185432285890dbe1b5c366816109ae02340c1942307d2)))) (q (q (ReplayFast.packedGroup 6 0x7c406a80c701b50356a4c80e105a61c1c64c40ad943609e4050801f015a243c16884550255016627089f5090217042e28058815b001405640bd943609e405083190682007c056c0110c8202040a7805b06c21f2c3b380ad27d2038c06a812b03aa0f9469340ad829e0204007954307ca0b9c2778470814313e400f80a1015a0d5405e81f1018f05342f18b30817b020402d84550256096c1958c66815b036c0aa80e108aa0e8a050c14f0102079400f86410d5a0c6419a834106c2028402d84550f960aa40958767070e0b6c06a8c5e814f07cc15b873b097e026431d83f512be279406d80d304d5028603f88cb0e76029c2a7406589720e642d4404da7d205ec0074047810202f4072804d00d2011c0a7404d8142189c0238bcd009a019405684170cfe282c43780150fa2071a056c0650142189c0238ab5144e06ac00a8c3f015a193c5d34065808e128c2488ab5177e00843d3404d809a01942518491195a52645df406585ba02840268bcd00ca089465680150b46031c59d40658142189c023812d179a03dc5058ab50b46031c551815d157613cc09b8ab90c9a019435440c78e664b3c19580c681ef028400a80ac818f189c3e587c910ce217c33c86f9060502b60568a1701ee4b3a056c12d015a1b2406340ad979a02b407bc7c910be04b414080c786ba2ed2050c01f17a1011e02380a1003e28b45e6804d17c6105c5e382e7094e1c845ed84af04110286026811b14562f34063841717860b9c019404782362f2c02680472c1e2f3a023cbcd14520794093812d021a03941738417094e189c3908c3f0c96193c02382090142057459e84af167d02865e084af17a9011e0968b3b175a2eac5d3834107ae499425780f70142011c2b0410d979a28a4093804d0e6604d45a18139044a2ec43a981310f962f1440a810d17b20e4c0974139809a04b409b8bd902720cdc5da4139880a0c3209bc12d2ba64c245da824d063e2dec364413589e6079409682e7094e189c39082bb187e2ed4327833e825b01345e7804d025a27ec5e688250f961d9c09a8026825f10445e9412d829e2f34514841700d22ef2072c04d179d031e08d8bde817b046c5e5406b8c5a169a026c04d177a01ac51440ad882e2cf2035c417179901365e68a29083201a40a780ad009a04b400d873b01a61ab43f2868f017a02dc2b38bcd17662eac2498b07063e0cac5da8b3b02b60722026c01b017a01ac06e80e3009a2d0416d8baf01c20552035c0bd016e2f8400d868f0c4609e45e68a2903d20ecc3358733069a01ac5eb849304120b6c5d7881d176a1a6418f86c9085e00741f187c70bf208d42c7850680d702f405b8be100361a3c01982db175e20749848bb5055601aa056c01b179a28a405e80b7004e0b8407280ad0ea61f2c3e487af10be031c5f08bd7065218b412d82a3292203f41268bdd027e2ed4199824f175d031e5148bcd004e0b843a987cb0ece02b4072801b03d21f94356812f175502f6514811b018e0c645e687332de21f2442f8bd1026e0cec1a08bb5004e1a64316935509d61d1408d80c717a204dc1a080270c5a0cec5da8069179a1ccc18c96f10f961ebc3b381e9157a0b8407280bd1c222f5c5d784b5066504de5e6873306325bc43e5876703d204dc25d87e517525b9c0a784550d8104de08d80c717a22f3439983192de21f3c3ba81e9168213fc0348abd01c621ac5da8335004e0b8422b40c78ace007c00181a50312061c06384ad175e2af45a0802706422ed2098c4a526dd04b616d8032823f0824083812a823728a420c8bcc8223009c582810700e1042e52f841909c6315a084c2750411041e0a2950b00361d6205fca7f003e02fa082c1f10c16202a079c8d70c6500f60138643007a09fa06dc0db00e10196032886281c3046c08f85bd1379037e19a802681af035c19c40dba8f6022a06cd57103b1035608480e3092604c205cc341004d02d61a18026816312ec3f240af8b96219201ec0bb007902ae23a81d881532fdc1c78c06814b1a1459281f9076d028e03684ca813f02d46b48415153d027625b819e812f0a5412d409381e643fc0a591fc811f007c25f864281170abc0bf80268113174c2c5846480ff0acc000802680fb2dcc32b4071852601be15b802680db007c3214027804e3082032c42100c9009e0138a3480cb204440f83dc804f27dc6028027184601943998411082e007c6128c111832016c1b78393259e306c3e587c910ce217c32687ab2bb612442fe8678804f0194208801f2dce009c0a78c251832016c1c992cf18361f2c084876708aa0352032c41700ca28746084065802a10446118027029e30641c984d8804f105c60840198032009c27c847300420522027c05d0509007e00f8739009e5b9c12a8b930a7e4e1ca1686b10221017e2549682809f007c027801b020601460828032809f50dc02881030e7214ec0e192fd09d617ec02785090902002c0cc891b067a01b2028c0510902002c28185090efa007c11184f9012e064c02f8177006210dc0ec85011821014639c8539038650dc284801f009e014408593831b821724200848080a3000c0be404f803e1424028804f00ca159c6e982c900de1b84001824301c101be0278567003e142402882c90e72019429c81c1048e179c2f4859713422b0448e40658ace080a027c247003e) (ReplayFast.packedGroup 6 0x144013802f00361a3c05886ad00aa0cec0ce94f32dd2045202ac0190036014401d80b1005e019c030935702060d240b1843d0f1609b2028c051007708bc11c801b006601a401d8043055a1a3c269805e807701a419a822f0472134c1a1803300760aa402a838700b605c202ac01900aa00ec1548069045e08e41a1801b00660ecc035898305be5264167860f1d0e14d489d913d219e400c86d911b151207ec2c985b9045901ae0198589093a0b7a02ac01b00aa27942c686ad005e01ea02dc019029e319c02d845505b6059c07a903f05f230e202ac03b055201a400d8033071a0b7a026c019062a01fa025c019129d012613c8107034613ac1eb8cef04f213345318ca700d6339a01fc2790b8d00762fe801c8057006406740258a22007c28640238096060200cc023004e00640198025012e0a3c18e827d0036018401f8283009200ac8cd84412331012603084d5019a16f201fc023004e00cc147831d052e0ecc1d08023004e00cc04b8043051e0c741d98271007e33cc015403f9a8a22843c94025803200cc00d8023047200fc024802500d2009c9d7816b02162b52012c023004e00cc14a827d0ace0ecc012840b0099012600c8069007e006400d8045047200cc011804901fa4ebca5782c5015d0126011802700660a5413e856707660124026c2fb010e133c7f6404980361a3c011810304a500fe00c8069009a00fc0118027003200cc00d816b15aa297c02a8b9d0092091409140558086008c0138483096d013600c8069004600fc00c801b0d1e040c9ab8043006600b63f380f900920e1c250802d05ae52bc04840498d4e135201fc2390032006c0198023004e0a541d9803f19e6428433b909c807f33cc7f990a1069e415a00cc019008a008c013803f117a0124147815f096d00fe00c8023004e0124a6f80ba803300fc00c8595009900ae0118027001e0a3c13e9196801b08e405b810726ae14540a080850086009c02e800d0bb614dc2ab847f0a3e1d7401596e70166144c1c1824b0241013601f80190282005c01180bf00820134120804f0086009c02e800d0bb6032c03a92a0809b008c01f8019008201345ce80230506021408380430202190c12b9463003e06844d3404d807e08bc0118019017e009c27a804d19e6010c24180a8809b008c042834905e2041c0218027090612dc03b809d01520e0434d83c522f101060a08017020e02fc081935701321a3c3c980410482013c0a08085020e010c02e800d0aae030c06581190c91010604284a1039a0d2200cc019007e01040118027006e09f414a804d271e021c838828b20d501360118027006e025c2a380ba803300fc02083f50046009c081868f13ca4d5c50d81f3002a1cec3f28019091e09cc1a2817e8083008c01f804d011e286a01fc023004e13e4020847d00925334147827d052a0154029831d030a02eca6b8589007e0b34043907120da0efc4cd4041804628c4020806d006e008c121406d808200dc34784f90046009c50d873b0fca1a4403e80a513350106036943709f2008c03c8041046208e46e9859f09be022a03cc023017e260c27c8027006a4a8c3c38755009a01e40aa8b7302fe08bc01180c9015901e601180bf130600d4951804d00061ff43c092d70cd6122c27c802703820744a458079070e56945988081829e016c04086410a1d01b6011806c812f0a3c04b40ad8046009c007812b0512039c80387e922d9024620c8364810f1674509406d899601b402640798046009c4b08079001e04ac50982892986462a03cc0270772266a026c023004e01fc05d83890f71008e0268069004601340108a1a80b305040a280ed02761a3c156800d009f14542cd404d804601341d693b10d1e012423e80590086017c07796610e12160c03c8d06809b021c13c804d0036159c4c182070f024b5c01983b3009d021e026801b010e0162026c02328ca015c0ec80590112010c13c804d27d2003a044d46500a6005c082834680b3008c02c83ad0635016653f82791306081c3c092d714360ecc00d803300b2013e1f2804e80b3286c00d866b04f229fc4c182070f024b5c1e883b305fe0e6c02c405f82c203ea026c17b195a0ffc4094023809a008c33d804d00d2017c026803307ca09e402683b3003600cc1f5878125ae017c027d3e900f20814027405f809a006c02f80878b1a1ab44f2807b8ab6007c50e96371c0a14441ef844880bf0134034804d0046019c966804d00be0bb40194079821e020202fc04d0036279413c83eb0f024b5c33583b305fe200402cd3e9058e013e923842522b50136a1680ad00ba018c50d804f014e017c3d38015009a01e4b41973300f632b468480d8809b286c00f80ad0f4e013c15b8059014e017c0458279048201341138090809b0054002804c80bf022c15b81f3002a007c08b942704c2017ca8980870481013e50d80ad01120cd411d831904f201363d381f307d61e1c3ee96e7017a0064027804d0101013e02e81d901b202cc1d78d090ab6013a05ec00d2dce1e9c00a801f0102016c07487cf0f8a02f4007812b0a96076429486b109f502f604096e700ba32b41d381d901b202cc0e78d09009e0f4c1f0972b09d62a3c16e841714810226117823b03e6509c9c4806300ba0e7c35c938f01821c3c38b82a9001a05b404440ad817a286c05084f9015a)) (q (ReplayFast.packedGroup 6 0x52640144019802a0014000800719d608ec53b812a802b0014000802f0112004e0178001000a0282006c02f0002001439d810709f250dc02294d71196167c2a24007800e002e002942c800f00bc0008005000e002c0168013001a04ba005c00b000a000400380330e062b52005c005000e00bc35681d9003e00640184007805e0004002800b000e007c016801300ae0034739946505a2009404580bd165e26f438e40078016001411d8006801b1cec110400b800a000400584c929320b44019400b800a00040178089002a0034005802f003e04cc038401580020014739805703b100360028001005e0224000802f0e76001427c94370016090400686ad01b6022c18580aa801b19740668155265258e42e7812480170014017800105860282001c00f0072096403c400180060004005800500c6003404c813d003e07cc25f8b9f002a05249ab868f050e0cb408c802480331a045d240038002006425c800b091600142968003014602dc3408ba503b1000e00080190a5a018c02e84b9000a000c00e852b0035000e0028737000603cc0ec401d80020064296806300ba002c00286ff02c6006e03281d88033001400580bf0a5a001a006c0010016001400680408003006c00f8005000233ac00580bf0032041c046803d0bfa024a00cc001000a002c00d801f002a0cb400c8097004a0074656401980c6017400d801503e6007c000800500161bfc0b18021050e200c00c401d802a15949c7401b80020014675800b017e113409582e301ad0006002800b00c6008c00e801f03e61e9c015808d007a00040878037290e15445d283bd003500de04687a7009900ae1fa8287005a200c07f841701910076015800b092e0074019c0a90786003a015c023000a002c016802b00e20094148808700da0f14a6f80ae805700140168023001600ac086938f2932102c4ca8108805700b400984310219008e002802101ba0014005802b028a04ec16693d3165e03ac13487170046004a015c02b021a02a41e2800e8057044400ec8a701fe1064064400b803a002c002811d00b1007600e800b000a017408080170282013c0108a7e803b002c0a2801c804f021403b86b7014900760058055000a042c00e809f0899007600580050041002e00e800b014e00ba005c01d00de022c30a8005006600ac00f81210ef6009c0a388a3022609dcaea800b018500ae017801d00de022c0198005002a1e9c1f88439174a00ac01b80d103b2054201bc1d9195a03da019c01d0cf601ba00ec005070a0074017c005143500b618380a8803b02d406f823b000a1e9c00e80bb29be0fc49c78ba503b233ac014ccad0255007603f877b285a038a00dc05100ea114402f4019995a00da003c01907820352002c0070ace00b405b806900364d5c347800500ce00a406e812d0d8a0074074844701de3c7cb39940d0182065406740298ace001c002801b005a022c014810f01c100a600d868f016e040a012c25d007500162b3800700361a3c9ab802d00d201840198005016204142de8241045603d401480d3073a0bfa002c05b00ce2a0c07d964501960c4c9ec806700c202dc2b3824129ca161c0028025033600ba019c567000e006c9ab802d011600cc00e80268067019c03080ed01c9009e045877b01c10076033801b1222001e00e80330ace01a40168007142a045c030802708322cda013c09b03e203e42df80712542010c2ed4007803a00cc0348061000e05cc2de4007804e00740198567003605a4034802d04820b7c09194e509ce012c035809100fa01ec07896a707de001c23c4027803a00cc00d80692cc21c1c0138c3505bd009e2b3801b003a598438487050e0e07c4019806700c201a40168241018e025406c89b5010610040949499059e016c187810b009634e200ec567003a01a408f8032803b0074013411f84f2090a006c2790019010613c8040814f029c01340a18142009a02cc059004d02fe13c80be820f09e4083411184f2047a051c2790221023e13c80a2807b09e401e408d84f2023a00cc019011904be13c83b4825b09e414140eb84f203aa095c0190429049e13c854c82470cdc013412186a2009a08dc2790595046613c8316822f09e40b540ff84f203fa08ac2790611043e13c8388821b09e40d9410b8032074a082c5ad004d040e13c825282030af401340fd8032103a07cc2790f9903de00c85ae81eb163401340ef84f2095a076cd01004d03a613c876881cf09e44c340e584ce009a071c01915fd038600c826c81b3080401340d5803224a2014c029004d03464878026819f006442a40cd903a009a064c27928e1031e0ab8026818700649b340c180324dca05ec25f004d02ee154802681670a9c01340b181de009a057c019208902b600c903a8153006487e40a5803243ea04ec0191ff5025e00c90ee8123006489d40878032412a042c01921fd020600c90d480fb0064801407b803244b203cc019219101de00c910080eb0064823406d8032413a035c0192279017e00c912480b70aac0134055855a009a028c019225500ee00c910a805f0064886401d803600cc034802d05be526440e800500324444885801d142100b600d803300760144081868f26ae01a4033802d006600ec013805100d2006c3478103005e02bc1c3815529320344341833b058e0202017c2390076) (q (ReplayFast.packedGroup 4 0x274040807303720a7c3ea816925be0bcc37f4003800a002c000848b0006028c04780050016000c24580a3020e022c003802f003e0004342803f0092002427c8164801300149948e728007002c0838005017e00bc00f800719d6000400185bf01ce03f40494003800600340054003845e08e40058005017e001c000800301ce002404e8081010a01cc2bd829f02d2049a001c00b020e08e401a802f0d5a0134342802f0d5a001400f800b0d022e94223873b0cd6001c00084f9000615fc15c838703221a0c08a833b193e046c1f7807502ea02b2005c00b000a001c017801f19de000400c80110026005400d80090412116403b82092c76005ca3284e500a6182c2c2801c8037005400d401180320014003802f008e000406f80b90026015400880090412116403b401180aa33ac2f78011021605ec659401180aa0374008831919d6007c67787250fca52c4062864b0a321db43e38d7d272e13ac4358b6c8027006400982d90011004e009801b800a001c000954280330014017801f000e33bc00080150032005c107801b14ee003c05480a5003a15d4119823d0102027427f950c80370014017801f000e33bc11d80550166009c1668cac803300540028001005e001c00c808b00e2185400d401d812e029435e8084803733ac00f84c912de) (ReplayFast.packedGroup 2 0x8005005e007c003800b0006039c0078005000e33ac017801f19de002c05f80010006039c004400380060014005802f003e001c00087e50afe0034007cc0f012d0036002802f0016000c00080070fca15fc675801f19de02fc004c0850bb2003c2eb8239045e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35277 : (runProg 6 (evenMask 217) (s35277,get4 s35277 0) p35277).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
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
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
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
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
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
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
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
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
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
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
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
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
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
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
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
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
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
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h40 h42 h68 h84 h86 h88 h102 h104 h106
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u68 Z1002 68) 84) 88)
  have u82 := (R u88 (R u84 (R u68 Z1008 68) 84) 88)
  have u92 := (R u88 (R u84 (R u68 Z1013 68) 84) 88)
  have u116 := (R u88 (R u84 (R u68 Z1015 68) 84) 88)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35277 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3696,(R Z6911 u82 82),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4733 u72 72),Z7689,(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2027 u104 104),Z5531,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2881 u24 24),Z6163,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z227 65),Z3880,(R Z7113 u92 92),(R u65 Z227 65)⟩,⟨Z1292,(R Z4877 u72 72),Z7842,Z1292⟩,⟨Z2236,(R Z5659 u96 96),Z2236,Z2236⟩,⟨Z3096,(R Z6286 u83 83),Z3096,Z3096⟩⟩,⟨⟨(R Z510 u106 106),Z4152,(R (R Z7237 u82 82) u92 92),(R Z510 u106 106)⟩,⟨Z1470,(R (R Z5012 u38 38) u102 102),Z1470,Z1470⟩,⟨(R Z2372 u38 38),Z5779,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3244 63),(R Z6478 u92 92),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z697,(R Z4530 u96 96),Z7448,Z697⟩,⟨(R Z1762 u106 106),(R (R Z5157 u38 38) u102 102),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2550 49),Z6031,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3489,Z6610,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3735,Z6997,(R u65 Z25 65)⟩,⟨(R Z1044 u22 22),(R (R (R Z4759 u38 38) u72 72) u102 102),Z7725,(R Z1044 u22 22)⟩,⟨(R u42 Z2084 42),(R (R (R Z5556 u38 38) u102 102) u120 120),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z2961,(R Z6194 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u86 Z281 86),(R Z3996 u72 72),(R Z7134 u116 116),(R u86 Z281 86)⟩,⟨Z1308,(R Z4903 u72 72),Z1308,Z1308⟩,⟨(R u42 Z2255 42),Z5704,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u127 Z3152 127),Z6331,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4316 u87 87),(R Z7255 u82 82),(R u79 Z556 79)⟩,⟨Z1506,(R Z5033 u120 120),Z1506,Z1506⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5802 u38 38) u102 102),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3263 127),Z6510,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z721,Z4584,Z7592,Z721⟩,⟨Z1799,(R Z5418 u87 87),Z1799,Z1799⟩,⟨Z2661,Z6064,Z2661,Z2661⟩,⟨Z3542,Z6660,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3774,(R (R Z7041 u82 82) u92 92),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R (R (R Z4829 u38 38) u72 72) u102 102),Z7757,(R u86 (R Z1127 u82 82) 86)⟩,⟨(R u42 Z2138 42),(R Z5598 u96 96),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z3013,(R Z6219 u82 82),Z3013,Z3013⟩⟩,⟨⟨(R u1 Z420 1),(R Z4036 u72 72),Z7166,(R u1 Z420 1)⟩,⟨Z1350,Z4966,Z1350,Z1350⟩,⟨Z2288,(R (R (R Z5723 u38 38) u96 96) u102 102),Z2288,Z2288⟩,⟨Z3199,Z6411,Z3199,Z3199⟩⟩,⟨⟨(R u68 Z602 68),Z4418,(R Z7289 u82 82),(R u68 Z602 68)⟩,⟨(R u86 Z1543 86),(R Z5098 u87 87),(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R u49 Z2511 49),(R Z5825 u120 120),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3318,Z6540,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4620 u38 38) u102 102),(R Z7647 u92 92),(R u79 Z743 79)⟩,⟨(R u40 Z1829 40),(R Z5468 u87 87),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u113 Z2727 113),(R Z6092 u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3595,Z6683,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),Z3854,Z7071,(R u84 (R u68 Z177 68) 84)⟩,⟨Z1264,(R (R Z4858 u72 72) u96 96),Z7790,Z1264⟩,⟨(R u42 Z2154 42),(R (R Z5621 u38 38) u102 102),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u127 Z3057 127),(R Z6250 u83 83),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z471,Z4100,(R Z7216 u82 82),Z471⟩,⟨Z1406,Z4987,Z1406,Z1406⟩,⟨Z2342,(R (R Z5751 u96 96) u120 120),Z2342,Z2342⟩,⟨Z3221,Z6447,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z657 79),Z4476,(R Z7365 u83 83),(R u79 Z657 79)⟩,⟨(R Z1630 u24 24),Z5128,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2533 113),Z5864,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3418,Z6567,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z762 15),Z4694,(R Z7673 u92 92),(R u15 Z762 15)⟩,⟨Z1912,(R Z5505 u87 87),Z1912,Z1912⟩,⟨(R (R Z2777 u22 22) u38 38),Z6128,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3642,(R Z6707 u116 116),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3704,Z6970,(R u1 Z8 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z4741 u72 72),(R Z7694 u116 116),(R (R Z887 u20 20) u22 22)⟩,⟨(R u40 Z2036 40),(R Z5538 u96 96),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u49 Z2927 49),Z6168,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3884,(R Z7117 u92 92),(R u65 Z238 65)⟩,⟨Z1296,(R Z4881 u72 72),(R Z7846 u116 116),Z1296⟩,⟨Z2241,(R (R Z5663 u38 38) u102 102),Z2241,Z2241⟩,⟨(R Z3118 u116 116),(R Z6291 u83 83),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4156 u38 38) u102 102),(R Z7242 u82 82),(R u15 Z519 15)⟩,⟨Z1480,(R Z5018 u120 120),Z1480,Z1480⟩,⟨Z2390,(R Z5783 u120 120),Z2390,Z2390⟩,⟨(R u127 Z3250 127),(R Z6487 u92 92),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z706,(R Z4546 u96 96),(R Z7568 u92 92),Z706⟩,⟨Z1771,(R (R (R Z5162 u38 38) u102 102) u120 120),Z1771,Z1771⟩,⟨(R u113 Z2575 113),(R Z6036 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3496,(R Z6618 u116 116),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3749,Z7004,(R u65 Z29 65)⟩,⟨(R u86 Z1058 86),(R (R (R (R Z4804 u38 38) u72 72) u87 87) u102 102),(R Z7730 u116 116),(R u86 Z1058 86)⟩,⟨(R u42 Z2090 42),Z5573,(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨Z2978,(R Z6199 u82 82),Z2978,Z2978⟩⟩,⟨⟨(R u15 Z302 15),(R Z4004 u72 72),Z7140,(R u15 Z302 15)⟩,⟨Z1321,Z4911,Z1321,Z1321⟩,⟨Z2261,(R Z5709 u96 96),Z2261,Z2261⟩,⟨(R u127 Z3163 127),(R Z6338 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z568,(R Z4340 u87 87),(R (R Z7262 u82 82) u116 116),Z568⟩,⟨Z1513,(R Z5044 u120 120),Z1513,Z1513⟩,⟨(R u40 Z2465 40),(R (R Z5806 u38 38) u102 102),(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨(R u63 Z3268 63),Z6518,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4592 u38 38) u102 102),Z7626,(R u15 Z727 15)⟩,⟨Z1812,(R (R (R Z5434 u38 38) u87 87) u102 102),Z1812,Z1812⟩,⟨(R Z2670 u20 20),Z6070,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3557,Z6667,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3799,(R Z7047 u82 82),(R u65 Z68 65)⟩,⟨(R Z1153 u24 24),(R Z4836 u72 72),Z7761,(R Z1153 u24 24)⟩,⟨(R u42 Z2142 42),(R Z5603 u96 96),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R Z3017 u106 106),(R (R Z6224 u82 82) u116 116),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4046 u72 72),(R (R (R Z7176 u82 82) u83 83) u92 92),(R u65 Z434 65)⟩,⟨Z1364,Z4973,Z1364,Z1364⟩,⟨(R Z2292 u106 106),(R (R Z5729 u96 96) u120 120),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3203,Z6426,Z3203,Z3203⟩⟩,⟨⟨(R Z614 u92 92),Z4430,(R Z7331 u83 83),(R Z614 u92 92)⟩,⟨(R Z1549 u96 96),(R Z5104 u96 96),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u49 Z2519 49),(R Z5832 u120 120),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3325,Z6550,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z747 79),(R Z4637 u120 120),(R Z7651 u92 92),(R u79 Z747 79)⟩,⟨Z1846,(R (R (R Z5475 u38 38) u87 87) u102 102),Z1846,Z1846⟩,⟨(R u113 Z2738 113),Z6099,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3615,Z6688,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z187 68) 84),Z3861,Z7096,(R u84 (R u68 Z187 68) 84)⟩,⟨Z1273,(R Z4863 u72 72),Z7804,Z1273⟩,⟨Z2189,Z5630,Z2189,Z2189⟩,⟨Z3068,(R Z6256 u83 83),Z3068,Z3068⟩⟩,⟨⟨Z480,Z4114,(R (R Z7224 u82 82) u116 116),Z480⟩,⟨(R Z1415 u20 20),Z4992,(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨Z2347,(R (R Z5757 u38 38) u102 102),Z2347,Z2347⟩,⟨Z3225,(R Z6452 u92 92),Z3225,Z3225⟩⟩,⟨⟨Z671,Z4492,(R Z7391 u83 83),Z671⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5136,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2537 113),(R Z5869 u120 120),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3437,Z6579,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z766 15),(R Z4699 u120 120),(R Z7677 u92 92),(R u15 Z766 15)⟩,⟨(R Z1920 u102 102),Z5511,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u86 Z2797 86),Z6135,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3649,Z6712,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3716,(R Z6977 u92 92),(R u1 Z16 1)⟩,⟨Z935,(R Z4747 u72 72),Z7707,Z935⟩,⟨(R u40 Z2040 40),(R (R Z5542 u38 38) u102 102),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u113 Z2943 113),(R Z6176 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z249,(R (R Z3939 u38 38) u102 102),Z7124,Z249⟩,⟨Z1300,(R Z4893 u72 72),(R Z7852 u116 116),Z1300⟩,⟨(R u42 Z2245 42),(R (R Z5675 u38 38) u102 102),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R (R Z3122 u92 92) u116 116),Z6306,(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z531 15),Z4170,(R Z7246 u82 82),(R u15 Z531 15)⟩,⟨Z1495,(R (R Z5024 u38 38) u102 102),Z1495,Z1495⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z5787 u120 120),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3254 127),(R Z6492 u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z712,(R (R Z4556 u38 38) u102 102),(R (R Z7575 u92 92) u116 116),Z712⟩,⟨Z1786,Z5178,Z1786,Z1786⟩,⟨(R u49 Z2597 49),Z6043,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3505,Z6626,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3760,Z7030,(R u65 Z34 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z4815 u72 72) u96 96),(R Z7738 u116 116),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2122,(R Z5581 u120 120),Z2122,Z2122⟩,⟨Z2992,(R Z6204 u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z320 15),(R (R (R Z4014 u38 38) u72 72) u102 102),Z7158,(R u15 Z320 15)⟩,⟨(R (R Z1336 u82 82) u92 92),(R Z4953 u87 87),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨Z2274,(R (R Z5714 u96 96) u120 120),Z2274,Z2274⟩,⟨Z3175,Z6346,Z3175,Z3175⟩⟩,⟨⟨(R Z587 u4 4),(R Z4378 u96 96),(R Z7278 u82 82),(R Z587 u4 4)⟩,⟨(R Z1522 u22 22),Z5049,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2499,(R (R Z5810 u38 38) u102 102),Z2499,Z2499⟩,⟨(R u63 Z3272 63),Z6526,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4604 u38 38) u102 102),(R Z7638 u92 92),(R u15 Z732 15)⟩,⟨Z1817,(R Z5441 u87 87),Z1817,Z1817⟩,⟨Z2700,Z6080,Z2700,Z2700⟩,⟨Z3572,Z6671,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3813,(R Z7051 u82 82),(R u1 Z104 1)⟩,⟨Z1241,(R Z4848 u72 72),(R Z7767 u116 116),Z1241⟩,⟨(R u42 Z2146 42),(R Z5607 u96 96),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u63 Z3031 63),(R Z6230 u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4074,(R (R Z7187 u82 82) u83 83),(R u65 Z446 65)⟩,⟨(R Z1390 u92 92),Z4978,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2316,(R Z5741 u96 96),Z2316,Z2316⟩,⟨Z3211,Z6436,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z630 15),Z4448,(R (R (R Z7340 u83 83) u92 92) u116 116),(R u15 Z630 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5111,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2525 113),(R Z5854 u120 120),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3372,Z6556,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z751 79),Z4676,(R Z7658 u92 92),(R u79 Z751 79)⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R (R Z5480 u38 38) u87 87) u102 102),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u113 Z2745 113),(R Z6104 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3619,Z6696,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3866,Z7102,(R u1 Z199 1)⟩,⟨Z1283,(R Z4867 u72 72),Z7814,Z1283⟩,⟨Z2214,Z5645,Z2214,Z2214⟩,⟨Z3086,(R Z6264 u83 83),Z3086,Z3086⟩⟩,⟨⟨Z496,Z4134,(R (R Z7228 u82 82) u92 92),Z496⟩,⟨Z1447,(R Z5002 u96 96),Z1447,Z1447⟩,⟨Z2352,Z5762,Z2352,Z2352⟩,⟨Z3229,(R Z6459 u92 92),Z3229,Z3229⟩⟩,⟨⟨Z689,(R Z4502 u120 120),(R Z7423 u92 92),Z689⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5144 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2542 49),(R Z5907 u92 92),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3454,Z6588,Z3454,Z3454⟩⟩,⟨⟨(R u79 Z788 79),Z4708,(R Z7681 u92 92),(R u79 Z788 79)⟩,⟨(R u40 Z1978 40),(R Z5518 u120 120),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u63 Z2826 63),Z6148,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3665,Z6890,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3724,(R Z6981 u92 92),(R u65 Z21 65)⟩,⟨(R Z941 u20 20),(R Z4754 u72 72),(R Z7720 u116 116),(R Z941 u20 20)⟩,⟨(R u40 Z2050 40),(R (R Z5551 u38 38) u102 102),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u113 Z2953 113),(R (R Z6188 u82 82) u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z3978 u72 72),Z7128,(R (R Z270 u22 22) u38 38)⟩,⟨Z1304,(R (R Z4898 u72 72) u120 120),Z1304,Z1304⟩,⟨Z2250,(R (R Z5679 u38 38) u102 102),Z2250,Z2250⟩,⟨(R u63 Z3128 63),Z6314,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4180 u120 120),(R Z7251 u82 82),(R u79 Z545 79)⟩,⟨Z1500,(R (R Z5028 u38 38) u102 102),Z1500,Z1500⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5792 u38 38) u102 102),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3258 127),Z6499,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z717,Z4572,Z7582,Z717⟩,⟨Z1791,Z5186,Z1791,Z1791⟩,⟨(R u113 Z2632 113),(R Z6056 u92 92),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3524,Z6655,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3765,Z7036,(R u1 Z42 1)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z4822 u72 72),Z7747,(R u88 (R u86 Z1116 86) 88)⟩,⟨(R Z2133 u106 106),(R (R Z5589 u38 38) u102 102),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3004,(R Z6214 u82 82),Z3004,Z3004⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),(R Z4028 u72 72),Z7162,(R (R Z374 u4 4) u24 24)⟩,⟨Z1341,(R Z4960 u87 87),Z1341,Z1341⟩,⟨Z2278,(R (R (R Z5719 u38 38) u96 96) u102 102),Z2278,Z2278⟩,⟨Z3195,Z6406,Z3195,Z3195⟩⟩,⟨⟨(R Z591 u4 4),Z4398,(R Z7283 u82 82),(R Z591 u4 4)⟩,⟨Z1533,(R Z5054 u120 120),Z1533,Z1533⟩,⟨(R Z2504 u104 104),(R (R (R Z5814 u38 38) u102 102) u120 120),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3293 127),Z6535,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z737 15),(R (R (R Z4612 u38 38) u102 102) u120 120),(R Z7642 u92 92),(R u15 Z737 15)⟩,⟨Z1821,(R (R (R (R Z5455 u38 38) u87 87) u96 96) u102 102),Z1821,Z1821⟩,⟨(R u49 Z2707 49),Z6086,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3585,(R Z6678 u116 116),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3823,(R Z7063 u83 83),(R u65 Z127 65)⟩,⟨Z1257,(R (R Z4854 u72 72) u96 96),Z7783,Z1257⟩,⟨(R u42 Z2150 42),Z5613,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u127 Z3049 127),(R Z6242 u83 83),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4086 u38 38) u102 102),(R Z7192 u82 82),(R u65 Z452 65)⟩,⟨Z1398,(R (R Z4982 u38 38) u102 102),Z1398,Z1398⟩,⟨Z2328,(R (R Z5747 u96 96) u120 120),Z2328,Z2328⟩,⟨Z3216,Z6443,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z646 79),(R Z4458 u120 120),(R Z7356 u83 83),(R u79 Z646 79)⟩,⟨Z1619,(R Z5116 u96 96),Z1619,Z1619⟩,⟨(R u113 Z2529 113),Z5858,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3393,Z6562,Z3393,Z3393⟩⟩,⟨⟨(R u79 Z757 79),Z4686,(R Z7663 u92 92),(R u79 Z757 79)⟩,⟨(R Z1894 u38 38),(R Z5497 u87 87),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2764,Z6118,Z2764,Z2764⟩,⟨Z3635,(R Z6702 u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3875,(R Z7107 u92 92),(R u1 Z213 1)⟩,⟨Z1288,(R (R (R Z4872 u38 38) u72 72) u102 102),Z7835,Z1288⟩,⟨Z2223,Z5652,Z2223,Z2223⟩,⟨Z3092,(R Z6276 u83 83),Z3092,Z3092⟩⟩,⟨⟨Z506,Z4142,(R (R Z7233 u82 82) u92 92),Z506⟩,⟨Z1464,(R Z5007 u96 96),Z1464,Z1464⟩,⟨(R u42 Z2360 42),Z5774,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u63 Z3237 63),(R Z6472 u92 92),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z693,Z4512,(R (R Z7431 u92 92) u116 116),Z693⟩,⟨(R Z1735 u38 38),(R (R Z5148 u38 38) u102 102),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2546 49),Z5935,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3460,Z6595,Z3460,Z3460⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4722 u120 120),(R (R Z7685 u92 92) u116 116),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2019,Z5522,Z2019,Z2019⟩,⟨Z2860,Z6156,Z2860,Z2860⟩,⟨Z3689,(R Z6904 u82 82),Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3697,(R Z6912 u82 82),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4737 u72 72),Z7691,(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2028 u104 104),(R Z5532 u96 96),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2912,Z6164,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z232 65),Z3881,(R Z7114 u92 92),(R u65 Z232 65)⟩,⟨Z1293,(R Z4878 u72 72),(R Z7843 u116 116),Z1293⟩,⟨Z2237,(R (R Z5660 u96 96) u120 120),Z2237,Z2237⟩,⟨Z3097,(R Z6287 u83 83),Z3097,Z3097⟩⟩,⟨⟨(R Z511 u106 106),(R (R Z4153 u38 38) u102 102),(R Z7238 u82 82),(R Z511 u106 106)⟩,⟨Z1471,Z5015,Z1471,Z1471⟩,⟨Z2377,(R Z5780 u120 120),Z2377,Z2377⟩,⟨(R u63 Z3247 63),(R (R Z6482 u92 92) u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z702,(R Z4532 u96 96),(R Z7480 u116 116),Z702⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5159 u38 38) u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u49 Z2551 49),Z6032,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3491,Z6611,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3739,(R Z6998 u116 116),(R u65 Z26 65)⟩,⟨(R Z1046 u22 22),(R (R Z4765 u72 72) u120 120),Z7726,(R Z1046 u22 22)⟩,⟨(R u42 Z2086 42),(R (R Z5557 u38 38) u102 102),(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨Z2965,(R Z6195 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u86 Z290 86),(R Z3998 u72 72),Z7135,(R u86 Z290 86)⟩,⟨Z1311,(R Z4906 u87 87),Z1311,Z1311⟩,⟨(R u42 Z2256 42),(R Z5706 u120 120),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u127 Z3153 127),Z6332,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4320 u87 87),(R Z7256 u82 82),(R u79 Z557 79)⟩,⟨Z1507,Z5034,Z1507,Z1507⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5803 u38 38) u102 102),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3265 63),Z6511,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z722,Z4586,Z7596,Z722⟩,⟨Z1808,(R Z5430 u87 87),Z1808,Z1808⟩,⟨Z2664,Z6066,Z2664,Z2664⟩,⟨Z3543,(R Z6662 u116 116),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3793,(R Z7042 u82 82),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1141,(R Z4832 u72 72),Z7758,Z1141⟩,⟨(R u42 Z2139 42),(R (R (R Z5599 u38 38) u96 96) u102 102),(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R Z3014 u106 106),(R Z6220 u82 82),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4038 u72 72) u120 120),Z7169,(R u1 Z423 1)⟩,⟨Z1355,(R Z4968 u96 96),Z1355,Z1355⟩,⟨(R Z2289 u106 106),(R (R (R Z5724 u38 38) u96 96) u102 102),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3200,Z6412,Z3200,Z3200⟩⟩,⟨⟨Z604,Z4419,(R (R Z7290 u82 82) u116 116),Z604⟩,⟨(R u86 Z1544 86),(R Z5100 u87 87),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u49 Z2514 49),Z5827,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3320,Z6546,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z744 79),Z4628,(R Z7648 u92 92),(R u79 Z744 79)⟩,⟨(R u40 Z1830 40),(R Z5469 u87 87),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2731 113),Z6094,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3602,Z6684,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),Z3858,Z7076,(R u84 (R u68 Z181 68) 84)⟩,⟨Z1265,(R (R (R Z4859 u38 38) u72 72) u102 102),Z7793,Z1265⟩,⟨(R u42 Z2155 42),(R (R (R Z5622 u38 38) u102 102) u120 120),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u127 Z3061 127),(R Z6251 u83 83),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u42 Z472 42),Z4102,(R Z7217 u82 82),(R u42 Z472 42)⟩,⟨Z1407,(R Z4988 u120 120),Z1407,Z1407⟩,⟨Z2343,(R (R Z5753 u38 38) u102 102),Z2343,Z2343⟩,⟨Z3222,Z6448,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4478 u38 38) u102 102),(R Z7369 u83 83),(R u79 Z658 79)⟩,⟨(R Z1631 u24 24),(R (R Z5129 u38 38) u102 102),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2534 113),Z5865,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3432,Z6568,Z3432,Z3432⟩⟩,⟨⟨(R u15 Z763 15),Z4696,(R Z7674 u92 92),(R u15 Z763 15)⟩,⟨Z1913,(R Z5508 u87 87),Z1913,Z1913⟩,⟨(R (R Z2778 u22 22) u38 38),Z6130,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3644,(R Z6708 u116 116),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3706,(R Z6971 u92 92),(R u1 Z9 1)⟩,⟨(R Z888 u20 20),(R (R (R Z4742 u38 38) u72 72) u102 102),Z7696,(R Z888 u20 20)⟩,⟨(R u40 Z2037 40),(R (R Z5539 u96 96) u120 120),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u49 Z2930 49),(R (R Z6170 u82 82) u83 83),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3885,Z7118,(R u65 Z239 65)⟩,⟨Z1297,(R Z4889 u72 72),(R Z7847 u116 116),Z1297⟩,⟨Z2242,Z5667,Z2242,Z2242⟩,⟨(R (R Z3119 u92 92) u116 116),(R Z6292 u83 83),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z524 15),Z4160,(R Z7243 u82 82),(R u15 Z524 15)⟩,⟨Z1491,Z5019,Z1491,Z1491⟩,⟨(R (R Z2395 u102 102) u106 106),Z5784,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u127 Z3251 127),(R Z6488 u92 92),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z708,(R Z4550 u96 96),(R Z7569 u92 92),Z708⟩,⟨Z1772,(R (R Z5163 u38 38) u102 102),Z1772,Z1772⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6038 u83 83),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3498,(R Z6619 u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,Z7023,(R u65 Z30 65)⟩,⟨(R u86 Z1059 86),(R (R Z4809 u72 72) u87 87),(R Z7731 u116 116),(R u86 Z1059 86)⟩,⟨(R u42 Z2093 42),Z5576,(R u42 Z2093 42),(R u42 Z2093 42)⟩,⟨(R u42 Z2981 42),(R Z6200 u82 82),(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4006 u72 72) u96 96),(R Z7142 u116 116),(R u15 Z305 15)⟩,⟨Z1324,(R (R Z4912 u38 38) u102 102),Z1324,Z1324⟩,⟨Z2262,(R Z5711 u96 96),Z2262,Z2262⟩,⟨(R u127 Z3164 127),(R Z6339 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z577,Z4370,(R Z7264 u82 82),Z577⟩,⟨Z1516,Z5045,Z1516,Z1516⟩,⟨Z2477,(R (R Z5807 u38 38) u102 102),Z2477,Z2477⟩,⟨(R u63 Z3269 63),(R Z6522 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4597 u38 38) u102 102),(R Z7631 u116 116),(R u15 Z728 15)⟩,⟨Z1813,(R Z5437 u87 87),Z1813,Z1813⟩,⟨(R Z2671 u20 20),Z6071,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3559,Z6668,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3800,(R Z7048 u82 82),(R u65 Z70 65)⟩,⟨(R Z1154 u24 24),(R (R Z4838 u72 72) u96 96),Z7762,(R Z1154 u24 24)⟩,⟨(R u42 Z2143 42),(R Z5604 u96 96),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z3018,(R Z6226 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z437 65),(R Z4048 u72 72),(R (R Z7177 u82 82) u83 83),(R u65 Z437 65)⟩,⟨Z1383,Z4975,Z1383,Z1383⟩,⟨(R Z2294 u106 106),(R Z5730 u96 96),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3208,Z6430,Z3208,Z3208⟩⟩,⟨⟨Z618,(R (R Z4434 u38 38) u102 102),(R (R Z7332 u83 83) u92 92),Z618⟩,⟨Z1553,Z5105,Z1553,Z1553⟩,⟨(R u49 Z2521 49),Z5833,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3326,Z6551,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z748 79),(R Z4640 u120 120),(R Z7652 u92 92),(R u79 Z748 79)⟩,⟨(R u68 Z1848 68),(R (R (R Z5477 u38 38) u87 87) u102 102),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u113 Z2739 113),Z6100,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3616,(R Z6691 u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),Z3862,Z7097,(R (R u68 Z189 68) u72 72)⟩,⟨Z1274,(R Z4864 u72 72),Z7807,Z1274⟩,⟨Z2191,Z5638,Z2191,Z2191⟩,⟨Z3071,(R Z6258 u83 83),Z3071,Z3071⟩⟩,⟨⟨Z486,Z4116,(R Z7225 u82 82),Z486⟩,⟨(R Z1416 u20 20),(R (R Z4993 u38 38) u102 102),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨Z2348,(R (R (R Z5758 u38 38) u102 102) u120 120),Z2348,Z2348⟩,⟨Z3226,(R Z6454 u92 92),Z3226,Z3226⟩⟩,⟨⟨Z682,Z4494,(R Z7397 u83 83),Z682⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5137,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2538 113),(R Z5872 u120 120),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3439,Z6583,Z3439,Z3439⟩⟩,⟨⟨(R u15 Z767 15),(R Z4700 u120 120),(R Z7678 u92 92),(R u15 Z767 15)⟩,⟨(R Z1922 u102 102),(R (R Z5512 u38 38) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2800 u102 102) u120 120),Z6136,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3651,(R Z6884 u82 82),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3718,(R Z6978 u92 92),(R u1 Z18 1)⟩,⟨Z936,(R (R Z4748 u72 72) u120 120),(R Z7709 u116 116),Z936⟩,⟨(R u40 Z2047 40),Z5547,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u113 Z2946 113),(R Z6182 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z258,(R Z3963 u120 120),(R Z7125 u116 116),Z258⟩,⟨Z1301,(R Z4894 u72 72),Z1301,Z1301⟩,⟨(R u42 Z2246 42),(R (R Z5676 u38 38) u102 102),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R (R Z3123 u92 92) u116 116),Z6310,(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R u79 Z539 79),Z4172,(R Z7247 u82 82),(R u79 Z539 79)⟩,⟨Z1496,(R (R Z5025 u38 38) u102 102),Z1496,Z1496⟩,⟨(R (R Z2400 u102 102) u106 106),Z5788,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3255 127),Z6494,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z714,Z4560,(R Z7576 u92 92),Z714⟩,⟨Z1787,Z5181,Z1787,Z1787⟩,⟨(R u49 Z2598 49),Z6050,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3506,Z6627,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z35,Z3762,(R Z7031 u116 116),Z35⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4816 u72 72),Z7740,(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2125,Z5583,Z2125,Z2125⟩,⟨Z2995,(R Z6210 u82 82),Z2995,Z2995⟩⟩,⟨⟨(R u79 Z341 79),(R (R (R Z4016 u38 38) u72 72) u102 102),Z7159,(R u79 Z341 79)⟩,⟨(R (R Z1338 u82 82) u92 92),(R (R Z4955 u87 87) u96 96),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2275,(R Z5715 u96 96),Z2275,Z2275⟩,⟨Z3177,(R Z6402 u92 92),Z3177,Z3177⟩⟩,⟨⟨Z588,(R (R Z4386 u38 38) u102 102),(R Z7279 u82 82),Z588⟩,⟨(R Z1525 u22 22),Z5050,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R Z2501 u104 104),(R (R (R Z5811 u38 38) u102 102) u120 120),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u63 Z3273 63),Z6527,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z733 15),(R (R Z4606 u38 38) u102 102),(R Z7639 u92 92),(R u15 Z733 15)⟩,⟨Z1818,(R Z5442 u87 87),Z1818,Z1818⟩,⟨(R u49 Z2701 49),Z6082,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3575,Z6672,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3814,(R Z7052 u82 82),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1242,(R (R Z4849 u72 72) u96 96),Z7768,Z1242⟩,⟨(R u42 Z2147 42),(R (R Z5608 u38 38) u102 102),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u63 Z3036 63),(R Z6231 u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4078 u96 96),(R Z7189 u82 82),(R u65 Z447 65)⟩,⟨(R (R Z1392 u83 83) u92 92),Z4979,(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2318,(R Z5743 u96 96),Z2318,Z2318⟩,⟨Z3212,(R Z6438 u116 116),Z3212,Z3212⟩⟩,⟨⟨(R u15 Z632 15),Z4450,(R (R Z7341 u83 83) u92 92),(R u15 Z632 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5112 u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2526 113),Z5855,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3375,(R Z6558 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z752 79),Z4680,(R Z7659 u92 92),(R u79 Z752 79)⟩,⟨Z1871,(R Z5486 u87 87),Z1871,Z1871⟩,⟨Z2750,(R Z6106 u83 83),Z2750,Z2750⟩,⟨Z3620,Z6698,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3868,(R Z7104 u116 116),(R u1 Z200 1)⟩,⟨Z1285,(R (R (R Z4868 u38 38) u72 72) u102 102),(R Z7816 u116 116),Z1285⟩,⟨Z2217,(R Z5647 u120 120),Z2217,Z2217⟩,⟨Z3087,(R Z6270 u83 83),Z3087,Z3087⟩⟩,⟨⟨Z497,Z4136,(R (R Z7229 u82 82) u92 92),Z497⟩,⟨Z1452,(R (R (R Z5003 u38 38) u96 96) u102 102),Z1452,Z1452⟩,⟨(R u42 Z2354 42),Z5763,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u63 Z3232 63),(R Z6460 u92 92),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z690,Z4506,(R Z7424 u92 92),Z690⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5145 u96 96) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2543 49),Z5911,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3455,(R Z6590 u116 116),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z791 79),(R Z4712 u120 120),(R (R Z7682 u92 92) u116 116),(R u79 Z791 79)⟩,⟨(R u40 Z1980 40),Z5519,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u127 Z2846 127),Z6150,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3666,Z6891,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3725,Z6982,(R u65 Z22 65)⟩,⟨Z1023,(R Z4756 u72 72),Z7722,Z1023⟩,⟨(R u40 (R Z2051 u38 38) 40),(R (R Z5553 u38 38) u102 102),(R u40 (R Z2051 u38 38) 40),(R u40 (R Z2051 u38 38) 40)⟩,⟨(R u113 Z2955 113),(R Z6190 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z3980 u72 72),Z7131,(R (R Z271 u22 22) u38 38)⟩,⟨Z1305,(R Z4899 u72 72),Z1305,Z1305⟩,⟨Z2252,Z5693,Z2252,Z2252⟩,⟨(R u63 Z3137 63),Z6320,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4182,(R Z7252 u82 82),(R u79 Z550 79)⟩,⟨Z1501,Z5030,Z1501,Z1501⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z5793 u38 38) u102 102) u120 120),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3259 127),Z6502,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z718,Z4574,Z7583,Z718⟩,⟨Z1796,Z5189,Z1796,Z1796⟩,⟨(R u113 Z2634 113),Z6058,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3536,Z6656,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3767,(R (R Z7037 u82 82) u83 83),(R u1 Z43 1)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R (R Z4823 u72 72) u120 120),Z7754,(R u88 (R u86 Z1117 86) 88)⟩,⟨(R Z2134 u106 106),(R Z5595 u120 120),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3006,(R Z6215 u82 82),Z3006,Z3006⟩⟩,⟨⟨Z406,(R Z4030 u72 72),Z7163,Z406⟩,⟨Z1343,(R Z4961 u87 87),Z1343,Z1343⟩,⟨Z2285,(R (R (R Z5720 u38 38) u96 96) u102 102),Z2285,Z2285⟩,⟨Z3196,Z6407,Z3196,Z3196⟩⟩,⟨⟨(R u68 Z593 68),Z4400,(R (R Z7284 u82 82) u116 116),(R u68 Z593 68)⟩,⟨(R u86 Z1534 86),(R Z5089 u87 87),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R Z2505 u104 104),(R (R (R Z5815 u38 38) u102 102) u120 120),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3296 127),Z6536,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4614 u38 38) u102 102),(R Z7643 u92 92),(R u15 Z739 15)⟩,⟨(R u40 Z1823 40),(R (R Z5462 u87 87) u96 96),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u49 Z2713 49),Z6088,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3589,(R Z6679 u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3829,(R Z7067 u83 83),(R u65 Z129 65)⟩,⟨Z1259,(R (R Z4855 u72 72) u96 96),Z7786,Z1259⟩,⟨(R u42 Z2151 42),Z5615,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u127 Z3050 127),(R Z6244 u83 83),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z455,(R (R Z4088 u38 38) u102 102),(R Z7197 u82 82),Z455⟩,⟨Z1400,Z4983,Z1400,Z1400⟩,⟨Z2329,(R Z5748 u96 96),Z2329,Z2329⟩,⟨Z3217,Z6444,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z647 79),(R Z4460 u120 120),(R Z7357 u83 83),(R u79 Z647 79)⟩,⟨(R Z1627 u24 24),(R (R Z5118 u38 38) u102 102),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2530 113),(R Z5861 u120 120),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3395,Z6563,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z759 15),Z4688,(R (R Z7664 u92 92) u116 116),(R u15 Z759 15)⟩,⟨(R Z1896 u38 38),(R Z5498 u87 87),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2774 u38 38),Z6120,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3637,(R Z6703 u116 116),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3876,(R Z7108 u92 92),(R u65 Z221 65)⟩,⟨Z1289,(R (R (R (R Z4873 u38 38) u72 72) u102 102) u120 120),Z7836,Z1289⟩,⟨Z2224,(R Z5653 u96 96),Z2224,Z2224⟩,⟨Z3093,(R Z6278 u83 83),Z3093,Z3093⟩⟩,⟨⟨(R Z507 u106 106),Z4144,(R (R Z7234 u82 82) u92 92),(R Z507 u106 106)⟩,⟨Z1465,(R Z5008 u96 96),Z1465,Z1465⟩,⟨(R u42 Z2361 42),Z5775,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u63 Z3239 63),(R Z6474 u92 92),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z694,(R Z4514 u96 96),(R Z7433 u92 92),Z694⟩,⟨(R (R Z1759 u102 102) u106 106),Z5151,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u49 Z2547 49),(R Z5943 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3465,Z6599,Z3465,Z3465⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4726 u120 120),(R (R Z7686 u92 92) u116 116),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2022,(R (R Z5523 u38 38) u102 102),Z2022,Z2022⟩,⟨Z2870,(R Z6158 u116 116),Z2870,Z2870⟩,⟨Z3690,(R (R Z6905 u82 82) u92 92),Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3701,(R Z6916 u82 82),(R u1 Z5 1)⟩,⟨(R (R Z885 u20 20) u22 22),(R Z4738 u72 72),Z7692,(R (R Z885 u20 20) u22 22)⟩,⟨Z2029,(R (R (R Z5533 u38 38) u96 96) u102 102),Z2029,Z2029⟩,⟨(R u49 Z2920 49),Z6166,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3882,(R (R Z7115 u92 92) u116 116),(R u65 Z233 65)⟩,⟨Z1294,(R Z4879 u72 72),Z7844,Z1294⟩,⟨Z2238,(R Z5661 u96 96),Z2238,Z2238⟩,⟨Z3100,(R Z6288 u83 83),Z3100,Z3100⟩⟩,⟨⟨Z512,(R (R Z4154 u38 38) u102 102),(R Z7239 u82 82),Z512⟩,⟨Z1473,Z5016,Z1473,Z1473⟩,⟨Z2378,Z5781,Z2378,Z2378⟩,⟨(R u127 Z3248 127),(R (R Z6483 u92 92) u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z703,(R Z4534 u96 96),Z7482,Z703⟩,⟨Z1765,(R (R Z5160 u38 38) u102 102),Z1765,Z1765⟩,⟨(R u113 Z2572 113),(R Z6034 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3493,Z6612,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3741,Z6999,(R u65 Z27 65)⟩,⟨(R Z1048 u22 22),(R Z4767 u72 72),(R Z7727 u116 116),(R Z1048 u22 22)⟩,⟨(R u42 Z2087 42),(R (R Z5558 u38 38) u102 102),(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R u42 Z2971 42),(R Z6196 u82 82),(R u42 Z2971 42),(R u42 Z2971 42)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4000 u72 72),Z7136,(R (R Z295 u72 72) u102 102)⟩,⟨Z1314,Z4907,Z1314,Z1314⟩,⟨(R u42 Z2257 42),Z5707,(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨(R u127 Z3154 127),Z6334,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z562,(R (R (R Z4334 u38 38) u87 87) u102 102),(R Z7259 u82 82),Z562⟩,⟨Z1510,Z5042,Z1510,Z1510⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z5804 u38 38) u102 102) u120 120),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3266 63),Z6514,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z723,Z4588,Z7604,Z723⟩,⟨Z1809,(R (R Z5432 u87 87) u96 96),Z1809,Z1809⟩,⟨Z2668,Z6067,Z2668,Z2668⟩,⟨Z3553,(R Z6663 u116 116),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3794,(R Z7043 u82 82),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1142,(R Z4834 u72 72),Z7759,Z1142⟩,⟨(R u42 Z2140 42),(R Z5600 u96 96),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R Z3015 u106 106),(R (R Z6222 u82 82) u116 116),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4040 u72 72) u120 120),(R Z7171 u116 116),(R u1 Z424 1)⟩,⟨Z1356,Z4969,Z1356,Z1356⟩,⟨(R Z2290 u106 106),(R Z5726 u96 96),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3201,Z6414,Z3201,Z3201⟩⟩,⟨⟨(R u68 Z606 68),Z4422,(R (R Z7291 u82 82) u116 116),(R u68 Z606 68)⟩,⟨Z1545,Z5102,Z1545,Z1545⟩,⟨(R u49 Z2515 49),Z5828,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3321,Z6547,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z745 79),Z4632,(R (R Z7649 u92 92) u116 116),(R u79 Z745 79)⟩,⟨Z1832,(R Z5471 u87 87),Z1832,Z1832⟩,⟨(R u113 Z2732 113),Z6095,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3613,Z6686,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z182 68),Z3859,Z7081,(R u68 Z182 68)⟩,⟨Z1267,(R Z4860 u72 72),(R Z7795 u116 116),Z1267⟩,⟨(R u42 Z2156 42),(R (R Z5623 u38 38) u102 102),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u127 Z3062 127),(R Z6254 u83 83),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u42 Z475 42),Z4108,(R Z7222 u82 82),(R u42 Z475 42)⟩,⟨Z1410,Z4989,Z1410,Z1410⟩,⟨Z2344,(R (R Z5755 u38 38) u102 102),Z2344,Z2344⟩,⟨Z3223,(R Z6450 u92 92),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4480 u38 38) u102 102),(R (R Z7389 u83 83) u116 116),(R u79 Z659 79)⟩,⟨Z1659,Z5134,Z1659,Z1659⟩,⟨(R u113 Z2535 113),(R Z5866 u120 120),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3433,Z6571,Z3433,Z3433⟩⟩,⟨⟨(R u15 Z764 15),(R Z4697 u120 120),(R (R Z7675 u92 92) u116 116),(R u15 Z764 15)⟩,⟨(R Z1918 u102 102),Z5509,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6131,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3645,Z6710,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3708,(R Z6972 u92 92),(R u1 Z11 1)⟩,⟨(R Z889 u22 22),(R Z4743 u72 72),Z7700,(R Z889 u22 22)⟩,⟨(R u40 Z2038 40),(R Z5540 u96 96),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u49 Z2932 49),(R (R Z6172 u82 82) u83 83),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z244,Z3886,Z7119,Z244⟩,⟨Z1298,(R Z4890 u72 72),Z7848,Z1298⟩,⟨(R u42 Z2243 42),Z5671,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R Z3120 u92 92),Z6298,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u15 Z525 15),Z4166,(R Z7244 u82 82),(R u15 Z525 15)⟩,⟨Z1492,(R (R Z5021 u38 38) u102 102),Z1492,Z1492⟩,⟨(R (R Z2396 u102 102) u106 106),Z5785,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u127 Z3252 127),(R Z6490 u92 92),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z709,(R (R Z4554 u38 38) u102 102),(R Z7573 u92 92),Z709⟩,⟨Z1773,(R (R Z5164 u38 38) u102 102),Z1773,Z1773⟩,⟨Z2594,(R Z6040 u83 83),Z2594,Z2594⟩,⟨Z3500,(R Z6620 u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3758,(R Z7028 u116 116),(R u65 Z31 65)⟩,⟨(R Z1075 u87 87),(R (R Z4812 u72 72) u87 87),Z7733,(R Z1075 u87 87)⟩,⟨Z2109,Z5577,Z2109,Z2109⟩,⟨(R u42 Z2984 42),(R Z6202 u82 82),(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4010 u72 72),Z7144,(R u15 Z308 15)⟩,⟨Z1333,Z4917,Z1333,Z1333⟩,⟨Z2267,(R Z5712 u96 96),Z2267,Z2267⟩,⟨(R u127 Z3165 127),(R Z6340 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z581,Z4374,(R Z7267 u82 82),Z581⟩,⟨Z1519,Z5047,Z1519,Z1519⟩,⟨Z2492,(R (R (R Z5808 u38 38) u102 102) u120 120),Z2492,Z2492⟩,⟨(R u63 Z3270 63),(R Z6523 u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4600 u38 38) u102 102),Z7632,(R u15 Z730 15)⟩,⟨Z1814,(R Z5438 u87 87),Z1814,Z1814⟩,⟨(R Z2672 u20 20),Z6078,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3561,Z6669,Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z88,Z3810,(R Z7049 u82 82),Z88⟩,⟨Z1235,(R Z4839 u72 72),Z7765,Z1235⟩,⟨(R u42 Z2144 42),(R (R Z5605 u96 96) u120 120),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u63 Z3024 63),(R Z6227 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4052,(R (R Z7178 u82 82) u83 83),(R u65 Z440 65)⟩,⟨(R (R Z1388 u83 83) u92 92),(R Z4976 u120 120),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2295,(R Z5738 u96 96),Z2295,Z2295⟩,⟨Z3209,Z6431,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4436 u38 38) u102 102),(R (R Z7333 u83 83) u92 92),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5106 u38 38) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2522 49),(R Z5835 u120 120),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3327,Z6552,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z749 79),Z4648,(R Z7655 u92 92),(R u79 Z749 79)⟩,⟨(R u68 Z1853 68),(R (R (R (R Z5478 u38 38) u87 87) u102 102) u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u113 Z2743 113),(R Z6102 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3617,(R Z6692 u116 116),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z194,Z3863,Z7098,Z194⟩,⟨Z1280,(R (R Z4865 u72 72) u120 120),(R Z7809 u116 116),Z1280⟩,⟨Z2211,Z5643,Z2211,Z2211⟩,⟨Z3080,(R Z6260 u83 83),Z3080,Z3080⟩⟩,⟨⟨Z488,Z4118,(R Z7226 u82 82),Z488⟩,⟨(R Z1418 u20 20),Z4997,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u42 Z2349 42),(R (R Z5759 u38 38) u102 102),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3227,(R Z6455 u92 92),Z3227,Z3227⟩⟩,⟨⟨Z685,Z4498,(R Z7411 u92 92),Z685⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5138 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2540 113),(R Z5891 u83 83),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3451,Z6584,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z768 15),Z4702,(R (R Z7679 u92 92) u116 116),(R u15 Z768 15)⟩,⟨Z1923,Z5515,Z1923,Z1923⟩,⟨Z2806,Z6140,Z2806,Z2806⟩,⟨Z3661,Z6888,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3719,(R (R Z6979 u92 92) u116 116),(R u65 Z19 65)⟩,⟨(R Z939 u20 20),(R Z4749 u72 72),Z7718,(R Z939 u20 20)⟩,⟨(R u40 Z2048 40),(R Z5548 u120 120),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u113 Z2947 113),(R Z6184 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z268 u22 22),(R Z3974 u72 72),Z7126,(R Z268 u22 22)⟩,⟨Z1302,(R Z4896 u72 72),Z1302,Z1302⟩,⟨Z2248,(R (R (R Z5677 u38 38) u102 102) u120 120),Z2248,Z2248⟩,⟨Z3124,Z6311,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z543 79),Z4176,(R Z7248 u82 82),(R u79 Z543 79)⟩,⟨Z1497,(R (R (R Z5026 u38 38) u102 102) u120 120),Z1497,Z1497⟩,⟨Z2401,(R (R Z5790 u38 38) u102 102),Z2401,Z2401⟩,⟨(R u127 Z3256 127),Z6495,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z715,Z4568,(R Z7577 u92 92),Z715⟩,⟨Z1788,Z5183,Z1788,Z1788⟩,⟨(R u49 Z2609 49),Z6052,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3517,Z6628,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3763,Z7033,(R u1 Z40 1)⟩,⟨(R u86 Z1110 86),(R (R (R Z4817 u38 38) u72 72) u102 102),Z7743,(R u86 Z1110 86)⟩,⟨(R Z2130 u106 106),(R Z5587 u96 96),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2998,(R Z6211 u82 82),Z2998,Z2998⟩⟩,⟨⟨(R u79 Z344 79),(R Z4020 u72 72),(R Z7160 u116 116),(R u79 Z344 79)⟩,⟨(R Z1339 u82 82),(R Z4956 u87 87),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2276,(R Z5716 u96 96),Z2276,Z2276⟩,⟨Z3190,(R Z6403 u92 92),Z3190,Z3190⟩⟩,⟨⟨(R Z589 u4 4),(R (R Z4388 u38 38) u102 102),(R Z7281 u82 82),(R Z589 u4 4)⟩,⟨(R u86 Z1531 86),(R Z5051 u120 120),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R Z2502 u104 104),(R (R Z5812 u38 38) u102 102),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u63 Z3274 63),Z6530,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4608 u38 38) u102 102),(R (R Z7640 u92 92) u116 116),(R u15 Z734 15)⟩,⟨(R u40 Z1819 40),(R (R (R Z5445 u38 38) u87 87) u102 102),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u49 Z2705 49),Z6083,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3578,Z6674,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3816,(R Z7057 u83 83),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1247,(R (R (R (R Z4850 u38 38) u72 72) u96 96) u102 102),Z7775,Z1247⟩,⟨(R u42 Z2148 42),Z5611,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u63 Z3037 63),(R Z6232 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4082,(R (R Z7190 u82 82) u92 92),(R u65 Z449 65)⟩,⟨Z1395,(R Z4980 u96 96),Z1395,Z1395⟩,⟨Z2319,(R (R Z5744 u96 96) u120 120),Z2319,Z2319⟩,⟨Z3214,(R Z6439 u116 116),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z634 15),Z4452,(R Z7343 u83 83),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5114,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2527 113),Z5856,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3378,(R Z6559 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z753 79),(R Z4682 u120 120),(R Z7661 u92 92),(R u79 Z753 79)⟩,⟨(R Z1892 u38 38),(R Z5494 u87 87),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2753,(R Z6108 u83 83),Z2753,Z2753⟩,⟨Z3632,Z6699,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3873,Z7105,(R u1 Z201 1)⟩,⟨Z1286,(R (R (R Z4870 u38 38) u72 72) u102 102),Z7833,Z1286⟩,⟨Z2218,Z5648,Z2218,Z2218⟩,⟨Z3089,(R Z6272 u83 83),Z3089,Z3089⟩⟩,⟨⟨Z499,Z4138,(R (R Z7230 u82 82) u92 92),Z499⟩,⟨Z1454,(R Z5004 u96 96),Z1454,Z1454⟩,⟨(R u42 Z2355 42),Z5764,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u63 Z3233 63),(R Z6464 u92 92),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z691,Z4510,(R Z7426 u92 92),Z691⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5146 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2544 49),Z5915,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3456,(R Z6591 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R (R Z810 u72 72) u96 96),Z4716,(R Z7683 u92 92),(R (R Z810 u72 72) u96 96)⟩,⟨Z2015,Z5520,Z2015,Z2015⟩,⟨(R u127 Z2849 127),Z6152,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3668,Z6896,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3729,(R Z6989 u116 116),(R u65 Z23 65)⟩,⟨Z1037,(R (R Z4757 u72 72) u96 96),Z7723,Z1037⟩,⟨(R u40 (R Z2052 u38 38) 40),(R (R Z5554 u38 38) u102 102),(R u40 (R Z2052 u38 38) 40),(R u40 (R Z2052 u38 38) 40)⟩,⟨(R u113 Z2956 113),(R Z6191 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z3992 u72 72) u87 87),Z7132,(R (R Z272 u22 22) u38 38)⟩,⟨Z1306,(R Z4900 u72 72),Z1306,Z1306⟩,⟨(R u42 Z2253 42),(R Z5699 u120 120),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u63 Z3140 63),Z6326,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4186,(R Z7253 u82 82),(R u79 Z551 79)⟩,⟨Z1503,Z5031,Z1503,Z1503⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5794 u38 38) u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3260 127),Z6503,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z719,Z4576,Z7584,Z719⟩,⟨Z1797,(R Z5191 u120 120),Z1797,Z1797⟩,⟨(R (R Z2645 u83 83) u116 116),Z6062,(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3538,Z6658,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3769,(R Z7038 u82 82),(R u1 Z44 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R Z4827 u72 72) u96 96),Z7755,(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2135,Z5596,Z2135,Z2135⟩,⟨Z3009,(R Z6216 u82 82),Z3009,Z3009⟩⟩,⟨⟨(R u1 Z414 1),(R Z4032 u72 72),(R Z7164 u116 116),(R u1 Z414 1)⟩,⟨Z1345,(R Z4962 u87 87),Z1345,Z1345⟩,⟨Z2286,(R (R (R Z5721 u38 38) u96 96) u102 102),Z2286,Z2286⟩,⟨Z3197,Z6408,Z3197,Z3197⟩⟩,⟨⟨Z595,Z4408,(R Z7285 u82 82),Z595⟩,⟨(R u86 Z1535 86),(R Z5092 u87 87),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2509 49),(R (R Z5816 u38 38) u102 102),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R (R Z3316 u96 96) u120 120),Z6538,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4616 u38 38) u102 102),(R Z7644 u92 92),(R u15 Z741 15)⟩,⟨(R u40 Z1824 40),(R (R (R Z5464 u38 38) u87 87) u102 102),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u49 Z2718 49),(R Z6090 u116 116),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3591,(R Z6680 u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),Z3830,Z7069,(R u84 (R u68 Z175 68) 84)⟩,⟨Z1260,(R (R (R Z4856 u72 72) u96 96) u120 120),Z7787,Z1260⟩,⟨(R u42 Z2152 42),(R (R Z5617 u38 38) u102 102),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u127 Z3051 127),(R (R Z6246 u83 83) u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z459,Z4092,(R Z7201 u82 82),Z459⟩,⟨Z1401,Z4985,Z1401,Z1401⟩,⟨Z2330,(R Z5749 u96 96),Z2330,Z2330⟩,⟨Z3218,Z6445,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z648 79),Z4466,(R (R Z7359 u83 83) u116 116),(R u79 Z648 79)⟩,⟨(R Z1628 u24 24),Z5125,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2531 113),Z5862,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3397,Z6564,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z760 15),Z4690,(R Z7665 u92 92),(R u15 Z760 15)⟩,⟨Z1897,(R Z5499 u87 87),Z1897,Z1897⟩,⟨(R Z2775 u22 22),(R Z6124 u92 92),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3639,(R Z6704 u116 116),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3878,(R Z7109 u92 92),(R u65 Z225 65)⟩,⟨Z1290,(R (R (R Z4874 u38 38) u72 72) u102 102),Z7839,Z1290⟩,⟨Z2229,(R (R (R Z5654 u38 38) u96 96) u102 102),Z2229,Z2229⟩,⟨Z3094,(R Z6280 u83 83),Z3094,Z3094⟩⟩,⟨⟨(R Z508 u106 106),(R Z4146 u96 96),(R (R (R Z7235 u82 82) u92 92) u116 116),(R Z508 u106 106)⟩,⟨Z1467,(R (R Z5009 u96 96) u120 120),Z1467,Z1467⟩,⟨Z2364,Z5777,Z2364,Z2364⟩,⟨(R u63 Z3241 63),(R Z6475 u92 92),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z695,(R (R (R Z4518 u38 38) u96 96) u102 102),Z7434,Z695⟩,⟨(R (R Z1760 u102 102) u106 106),Z5153,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u49 Z2548 49),Z5947,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3467,Z6600,Z3467,Z3467⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4728 u120 120),(R Z7687 u92 92),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2024 u104 104),Z5528,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u40 Z2871 40),(R Z6159 u116 116),(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3691,(R Z6906 u82 82),Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3703,(R Z6959 u92 92),(R u1 Z7 1)⟩,⟨(R (R Z886 u20 20) u22 22),(R (R Z4740 u72 72) u96 96),Z7693,(R (R Z886 u20 20) u22 22)⟩,⟨(R u40 Z2035 40),(R Z5536 u96 96),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u49 Z2921 49),Z6167,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3883,(R Z7116 u92 92),(R u65 Z237 65)⟩,⟨Z1295,(R (R Z4880 u72 72) u120 120),Z7845,Z1295⟩,⟨Z2240,(R Z5662 u96 96),Z2240,Z2240⟩,⟨Z3109,(R Z6290 u83 83),Z3109,Z3109⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4155 u38 38) u102 102),(R Z7240 u82 82),(R u15 Z518 15)⟩,⟨Z1478,Z5017,Z1478,Z1478⟩,⟨Z2384,Z5782,Z2384,Z2384⟩,⟨(R u127 Z3249 127),(R (R Z6484 u92 92) u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z704,(R (R Z4542 u96 96) u120 120),(R Z7567 u92 92),Z704⟩,⟨Z1770,(R (R Z5161 u38 38) u102 102),Z1770,Z1770⟩,⟨(R u113 Z2573 113),(R Z6035 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3495,Z6616,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3746,Z7000,(R u65 Z28 65)⟩,⟨(R u86 Z1057 86),(R (R Z4803 u72 72) u87 87),Z7729,(R u86 Z1057 86)⟩,⟨(R u42 Z2089 42),Z5572,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u42 Z2977 42),(R Z6198 u82 82),(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨Z300,(R Z4002 u72 72),Z7139,Z300⟩,⟨Z1320,(R Z4910 u96 96),Z1320,Z1320⟩,⟨(R u42 Z2258 42),(R (R (R Z5708 u38 38) u96 96) u102 102),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u127 Z3162 127),Z6336,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z565,(R (R (R Z4336 u38 38) u87 87) u102 102),(R Z7260 u82 82),Z565⟩,⟨Z1512,Z5043,Z1512,Z1512⟩,⟨Z2454,(R (R Z5805 u38 38) u102 102),Z2454,Z2454⟩,⟨(R u63 Z3267 63),Z6515,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4590 u38 38) u102 102),Z7611,(R u15 Z726 15)⟩,⟨Z1810,(R Z5433 u87 87),Z1810,Z1810⟩,⟨(R Z2669 u20 20),Z6068,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3555,(R Z6664 u116 116),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3795,(R Z7044 u82 82),(R u65 Z66 65)⟩,⟨(R Z1151 u24 24),(R (R Z4835 u72 72) u120 120),(R Z7760 u116 116),(R Z1151 u24 24)⟩,⟨(R u42 Z2141 42),(R Z5602 u96 96),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R Z3016 u106 106),(R (R Z6223 u82 82) u116 116),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4042 u72 72),Z7172,(R u1 Z426 1)⟩,⟨Z1361,(R (R Z4970 u38 38) u102 102),Z1361,Z1361⟩,⟨(R Z2291 u106 106),(R Z5728 u96 96),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3202,Z6418,Z3202,Z3202⟩⟩,⟨⟨(R u68 Z609 68),(R Z4426 u96 96),(R Z7292 u82 82),(R u68 Z609 68)⟩,⟨(R u86 Z1546 86),Z5103,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2518 49),(R Z5829 u120 120),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3324,Z6548,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z746 79),Z4636,(R Z7650 u92 92),(R u79 Z746 79)⟩,⟨(R u40 Z1835 40),(R Z5472 u87 87),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u113 Z2733 113),Z6098,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3614,Z6687,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),Z3860,(R Z7095 u92 92),(R u84 (R u68 Z183 68) 84)⟩,⟨Z1268,(R Z4862 u72 72),Z7796,Z1268⟩,⟨(R u42 Z2159 42),(R (R Z5624 u38 38) u102 102),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u127 Z3063 127),(R Z6255 u83 83),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u42 Z478 42),(R Z4112 u120 120),(R Z7223 u82 82),(R u42 Z478 42)⟩,⟨Z1413,(R Z4991 u96 96),Z1413,Z1413⟩,⟨Z2345,(R (R Z5756 u38 38) u102 102),Z2345,Z2345⟩,⟨Z3224,(R Z6451 u92 92),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z660 79),Z4484,(R Z7390 u83 83),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5135 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2536 113),(R Z5867 u120 120),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3434,Z6572,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z765 15),(R Z4698 u120 120),(R Z7676 u92 92),(R u15 Z765 15)⟩,⟨(R Z1919 u102 102),(R Z5510 u96 96),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u86 Z2788 86),Z6132,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3647,Z6711,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3710,(R Z6974 u92 92),(R u1 Z12 1)⟩,⟨Z934,(R Z4745 u72 72),(R Z7702 u116 116),Z934⟩,⟨(R u40 Z2039 40),(R Z5541 u96 96),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u113 Z2940 113),(R Z6174 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z247,(R (R Z3938 u38 38) u102 102),Z7123,Z247⟩,⟨Z1299,(R (R Z4891 u72 72) u120 120),(R Z7850 u116 116),Z1299⟩,⟨(R u42 Z2244 42),(R (R Z5674 u38 38) u102 102),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R (R Z3121 u92 92) u116 116),(R Z6302 u92 92),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z530 15),Z4168,(R (R Z7245 u82 82) u116 116),(R u15 Z530 15)⟩,⟨Z1494,(R (R Z5023 u38 38) u102 102),Z1494,Z1494⟩,⟨(R Z2397 u106 106),(R Z5786 u120 120),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3253 127),(R Z6491 u92 92),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z710,(R (R Z4555 u38 38) u102 102),(R Z7574 u92 92),Z710⟩,⟨Z1774,Z5166,Z1774,Z1774⟩,⟨(R u49 Z2596 49),Z6042,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3501,Z6623,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,Z7029,(R u65 Z32 65)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z4813 u72 72),Z7736,(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2121,Z5580,Z2121,Z2121⟩,⟨Z2987,(R Z6203 u82 82),Z2987,Z2987⟩⟩,⟨⟨(R u15 Z309 15),(R Z4012 u72 72),Z7146,(R u15 Z309 15)⟩,⟨(R (R Z1335 u82 82) u92 92),(R Z4918 u120 120),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨Z2273,(R Z5713 u96 96),Z2273,Z2273⟩,⟨(R u127 Z3166 127),Z6344,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z586 u4 4),Z4376,(R (R Z7269 u82 82) u116 116),(R Z586 u4 4)⟩,⟨(R Z1521 u22 22),(R Z5048 u120 120),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2493,(R (R Z5809 u38 38) u102 102),Z2493,Z2493⟩,⟨(R u63 Z3271 63),(R Z6524 u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4602 u38 38) u102 102),(R Z7633 u92 92),(R u15 Z731 15)⟩,⟨Z1815,(R Z5439 u87 87),Z1815,Z1815⟩,⟨(R Z2673 u20 20),Z6079,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3566,Z6670,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3811,(R (R Z7050 u82 82) u116 116),(R u1 Z102 1)⟩,⟨Z1236,(R (R (R Z4840 u38 38) u72 72) u102 102),(R Z7766 u116 116),Z1236⟩,⟨(R u42 Z2145 42),(R Z5606 u96 96),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u63 Z3025 63),(R Z6228 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4070,(R (R Z7183 u82 82) u83 83),(R u65 Z441 65)⟩,⟨(R (R Z1389 u83 83) u92 92),Z4977,(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2300,(R Z5739 u96 96),Z2300,Z2300⟩,⟨Z3210,Z6434,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z622 15),Z4440,(R (R Z7338 u83 83) u92 92),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5109,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2524 49),Z5853,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3328,Z6555,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z750 79),Z4674,(R (R Z7657 u92 92) u116 116),(R u79 Z750 79)⟩,⟨(R u68 Z1859 68),(R (R (R Z5479 u38 38) u87 87) u102 102),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u113 Z2744 113),(R Z6103 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3618,Z6695,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3864,Z7101,(R u1 Z195 1)⟩,⟨Z1282,(R Z4866 u72 72),Z7811,Z1282⟩,⟨Z2212,(R Z5644 u120 120),Z2212,Z2212⟩,⟨Z3085,(R Z6262 u83 83),Z3085,Z3085⟩⟩,⟨⟨Z491,(R Z4132 u87 87),(R (R Z7227 u82 82) u92 92),Z491⟩,⟨(R Z1420 u20 20),Z4998,(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨Z2351,(R (R Z5760 u38 38) u102 102),Z2351,Z2351⟩,⟨Z3228,(R Z6456 u92 92),Z3228,Z3228⟩⟩,⟨⟨Z688,Z4500,Z7422,Z688⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5139 u38 38) u96 96) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2541,Z5903,Z2541,Z2541⟩,⟨Z3452,Z6587,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z785 79),Z4706,(R Z7680 u92 92),(R u79 Z785 79)⟩,⟨Z1977,Z5517,Z1977,Z1977⟩,⟨(R u63 Z2815 63),Z6146,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3663,(R Z6889 u92 92),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,(R Z6980 u92 92),(R u65 Z20 65)⟩,⟨(R Z940 u20 20),(R (R Z4753 u72 72) u87 87),Z7719,(R Z940 u20 20)⟩,⟨(R u40 Z2049 40),Z5550,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u113 Z2952 113),(R (R Z6186 u82 82) u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z269 u38 38),(R Z3976 u72 72),Z7127,(R Z269 u38 38)⟩,⟨Z1303,(R Z4897 u72 72),Z1303,Z1303⟩,⟨Z2249,(R (R Z5678 u38 38) u102 102),Z2249,Z2249⟩,⟨(R u63 Z3127 63),Z6312,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4178 u120 120),(R Z7249 u82 82),(R u79 Z544 79)⟩,⟨Z1499,(R (R Z5027 u38 38) u102 102),Z1499,Z1499⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5791 u38 38) u102 102),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3257 127),Z6498,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z716,Z4570,Z7578,Z716⟩,⟨Z1789,(R Z5184 u120 120),Z1789,Z1789⟩,⟨(R u49 Z2610 49),(R Z6054 u92 92),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3521,Z6654,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3764,(R Z7035 u116 116),(R u1 Z41 1)⟩,⟨(R u86 Z1112 86),(R Z4820 u72 72),Z7744,(R u86 Z1112 86)⟩,⟨(R Z2131 u106 106),Z5588,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3002,(R Z6212 u82 82),Z3002,Z3002⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4026 u72 72),Z7161,(R (R Z349 u72 72) u87 87)⟩,⟨(R (R Z1340 u82 82) u92 92),(R (R (R Z4957 u38 38) u87 87) u102 102),(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨Z2277,(R (R (R Z5717 u38 38) u96 96) u102 102),Z2277,Z2277⟩,⟨Z3194,(R Z6404 u92 92),Z3194,Z3194⟩⟩,⟨⟨(R Z590 u4 4),Z4392,(R Z7282 u82 82),(R Z590 u4 4)⟩,⟨Z1532,Z5052,Z1532,Z1532⟩,⟨Z2503,(R (R Z5813 u38 38) u102 102),Z2503,Z2503⟩,⟨(R u127 Z3291 127),Z6534,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z4610 u38 38) u102 102) u120 120),(R Z7641 u92 92),(R u15 Z735 15)⟩,⟨Z1820,(R Z5453 u87 87),Z1820,Z1820⟩,⟨(R u49 Z2706 49),Z6084,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3582,Z6675,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3817,(R Z7058 u83 83),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1256,(R (R Z4851 u72 72) u96 96),Z7782,Z1256⟩,⟨(R u42 Z2149 42),Z5612,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u127 Z3045 127),(R Z6234 u83 83),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4084,(R Z7191 u82 82),(R u65 Z450 65)⟩,⟨Z1397,Z4981,Z1397,Z1397⟩,⟨Z2326,(R Z5745 u96 96),Z2326,Z2326⟩,⟨Z3215,Z6442,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z645 79),Z4456,(R Z7353 u83 83),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5115,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2528 113),(R Z5857 u120 120),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3380,(R Z6560 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z754 79),(R Z4684 u120 120),(R Z7662 u92 92),(R u79 Z754 79)⟩,⟨(R Z1893 u38 38),(R Z5495 u87 87),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2755,Z6112,Z2755,Z2755⟩,⟨Z3633,Z6700,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3874,Z7106,(R u1 Z211 1)⟩,⟨Z1287,(R (R (R Z4871 u38 38) u72 72) u102 102),(R Z7834 u116 116),Z1287⟩,⟨Z2219,(R Z5650 u120 120),Z2219,Z2219⟩,⟨Z3091,(R Z6274 u83 83),Z3091,Z3091⟩⟩,⟨⟨Z502,Z4140,(R (R Z7232 u82 82) u92 92),Z502⟩,⟨Z1455,(R Z5006 u96 96),Z1455,Z1455⟩,⟨Z2358,(R Z5765 u120 120),Z2358,Z2358⟩,⟨(R u63 Z3235 63),(R Z6470 u92 92),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z692,Z4511,(R Z7429 u92 92),Z692⟩,⟨Z1712,(R Z5147 u96 96),Z1712,Z1712⟩,⟨(R u49 Z2545 49),Z5931,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3458,(R Z6592 u116 116),Z3458,Z3458⟩⟩,⟨⟨Z811,Z4720,(R Z7684 u92 92),Z811⟩,⟨Z2016,(R Z5521 u96 96),Z2016,Z2016⟩,⟨(R (R Z2855 u87 87) u120 120),Z6155,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3670,Z6900,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,Z6996,(R u65 Z24 65)⟩,⟨Z1038,(R Z4758 u72 72),(R Z7724 u116 116),Z1038⟩,⟨Z2083,(R (R Z5555 u38 38) u102 102),Z2083,Z2083⟩,⟨(R u113 Z2958 113),(R Z6192 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z3994 u72 72),Z7133,(R (R Z273 u22 22) u38 38)⟩,⟨Z1307,(R (R Z4901 u72 72) u120 120),Z1307,Z1307⟩,⟨(R u42 Z2254 42),Z5700,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u127 Z3151 127),Z6330,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4188,(R (R Z7254 u82 82) u116 116),(R u79 Z555 79)⟩,⟨Z1504,Z5032,Z1504,Z1504⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5795 u38 38) u102 102),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3261 127),Z6504,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z720,(R Z4580 u120 120),Z7587,Z720⟩,⟨Z1798,Z5192,Z1798,Z1798⟩,⟨Z2655,Z6063,Z2655,Z2655⟩,⟨Z3540,Z6659,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3773,(R Z7040 u82 82),(R u1 Z45 1)⟩,⟨(R u86 Z1122 86),(R Z4828 u72 72),(R Z7756 u116 116),(R u86 Z1122 86)⟩,⟨(R u42 Z2137 42),Z5597,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R Z3012 u106 106),(R Z6218 u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4034 u72 72),Z7165,(R u1 Z415 1)⟩,⟨Z1349,(R Z4964 u87 87),Z1349,Z1349⟩,⟨Z2287,(R (R (R (R Z5722 u38 38) u96 96) u102 102) u120 120),Z2287,Z2287⟩,⟨Z3198,Z6410,Z3198,Z3198⟩⟩,⟨⟨(R u68 Z600 68),(R Z4410 u120 120),(R Z7286 u82 82),(R u68 Z600 68)⟩,⟨Z1536,(R Z5096 u87 87),Z1536,Z1536⟩,⟨(R u49 Z2510 49),Z5824,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3317,Z6539,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4618 u38 38) u102 102),(R Z7646 u92 92),(R u79 Z742 79)⟩,⟨Z1826,(R Z5467 u87 87),Z1826,Z1826⟩,⟨(R u49 Z2719 49),(R Z6091 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3593,Z6682,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3847,(R Z7070 u92 92),(R u68 Z176 68)⟩,⟨Z1262,(R (R Z4857 u72 72) u96 96),(R Z7788 u116 116),Z1262⟩,⟨(R u42 Z2153 42),(R (R Z5619 u38 38) u102 102),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u127 Z3056 127),(R (R Z6248 u83 83) u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u42 Z463 42),Z4098,(R (R Z7215 u82 82) u92 92),(R u42 Z463 42)⟩,⟨Z1404,Z4986,Z1404,Z1404⟩,⟨Z2338,(R (R Z5750 u96 96) u120 120),Z2338,Z2338⟩,⟨Z3220,Z6446,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z656 79),(R Z4470 u96 96),(R Z7361 u83 83),(R u79 Z656 79)⟩,⟨Z1629,(R Z5127 u96 96),Z1629,Z1629⟩,⟨(R u113 Z2532 113),(R Z5863 u120 120),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3417,Z6566,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z761 15),Z4692,(R Z7666 u92 92),(R u15 Z761 15)⟩,⟨Z1911,(R Z5504 u87 87),Z1911,Z1911⟩,⟨(R (R Z2776 u22 22) u38 38),Z6126,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3641,(R Z6706 u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3879,(R Z7112 u92 92),(R u65 Z226 65)⟩,⟨Z1291,(R (R (R Z4875 u38 38) u72 72) u102 102),(R Z7841 u116 116),Z1291⟩,⟨Z2230,(R Z5657 u96 96),Z2230,Z2230⟩,⟨Z3095,(R (R Z6282 u83 83) u116 116),Z3095,Z3095⟩⟩,⟨⟨(R Z509 u106 106),Z4150,(R (R Z7236 u82 82) u92 92),(R Z509 u106 106)⟩,⟨Z1469,(R Z5010 u96 96),Z1469,Z1469⟩,⟨(R u42 Z2367 42),Z5778,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u63 Z3242 63),(R Z6476 u92 92),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z696,(R (R (R Z4520 u38 38) u96 96) u102 102),Z7444,Z696⟩,⟨(R Z1761 u102 102),Z5156,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2549 49),Z6030,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3488,Z6608,Z3488,Z3488⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4730,Z7688,(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2025 u104 104),(R Z5529 u120 120),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u40 Z2876 40),(R Z6160 u116 116),(R u40 Z2876 40),(R u40 Z2876 40)⟩,⟨Z3694,(R Z6907 u82 82),Z3694,Z3694⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35277 ok35277)
