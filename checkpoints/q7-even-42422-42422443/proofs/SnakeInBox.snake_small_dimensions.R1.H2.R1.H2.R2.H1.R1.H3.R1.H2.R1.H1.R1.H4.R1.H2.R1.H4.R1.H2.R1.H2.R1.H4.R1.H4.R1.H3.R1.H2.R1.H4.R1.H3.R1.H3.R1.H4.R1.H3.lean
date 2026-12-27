import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1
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
private def s23162 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138549404860440) (lf 57349) (lf 57349)) (node (lf 1433647) (lf 8855301932278463594524) (lf 1433647) (lf 1433647)) (node (lf 16174948557) (lf 114362028441638) (lf 16174948557) (lf 16174948557)) (node (lf 8255266907) (lf 828743699055067156) (lf 8255266907) (lf 8255266907))) (node (node (lf 5033271307) (lf 1135009371618508858) (lf 5033271307) (lf 5033271307)) (node (lf 135802102669491) (lf 9298239976024551850036) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332555702301) (lf 1004418178912763974) (lf 53332555702301) (lf 53332555702301)) (node (lf 3408135) (lf 1044942872669356068) (lf 3408135) (lf 3408135))) (node (node (lf 29139004497941) (lf 6420169578360718196752) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564735) (lf 1135026961187078234) (lf 1564735) (lf 1564735)) (node (lf 134155989721284) (lf 9002677715489687502856) (lf 134155989721284) (lf 134155989721284)) (node (lf 3178821) (lf 7748515314347014651954) (lf 3178821) (lf 3178821))) (node (node (lf 86441664369572614215221262) (lf 864790088797028376) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 50033081294923) (lf 127558314950668) (lf 50033081294923) (lf 50033081294923)) (node (lf 1657395039200723052) (lf 1044916484389896204) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3252619) (lf 1044956073788506204) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335431) (lf 89620667432988) (lf 1335431) (lf 1335431)) (node (lf 1974465) (lf 85769960816668) (lf 1974465) (lf 1974465)) (node (lf 1728661) (lf 14966980650) (lf 1728661) (lf 1728661)) (node (lf 16980599029) (lf 936856484565254164) (lf 16980599029) (lf 16980599029))) (node (node (lf 1140973579) (lf 105564055994432) (lf 1140973579) (lf 1140973579)) (node (lf 66524816023607) (lf 8855355995265201438784) (lf 66524816023607) (lf 66524816023607)) (node (lf 1826911) (lf 122609641062482) (lf 1826911) (lf 1826911)) (node (lf 3490073) (lf 801731996492840998) (lf 3490073) (lf 3490073))) (node (node (lf 5838675991) (lf 783705506442493968) (lf 5838675991) (lf 5838675991)) (node (lf 1581217) (lf 1004384089891045384) (lf 1581217) (lf 1581217)) (node (lf 7584161895) (lf 8560036922513145774088) (lf 7584161895) (lf 7584161895)) (node (lf 3408207) (lf 882806689282687032) (lf 3408207) (lf 3408207))) (node (node (lf 4362346525) (lf 927847081589604376) (lf 4362346525) (lf 4362346525)) (node (lf 8634058124478226456770) (lf 1004413777510744084) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7718199347) (lf 114361155076108) (lf 7718199347) (lf 7718199347)) (lf 107212047671312))) (node (node (node (lf 4630683653) (lf 107214061355054) (lf 4630683653) (lf 4630683653)) (node (lf 8929061901273753084066) (lf 918829987938271278) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 65426781003847) (lf 114362028589112) (lf 65426781003847) (lf 65426781003847)) (node (lf 2105535) (lf 801731996492808228) (lf 2105535) (lf 2105535))) (node (node (lf 7600842263877932630150) (lf 1080977171206242382) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 105565532897460) (lf 1080969471739166784) (lf 105565532897460) (lf 105565532897460)) (node (lf 843843) (lf 120953527591004) (lf 843843) (lf 843843)) (node (lf 3326245) (lf 1044949473900167206) (lf 3326245) (lf 3326245))) (node (node (lf 6107144219) (lf 9298023783451228373008) (lf 6107144219) (lf 6107144219)) (node (lf 1679557) (lf 945860934235734024) (lf 1679557) (lf 1679557)) (node (lf 62129722712141) (lf 936849886690082824) (lf 62129722712141) (lf 62129722712141)) (node (lf 3539291) (lf 9003056044246666379320) (lf 3539291) (lf 3539291))) (node (node (lf 1466531) (lf 1135020364117164056) (lf 1466531) (lf 1466531)) (node (lf 12249124504285601153092) (lf 122607894986788) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16980549875) (lf 990902974870536204) (lf 16980549875) (lf 16980549875)) (lf 918823943845543952))) (node (node (node (lf 11208302727) (lf 98962489499700) (lf 11208302727) (lf 11208302727)) (node (lf 12416622771) (lf 7527136372163099492404) (lf 12416622771) (lf 12416622771)) (node (lf 138003542139035) (lf 1004418178778546244) (lf 138003542139035) (lf 138003542139035)) (node (lf 8658034753) (lf 114361155076132) (lf 8658034753) (lf 8658034753))) (node (node (lf 1543675923) (lf 10939727968) (lf 1543675923) (lf 1543675923)) (node (lf 12550840477) (lf 112158239883340) (lf 12550840477) (lf 12550840477)) (node (lf 1925283) (lf 882780298318807048) (lf 1925283) (lf 1925283)) (node (lf 3424567) (lf 114362363183146) (lf 3424567) (lf 3424567))) (node (node (lf 51129237020685) (lf 864776894657298456) (lf 51129237020685) (lf 51129237020685)) (node (lf 1712327) (lf 14965571596) (lf 1712327) (lf 1712327)) (node (lf 7449731119) (lf 990906276358357000) (lf 7449731119) (lf 7449731119)) (node (lf 3211625) (lf 9003056050843736145988) (lf 3211625) (lf 3211625))) (node (node (lf 7046750245) (lf 7084333436405832597532) (lf 7046750245) (lf 7046750245)) (node (lf 12322920488879339913230) (lf 12818677796) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 135805928259766) (lf 81366679322644) (lf 135805928259766) (lf 135805928259766)) (lf 102265520603160)))) (node (node (node (node (lf 90119) (lf 878297595318222876) (lf 90119) (lf 90119)) (node (lf 11142328850567594819598) (lf 8043699236229295472668) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1728595) (lf 990896932522786854) (lf 1728595) (lf 1728595)) (node (lf 16846250203) (lf 6789203541226405904404) (lf 16846250203) (lf 16846250203))) (node (node (lf 5033517067) (lf 918839882200670272) (lf 5033517067) (lf 5033517067)) (node (lf 135801968418983) (lf 9298023804341949300790) (lf 135801968418983) (lf 135801968418983)) (node (lf 12839366271999406604316) (lf 1044957722384859206) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 3326221) (lf 111057922768932) (lf 3326221) (lf 3326221))) (node (node (lf 10182836929063844724740) (lf 7526974222785304559632) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 516143) (lf 138546787582048) (lf 516143) (lf 516143)) (node (lf 7047274567) (lf 828737101985251336) (lf 7047274567) (lf 7047274567)) (node (lf 3293509) (lf 9002893911361545863218) (lf 3293509) (lf 3293509))) (node (node (lf 1564833) (lf 98962489376792) (lf 1564833) (lf 1564833)) (node (lf 50033081278475) (lf 134153237331980) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175194321) (lf 107756703219724) (lf 16175194321) (lf 16175194321)) (node (lf 3506553) (lf 1099005866386817128) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1597579) (lf 1135014318951071772) (lf 1597579) (lf 1597579)) (node (lf 1466419) (lf 1134992876326813724) (lf 1466419) (lf 1466419)) (node (lf 14161584277) (lf 1004403883919212594) (lf 14161584277) (lf 14161584277)) (node (lf 1153060609606975708) (lf 9002893894868871446548) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 3154239499) (lf 1135014321366990912) (lf 3154239499) (lf 3154239499)) (node (lf 4362543157) (lf 8855365002464456196160) (lf 4362543157) (lf 4362543157)) (node (lf 778319) (lf 13960208492) (lf 778319) (lf 778319)) (node (lf 3473693) (lf 1098969576328478758) (lf 3473693) (lf 3473693))) (node (node (lf 12282159251) (lf 7084360451406527102992) (lf 12282159251) (lf 12282159251)) (node (lf 581699) (lf 105012487602184) (lf 581699) (lf 581699)) (node (lf 16175145191) (lf 882780298319052808) (lf 16175145191) (lf 16175145191)) (node (lf 3539279) (lf 8117477220718175928376) (lf 3539279) (lf 3539279))) (node (node (lf 6509830169) (lf 1080969471201902616) (lf 6509830169) (lf 6509830169)) (node (lf 8634058124478159274122) (lf 1004423673115541524) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577880243) (lf 990893079265738764) (lf 16577880243) (lf 16577880243)) (lf 112163272884259))) (node (node (node (lf 107762072748165) (lf 1080959579020197934) (lf 107762072748165) (lf 107762072748165)) (node (lf 1482805) (lf 927837188803641390) (lf 1482805) (lf 1482805)) (node (lf 12618104422856248573974) (lf 1044957721445335096) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2023663) (lf 990883183660941348) (lf 2023663) (lf 2023663))) (node (node (lf 10035172900632860393480) (lf 10939531350) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 12886417588) (lf 927853679867445324) (lf 12886417588) (lf 12886417588)) (node (lf 106994141370981130044981282) (lf 127550597431391) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260715) (lf 9003056034351061729318) (lf 3260715) (lf 3260715))) (node (node (lf 10537361547) (lf 8855355968876922372112) (lf 10537361547) (lf 10537361547)) (node (lf 15369543813) (lf 1004423672310235144) (lf 15369543813) (lf 15369543813)) (node (lf 68727060930637) (lf 9002839845076273135624) (lf 68727060930637) (lf 68727060930637)) (node (lf 3375457) (lf 8117477227315245695044) (lf 3375457) (lf 3375457))) (node (node (lf 56628003266567) (lf 8053768216) (lf 56628003266567) (lf 56628003266567)) (node (lf 121509793849541) (lf 108864469516324) (lf 121509793849541) (lf 121509793849541)) (node (lf 1135041812513980596) (lf 115462680231948) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 1080953530431176720))) (node (node (node (lf 13356032135) (lf 98964099989539) (lf 13356032135) (lf 13356032135)) (node (lf 16443154611) (lf 918833286473154612) (lf 16443154611) (lf 16443154611)) (node (lf 8191345281055680184474) (lf 1044942872669577284) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249050865) (lf 1098976173398310948) (lf 17249050865) (lf 17249050865))) (node (node (lf 5570224147) (lf 131954482544752) (lf 5570224147) (lf 5570224147)) (node (lf 16980074653) (lf 1135019264605880396) (lf 16980074653) (lf 16980074653)) (node (lf 7315726437) (lf 1044909887320064008) (lf 7315726437) (lf 7315726437)) (node (lf 3391803) (lf 1044946171204288554) (lf 3391803) (lf 3391803))) (node (node (lf 10537361557) (lf 85768349646872) (lf 10537361557) (lf 10537361557)) (node (lf 1630345) (lf 105015708942348) (lf 1630345) (lf 1630345)) (node (lf 16175194287) (lf 8560280116893024223240) (lf 16175194287) (lf 16175194287)) (node (lf 3309933) (lf 1044949476047650886) (lf 3309933) (lf 3309933))) (node (node (lf 3825508361) (lf 7600869292068403839004) (lf 3825508361) (lf 3825508361)) (node (lf 113813078204559) (lf 134155384815652) (lf 113813078204559) (lf 113813078204559)) (node (lf 13872528070710259515496) (lf 114359141695508) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 107215269134360)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864780749122306076) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131403384938639) (lf 9298077833243826683932) (lf 131403384938639) (lf 131403384938639)) (node (lf 12470404365078690807826) (lf 105014501408806) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 68727732084845) (lf 801722104780570644) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 42333143965709) (lf 105564055715904) (lf 42333143965709) (lf 42333143965709)) (node (lf 9076653869361651826838) (lf 8855301948771138011194) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832853149) (lf 1098987168514957382) (lf 14832853149) (lf 14832853149)) (node (lf 3490065) (lf 13959528484) (lf 3490065) (lf 3490065))) (node (node (lf 10537312389) (lf 702640714760290320) (lf 10537312389) (lf 10537312389)) (node (lf 1564847) (lf 122606687084582) (lf 1564847) (lf 1564847)) (node (lf 16577798375) (lf 990866690986508296) (lf 16577798375) (lf 16577798375)) (node (lf 3260743) (lf 1098992670234017842) (lf 3260743) (lf 3260743))) (node (node (lf 1564827) (lf 981884780365135896) (lf 1564827) (lf 1564827)) (node (lf 99740291233316286277107722) (lf 1004393986301149204) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1153054011731804368) (lf 127550328438796) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3391869))) (node (node (node (lf 872488965) (lf 819750800632234030) (lf 872488965) (lf 872488965)) (node (lf 63225878454323) (lf 810743598491795502) (lf 63225878454323) (lf 63225878454323)) (node (lf 1810581) (lf 122609506598962) (lf 1810581) (lf 1810581)) (node (lf 1007735) (lf 945870280889876500) (lf 1007735) (lf 1007735))) (node (node (lf 5301985295) (lf 112161125564492) (lf 5301985295) (lf 5301985295)) (node (lf 8120639541) (lf 105561170034752) (lf 8120639541) (lf 8120639541)) (node (lf 1585320401457348640) (lf 134155385569396) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3440927) (lf 8560118003799113007142) (lf 3440927) (lf 3440927))) (node (node (lf 31337759285257) (lf 7084387473004291375120) (lf 31337759285257) (lf 31337759285257)) (node (lf 1630403) (lf 882810539452432392) (lf 1630403) (lf 1630403)) (node (lf 7315742795) (lf 1044909887320309768) (lf 7315742795) (lf 7315742795)) (node (lf 3342675) (lf 1044949475108126776) (lf 3342675) (lf 3342675))) (node (node (lf 10805813393) (lf 981896874993221656) (lf 10805813393) (lf 10805813393)) (node (lf 42336231399437) (lf 1099000914557960212) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007157) (lf 909834881834975244) (lf 2007157) (lf 2007157)) (lf 107212047581200))) (node (node (node (lf 4764803079) (lf 1135002774548742190) (lf 4764803079) (lf 4764803079)) (node (lf 29140480991253) (lf 95665565466670) (lf 29140480991253) (lf 29140480991253)) (node (lf 50033349713947) (lf 1099000916973879352) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445859000902036996286) (lf 97859890659364) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1224996691971768328) (lf 138549404860502) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 11585104751532957843482) (lf 1080976068271849548) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1876163) (lf 1099005867393450088) (lf 1876163) (lf 1876163)) (node (lf 3408175) (lf 114361155076138) (lf 3408175) (lf 3408175))) (node (node (lf 14698373275) (lf 1134986279256768528) (lf 14698373275) (lf 14698373275)) (node (lf 12027664488512300269574) (lf 122604674187272) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13429788193594314358860) (lf 8560172030501967134728) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3490145) (lf 945870284111102020) (lf 3490145) (lf 3490145))) (node (node (lf 127005875364007) (lf 1135026961187029016) (lf 127005875364007) (lf 127005875364007)) (node (lf 120960239378634) (lf 13960208420) (lf 120960239378634) (lf 120960239378634)) (node (lf 8121147479) (lf 134154378182668) (lf 8121147479) (lf 8121147479)) (lf 1135014318145765392))) (node (node (node (lf 1677795335) (lf 1135014320561684532) (lf 1677795335) (lf 1677795335)) (node (lf 16443154581) (lf 927840487338524724) (lf 16443154581) (lf 16443154581)) (node (lf 1810525) (lf 122608700719172) (lf 1810525) (lf 1810525)) (node (lf 3187075) (lf 945857082320945188) (lf 3187075) (lf 3187075))) (node (node (lf 12013723795) (lf 783705503086870544) (lf 12013723795) (lf 12013723795)) (node (lf 1581213) (lf 1080977167783559246) (lf 1581213) (lf 1581213)) (node (lf 7852630117) (lf 6124985639985762959368) (lf 7852630117) (lf 7852630117)) (node (lf 3350935) (lf 7231952437086679138354) (lf 3350935) (lf 3350935))) (node (node (lf 270359) (lf 864786790262095896) (lf 270359) (lf 270359)) (node (lf 1908933) (lf 122608700391436) (lf 1908933) (lf 1908933)) (node (lf 16040911023) (lf 1098953083654602760) (lf 16040911023) (lf 16040911023)) (node (lf 3408241) (lf 114362766164042) (lf 3408241) (lf 3408241))) (node (node (lf 1333096278577676296) (lf 810733702887145500) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 8781650092566125265038) (lf 1004400584578973734) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13872528070710125199416) (lf 81371108507668) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 10939449368)))) (node (node (node (node (lf 1335429) (lf 927848736091652124) (lf 1335429) (lf 1335429)) (node (lf 1974447) (lf 8855419025868775440412) (lf 1974447) (lf 1974447)) (node (lf 1089990970752647314) (lf 122607894986794) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 114852675792889672658419804) (lf 8560117993903508357140) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 9887797112474236461066) (lf 105564055797824) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 31339772813337) (lf 1080966172667281466) (lf 31339772813337) (lf 31339772813337)) (node (lf 16980353229) (lf 1044946171204460618) (lf 16980353229) (lf 16980353229)) (node (lf 3293461) (lf 1098999263142838308) (lf 3293461) (lf 3293461))) (node (node (lf 1237015) (lf 7084333429808762830864) (lf 1237015) (lf 1237015)) (node (lf 11806492703664705568800) (lf 122609103093823) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577781959) (lf 747672307753074696) (lf 16577781959) (lf 16577781959)) (node (lf 3293515) (lf 936856486981173304) (lf 3293515) (lf 3293515))) (node (node (lf 1564815) (lf 864793387331960856) (lf 1564815) (lf 1564815)) (node (lf 129207314784459) (lf 1004403881905946644) (lf 129207314784459) (lf 129207314784459)) (node (lf 7986896979) (lf 114360349671436) (lf 7986896979) (lf 7986896979)) (lf 3383707))) (node (node (node (lf 1409392645) (lf 878307492130979886) (lf 1409392645) (lf 1409392645)) (node (lf 92487031319405306755432466) (lf 864786792409727022) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16443482309) (lf 1099000916571226162) (lf 16443482309) (lf 16443482309)) (node (lf 909407) (lf 1098992668220751892) (lf 909407) (lf 909407))) (node (node (lf 13892706443) (lf 1135019267223158860) (lf 13892706443) (lf 13892706443)) (node (lf 66524816023577) (lf 9298140903429819285568) (lf 66524816023577) (lf 66524816023577)) (node (lf 843877) (lf 122609640243282) (lf 843877) (lf 843877)) (node (lf 3178789) (lf 936856485773213734) (lf 3178789) (lf 3178789))) (node (node (lf 10330428900450345598984) (lf 864770299064221712) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1459221259950268482) (lf 1004411577682149384) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 16040943819) (lf 936846588155150344) (lf 16040943819) (lf 16040943819)) (node (lf 3359067) (lf 8560280143281303289912) (lf 3359067) (lf 3359067))) (node (node (lf 319523) (lf 1135019264605519896) (lf 319523) (lf 319523)) (node (lf 59929625468997) (lf 14965620772) (lf 59929625468997) (lf 59929625468997)) (node (lf 68727597867061) (lf 1044942872669356044) (lf 68727597867061) (lf 68727597867061)) (lf 783705504496336912))) (node (node (node (lf 4765048839) (lf 927848737702264884) (lf 4765048839) (lf 4765048839)) (node (lf 64325255864357) (lf 7084369478396991160372) (lf 64325255864357) (lf 64325255864357)) (node (lf 104576584825608357357895706) (lf 114362363183167) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658067553) (lf 127550328487972) (lf 8658067553) (lf 8658067553))) (node (node (lf 14026940553) (lf 119859854639194) (lf 14026940553) (lf 14026940553)) (node (lf 12953542837) (lf 8855419052257054507084) (lf 12953542837) (lf 12953542837)) (node (lf 1892547) (lf 74769206706184) (lf 1892547) (lf 1892547)) (node (lf 3277107) (lf 114361557778474) (lf 3277107) (lf 3277107))) (node (node (lf 51129237069845) (lf 79172891050000) (lf 51129237069845) (lf 51129237069845)) (node (lf 13893165191) (lf 81370235961356) (lf 13893165191) (lf 13893165191)) (node (lf 7584211023) (lf 8117477194329896861704) (lf 7584211023) (lf 7584211023)) (node (lf 3195235) (lf 1098992671441977412) (lf 3195235) (lf 3195235))) (node (node (lf 1035927981061849222) (lf 131949449314328) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 61028197556295) (lf 120959097602084) (lf 61028197556295) (lf 61028197556295)) (node (lf 7986798647) (lf 127550597431308) (lf 7986798647) (lf 7986798647)) (lf 95668450738200))) (node (node (node (lf 9731907717) (lf 878307492936286266) (lf 9731907717) (lf 9731907717)) (node (lf 65424633258023) (lf 1080962874132398132) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725718605901) (lf 909835982755938374) (lf 68725718605901) (lf 68725718605901)) (node (lf 3285391) (lf 1098979471933243428) (lf 3285391) (lf 3285391))) (node (node (lf 14161436819) (lf 79170608758800) (lf 14161436819) (lf 14161436819)) (node (lf 2072757) (lf 138546787385430) (lf 2072757) (lf 2072757)) (node (lf 7852564517) (lf 7231790284410349322248) (lf 7852564517) (lf 7852564517)) (node (lf 3473729) (lf 828760195219259442) (lf 3473729) (lf 3473729))) (node (node (lf 221199) (lf 1080959575597105176) (lf 221199) (lf 221199)) (node (lf 15638077577) (lf 115455096930316) (lf 15638077577) (lf 15638077577)) (node (lf 62129856946281) (lf 828743699054886924) (lf 62129856946281) (lf 62129856946281)) (node (lf 3539313) (lf 1044946171472969802) (lf 3539313) (lf 3539313))) (node (node (lf 32438747488267) (lf 7527136358968959959068) (lf 32438747488267) (lf 32438747488267)) (node (lf 114912858316945) (lf 882796792805621798) (lf 114912858316945) (lf 114912858316945)) (node (lf 8389615707) (lf 7231871355800711905300) (lf 8389615707) (lf 8389615707)) (lf 131954482479128))))) (node (node (node (node (node (lf 90117) (lf 138546787147800) (lf 90117) (lf 90117)) (node (lf 25841409253391) (lf 864776898415689756) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027432081) (lf 122609506500646) (lf 14027432081) (lf 14027432081)) (node (lf 8255135803) (lf 909808493555695636) (lf 8255135803) (lf 8255135803))) (node (node (lf 2885804043) (lf 1135014320964337722) (lf 2885804043) (lf 2885804043)) (node (lf 101717107859607) (lf 1135006070466347060) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725987057693) (lf 990900776048754758) (lf 68725987057693) (lf 68725987057693)) (node (lf 3178765) (lf 107759387836452) (lf 3178765) (lf 3178765))) (node (node (lf 83417800140907063963435012) (lf 6641530507245635469328) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 532543) (lf 9298239996915272777818) (lf 532543) (lf 532543)) (node (lf 1892455) (lf 747672307484622856) (lf 1892455) (lf 1892455)) (node (lf 3195205) (lf 8117450195821876772914) (lf 3195205) (lf 3195205))) (node (node (lf 1319067) (lf 918833285130780696) (lf 1319067) (lf 1319067)) (node (lf 58829174317131) (lf 12818677772) (lf 58829174317131) (lf 58829174317131)) (node (lf 1657395039200723048) (lf 81371108376588) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3375481) (lf 120960238583900) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1597575) (lf 107212853477404) (lf 1597575) (lf 1597575)) (node (lf 1974417) (lf 1134992876326617116) (lf 1974417) (lf 1974417)) (node (lf 14832787653) (lf 122610311200810) (lf 14832787653) (lf 14832787653)) (node (lf 17249050869) (lf 7748515297854340235284) (lf 17249050869) (lf 17249050869))) (node (node (lf 1140973575) (lf 107215269593152) (lf 1140973575) (lf 1140973575)) (node (lf 3825655833) (lf 918839885153534016) (lf 3825655833) (lf 3825655833)) (node (lf 794719) (lf 120960238477404) (lf 794719) (lf 794719)) (node (lf 3375389) (lf 909818389160345638) (lf 3375389) (lf 3375389))) (node (node (lf 5838659603) (lf 8855220860888101011472) (lf 5838659603) (lf 5838659603)) (node (lf 2105537) (lf 105012487553032) (lf 2105537) (lf 2105537)) (node (lf 8121032807) (lf 747672312182259720) (lf 8121032807) (lf 8121032807)) (node (lf 3440975) (lf 9002893914660080746552) (lf 3440975) (lf 3440975))) (node (node (lf 6509830173) (lf 105558888153112) (lf 6509830173) (lf 6509830173)) (node (lf 8043708269824413548682) (lf 114359142178836) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16577896691) (lf 882806686598234124) (lf 16577896691) (lf 16577896691)) (lf 107212852977692))) (node (node (node (lf 4630814725) (lf 981880387217866798) (lf 4630814725) (lf 4630814725)) (node (lf 8929043885775664726162) (lf 918829989548884014) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 47834326425623) (lf 122609506648120) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056439) (lf 828753594659684388) (lf 2056439) (lf 2056439))) (node (node (lf 1187857) (lf 113262784872526) (lf 1187857) (lf 1187857)) (node (lf 105565532897460) (lf 9298239982621621616704) (lf 105565532897460) (lf 105565532897460)) (node (lf 843811) (lf 122610311331932) (lf 843811) (lf 843811)) (node (lf 3162407) (lf 114360350244902) (lf 3162407) (lf 3162407))) (node (node (lf 6107127827) (lf 7600977371862391160848) (lf 6107127827) (lf 6107127827)) (node (lf 15369609413) (lf 945830694914506760) (lf 15369609413) (lf 15369609413)) (node (lf 68726792478797) (lf 8117396129536604045320) (lf 68726792478797) (lf 68726792478797)) (node (lf 3244381) (lf 1098979471933669432) (lf 3244381) (lf 3244381))) (node (node (lf 10773348927598900822020) (lf 119852807929880) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12249124504285601153036) (lf 107764957872164) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16980549861) (lf 1044946171204288524) (lf 16980549861) (lf 16980549861)) (lf 107212048089104))) (node (node (node (lf 13355786375) (lf 107214464090164) (lf 13355786375) (lf 13355786375)) (node (lf 101716973740181) (lf 864790090944610356) (lf 101716973740181) (lf 101716973740181)) (node (lf 138003407855819) (lf 990899676537126980) (lf 138003407855819) (lf 138003407855819)) (node (lf 8657969249) (lf 990889780730806308) (lf 8657969249) (lf 8657969249))) (node (node (lf 1812111379) (lf 13087211616) (lf 1812111379) (lf 1812111379)) (node (lf 16980074677) (lf 1135019264605683788) (lf 16980074677) (lf 16980074677)) (node (lf 1990851) (lf 909801896485683208) (lf 1990851) (lf 1990851)) (node (lf 3506487) (lf 1044942872669356074) (lf 3506487) (lf 3506487))) (node (node (lf 85837127537679366701088780) (lf 918820090991050776) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 15638077639) (lf 105014500835340) (lf 15638077639) (lf 15638077639)) (node (lf 16175194347) (lf 1044949471886901256) (lf 16175194347) (lf 16175194347)) (node (lf 3178861) (lf 1098986069003436100) (lf 3178861) (lf 3178861))) (node (node (lf 3825524745) (lf 783712102841171996) (lf 3825524745) (lf 3825524745)) (node (lf 131405666967755) (lf 14966161444) (lf 131405666967755) (lf 131405666967755)) (node (lf 66528440393833) (lf 801722100888141844) (lf 66528440393833) (lf 66528440393833)) (lf 105557411520536)))) (node (node (node (node (lf 155655) (lf 878300893853155356) (lf 155655) (lf 155655)) (node (lf 11745419407) (lf 918820092333621276) (lf 11745419407) (lf 11745419407)) (node (lf 63228026216531) (lf 1004423674323501094) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846119099) (lf 7231925398996240449556) (lf 16846119099) (lf 16846119099))) (node (node (lf 13624270987) (lf 918841539252813888) (lf 13624270987) (lf 13624270987)) (node (lf 7010591510958326464662) (lf 918834385984782390) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12839492374438441746460) (lf 108864469827654) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 3375377) (lf 115462680231972) (lf 3375377) (lf 3375377))) (node (node (lf 10182836931262867980292) (lf 702640712478588944) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1581247) (lf 1135039055815180400) (lf 1581247) (lf 1581247)) (node (lf 7047274535) (lf 882780298319003656) (lf 7047274535) (lf 7047274535)) (node (lf 3342661) (lf 990906279176929330) (lf 3342661) (lf 3342661))) (node (node (lf 1826977) (lf 98964099989528) (lf 1826977) (lf 1826977)) (node (lf 58829979607051) (lf 134148203995148) (lf 58829979607051) (lf 58829979607051)) (node (lf 17248952553) (lf 111055640756236) (lf 17248952553) (lf 17248952553)) (node (lf 3539321) (lf 134154378182764) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1335443) (lf 810743601377476654) (lf 1335443) (lf 1335443)) (node (lf 32439284441139) (lf 6715425586424339398702) (lf 32439284441139) (lf 32439284441139)) (node (lf 16443400341) (lf 882810542271004722) (lf 16443400341) (lf 16443400341)) (node (lf 1056891) (lf 936857584076898324) (lf 1056891) (lf 1056891))) (node (node (lf 5301723147) (lf 927853684363739212) (lf 5301723147) (lf 5301723147)) (node (lf 35737953542169) (lf 927847084408291392) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827035) (lf 13959528543) (lf 1827035) (lf 1827035)) (node (lf 3490077) (lf 801732000385220646) (lf 3490077) (lf 3490077))) (node (node (lf 12282159239) (lf 810727104206766096) (lf 12282159239) (lf 12282159239)) (node (lf 614467) (lf 122604673646600) (lf 614467) (lf 614467)) (node (lf 16175145189) (lf 909801896485928968) (lf 16175145189) (lf 16175145189)) (node (lf 3162451) (lf 909828287046959160) (lf 3162451) (lf 3162451))) (node (node (lf 4362346513) (lf 105561169854488) (lf 4362346513) (lf 4362346513)) (node (lf 1679437) (lf 1044940126843371540) (lf 1679437) (lf 1679437)) (node (lf 16846315699) (lf 1044936275599491084) (lf 16846315699) (lf 16846315699)) (lf 13086933027))) (node (node (node (lf 1105927) (lf 1080971124630487086) (lf 1105927) (lf 1105927)) (node (lf 31339638579237) (lf 95663954772014) (lf 31339638579237) (lf 31339638579237)) (node (lf 51133398278219) (lf 122607895412792) (lf 51133398278219) (lf 51133398278219)) (node (lf 2023647) (lf 1044926379994693668) (lf 2023647) (lf 2023647))) (node (node (lf 1224988445433233416) (lf 13087014998) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1531963) (lf 927853681478058060) (lf 1531963) (lf 1531963)) (node (lf 1892581) (lf 127558314983528) (lf 1892581) (lf 1892581)) (node (lf 3309867) (lf 1098969576329019430) (lf 3309867) (lf 3309867))) (node (node (lf 14698127515) (lf 918813496874467344) (lf 14698127515) (lf 14698127515)) (node (lf 47834057990151) (lf 1044940126038065160) (lf 47834057990151) (lf 47834057990151)) (node (lf 13429734148749317144652) (lf 7453367386077380771848) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3408225) (lf 8560199085085080240196) (lf 3408225) (lf 3408225))) (node (node (lf 56628540137479) (lf 138546787303448) (lf 56628540137479) (lf 56628540137479)) (node (lf 990906280989769924) (lf 122608834625572) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2023543) (lf 120960238452748) (lf 2023543) (lf 2023543)) (lf 89619862323216))) (node (node (node (lf 1122313) (lf 98966986227764) (lf 1122313) (lf 1122313)) (node (lf 134702322573461) (lf 918833288083767348) (lf 134702322573461) (lf 134702322573461)) (node (lf 9224371956933029675162) (lf 1044957722250641476) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249050817) (lf 882806686598234148) (lf 17249050817) (lf 17249050817))) (node (node (lf 5570256915) (lf 1135039060579942512) (lf 5570256915) (lf 5570256915)) (node (lf 1581237) (lf 113256140816462) (lf 1581237) (lf 1581237)) (node (lf 7852597349) (lf 74774038544392) (lf 7852597349) (lf 7852597349)) (node (lf 3440955) (lf 1098989367538040874) (lf 3440955) (lf 3440955))) (node (node (lf 10805813397) (lf 1080949679992307736) (lf 10805813397) (lf 10805813397)) (node (lf 1712325) (lf 122607894986764) (lf 1712325) (lf 1712325)) (node (lf 16040943823) (lf 990866692060708872) (lf 16040943823) (lf 16040943823)) (node (lf 3342701) (lf 1098992671576195142) (lf 3342701) (lf 3342701))) (node (node (lf 7046897701) (lf 8043591149838238384156) (lf 7046897701) (lf 7046897701)) (node (lf 8781650092566125297862) (lf 105014500868134) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13872528070710259515448) (lf 945837291111481364) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 112161125400600)))) (node (node (node (node (lf 1106053) (lf 878307490923020316) (lf 1106053) (lf 1106053)) (node (lf 1071961176664227982) (lf 927827290917290012) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12470512451469747699730) (lf 122606687453222) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 70926889558125) (lf 7231952420594004721684) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 9887580933094851559428) (lf 107215269314624) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 9076653868811560468630) (lf 864793391090106426) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103053766861) (lf 1099000917913403462) (lf 139103053766861) (lf 139103053766861)) (node (lf 3522833) (lf 134154378182692) (lf 3522833) (lf 3522833))) (node (node (lf 12147990677) (lf 9297861653864642740240) (lf 12147990677) (lf 12147990677)) (node (lf 1581121) (lf 105014501302310) (lf 1581121) (lf 1581121)) (node (lf 15638257831) (lf 1044909887320260616) (lf 15638257831) (lf 15638257831)) (node (lf 3293511) (lf 9003056040948131495986) (lf 3293511) (lf 3293511))) (node (node (lf 1826971) (lf 100062001020952) (lf 1826971) (lf 1826971)) (node (lf 120410416455883) (lf 122605478952980) (lf 120410416455883) (lf 120410416455883)) (node (lf 1990771) (lf 7248052236) (lf 1990771) (lf 1990771)) (lf 3416479))) (node (node (node (lf 1409359877) (lf 837765199141748782) (lf 1409359877) (lf 1409359877)) (node (lf 63225610002451) (lf 9297969756748374245422) (lf 63225610002451) (lf 63225610002451)) (node (lf 2007237) (lf 1044940128856637490) (lf 2007237) (lf 2007237)) (node (lf 1007727) (lf 990906277163663380) (lf 1007727) (lf 1007727))) (node (node (lf 9731956871) (lf 112163273048140) (lf 9731956871) (lf 9731956871)) (node (lf 66524279119897) (lf 1135012667535835200) (lf 66524279119897) (lf 66524279119897)) (node (lf 12987084341976450695200) (lf 1044950569250971730) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3473695) (lf 828753598149492774) (lf 3473695) (lf 3473695))) (node (node (lf 84626873552489231146975240) (lf 7527109330774125920272) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1663171) (lf 882780300131205128) (lf 1663171) (lf 1663171)) (node (lf 7315742763) (lf 1098953083654062088) (lf 7315742763) (lf 7315742763)) (node (lf 3359063) (lf 114361558204472) (lf 3359063) (lf 3359063))) (node (node (lf 12953329821) (lf 112156629106712) (lf 12953329821) (lf 12953329821)) (node (lf 59929625469003) (lf 105014500835364) (lf 59929625469003) (lf 59929625469003)) (node (lf 68727597867123) (lf 114362363183116) (lf 68727597867123) (lf 68727597867123)) (lf 734172510832263184))) (node (node (node (lf 2617368583) (lf 1135014320159031342) (lf 2617368583) (lf 2617368583)) (node (lf 64324987412517) (lf 1080959576134516782) (lf 64324987412517) (lf 64324987412517)) (node (lf 67626072694811) (lf 1004411581708681284) (lf 67626072694811) (lf 67626072694811)) (node (lf 2105473) (lf 101158828195876) (lf 2105473) (lf 2105473))) (node (node (lf 9731956873) (lf 138551552344150) (lf 9731956873) (lf 9731956873)) (node (lf 12550824091) (lf 112158239801420) (lf 12550824091) (lf 12550824091)) (node (lf 1876131) (lf 134148204101727) (lf 1876131) (lf 1876131)) (node (lf 3506479) (lf 1098976173398310954) (lf 3506479) (lf 3506479))) (node (node (lf 8043618171440365453450) (lf 981863890047156240) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12027736546106338197510) (lf 1098953083654496264) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1957999) (lf 882780301003620360) (lf 1957999) (lf 1957999)) (node (lf 3514795) (lf 990906280384888900) (lf 3514795) (lf 3514795))) (node (node (lf 819750800901554310) (lf 131948912312344) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 120960038027460) (lf 14966980644) (lf 120960038027460) (lf 120960038027460)) (node (lf 8121147447) (lf 1044950569250865164) (lf 8121147447) (lf 8121147447)) (lf 89620666875928))) (node (node (node (lf 1140924421) (lf 918841538581725238) (lf 1140924421) (lf 1140924421)) (node (lf 1098979476296319124) (lf 98964100268084) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332555817037) (lf 1098986074036666436) (lf 53332555817037) (lf 53332555817037)) (node (lf 3195139) (lf 990893079265738788) (lf 3195139) (lf 3195139))) (node (node (lf 14161207443) (lf 810727101253746704) (lf 14161207443) (lf 14161207443)) (node (lf 2072769) (lf 1135020364117311566) (lf 2072769) (lf 2072769)) (node (lf 7315693637) (lf 666607514460258312) (lf 7315693637) (lf 7315693637)) (node (lf 3375425) (lf 936849889508655154) (lf 3375425) (lf 3375425))) (node (node (lf 270351) (lf 927837185984806936) (lf 270351) (lf 270351)) (node (lf 1613961) (lf 13959421964) (lf 1613961) (lf 1613961)) (node (lf 16040714415) (lf 81366276538380) (lf 16040714415) (lf 16040714415)) (node (lf 3457393) (lf 1098992671844630602) (lf 3457393) (lf 3457393))) (node (node (lf 1333122668064718884) (lf 9297969746852769595420) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 8781650092016033906830) (lf 860288695038050342) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2056315) (lf 1098959680723779604) (lf 2056315) (lf 2056315)) (lf 13086933016)))) (node (node (node (node (lf 1597573) (lf 89620667351068) (lf 1597573) (lf 1597573)) (node (lf 16174817455) (lf 981870488727535644) (lf 16174817455) (lf 16174817455)) (node (lf 1810643) (lf 107764957872170) (lf 1810643) (lf 1810643)) (node (lf 14020102025499227619436) (lf 828743702544842772) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 9887797112474035109892) (lf 107215269396544) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 66524279136309) (lf 7600977398250670227520) (lf 66524279136309) (lf 66524279136309)) (node (lf 14832738461) (lf 1044957722653294666) (lf 14832738461) (lf 14832738461)) (node (lf 3326229) (lf 127550597431332) (lf 3326229) (lf 3326229))) (node (node (lf 1677910035) (lf 7527055287578597376016) (lf 1677910035) (lf 1677910035)) (node (lf 1441222253865320480) (lf 14966980671) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16577781927) (lf 6789149491433807593480) (lf 16577781927) (lf 16577781927)) (node (lf 3342667) (lf 7748515317645549535288) (lf 3342667) (lf 3342667))) (node (node (lf 8191210140627507527822) (lf 918836583665713176) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 120410282221707) (lf 882810540257738772) (lf 120410282221707) (lf 120410282221707)) (node (lf 7986896947) (lf 1044926379994693644) (lf 7986896947) (lf 7986896947)) (lf 3441023))) (node (node (node (lf 2483134469) (lf 918829992434565166) (lf 2483134469) (lf 2483134469)) (node (lf 100617462112403) (lf 8855301942174068244526) (lf 100617462112403) (lf 100617462112403)) (node (lf 14832672917) (lf 882810542673657912) (lf 14832672917) (lf 14832672917)) (node (lf 115457138689183988937637950) (lf 9003056024455457079316) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 11745222791) (lf 113262784593998) (lf 11745222791) (lf 11745222791)) (node (lf 8120639513) (lf 1080969471202164800) (lf 8120639513) (lf 8120639513)) (node (lf 876645) (lf 1099000918718709842) (lf 876645) (lf 876645)) (node (lf 3227941) (lf 8117450189224807006246) (lf 3227941) (lf 3227941))) (node (node (lf 10330428900450345582600) (lf 864770299735310352) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 11953940561512599404548) (lf 909832137216704520) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16846250187) (lf 801715507710803976) (lf 16846250187) (lf 16846250187)) (node (lf 3391835) (lf 990893080339775544) (lf 3391835) (lf 3391835))) (node (node (lf 352291) (lf 113255469662232) (lf 352291) (lf 352291)) (node (lf 51132458639373) (lf 105015306240036) (lf 51132458639373) (lf 51132458639373)) (node (lf 13724936103172250681444) (lf 107759387836428) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 878300893047848976))) (node (node (node (lf 79187223900077411688054791) (lf 107214464008244) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 64325255864341) (lf 819754096281436212) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510733439179) (lf 114362363404356) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658067521) (lf 134148203560996) (lf 8658067521) (lf 8658067521))) (node (node (lf 14027071633) (lf 1135026965952036954) (lf 14027071633) (lf 14027071633)) (node (lf 1581243) (lf 981896877006602316) (lf 1581243) (lf 1581243)) (node (lf 1892515) (lf 747672307484426248) (lf 1892515) (lf 1892515)) (node (lf 3309875) (lf 1044936275599491114) (lf 3309875) (lf 3309875))) (node (node (lf 18143888187405) (lf 1134986279256850448) (lf 18143888187405) (lf 18143888187405)) (node (lf 1035941177349128326) (lf 122605478772748) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584210991) (lf 8560199052099731406856) (lf 7584210991) (lf 7584210991)) (node (lf 3260771) (lf 8560280149878373056580) (lf 3260771) (lf 3260771))) (node (node (lf 8486322024707295297670) (lf 1135039055815114776) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 43435743043599) (lf 122610311200804) (lf 43435743043599) (lf 43435743043599)) (node (lf 7986667575) (lf 1099005860212703244) (lf 7986667575) (lf 7986667575)) (lf 95662008287256))) (node (node (node (lf 79174032212100) (lf 981891933633462330) (lf 79174032212100) (lf 79174032212100)) (node (lf 93696104730989123407855638) (lf 98964100350004) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398229021) (lf 1004413780866187334) (lf 51133398229021) (lf 51133398229021)) (node (lf 3293443) (lf 909834881834975268) (lf 3293443) (lf 3293443))) (node (node (lf 1220629) (lf 79171279847440) (lf 1220629) (lf 1220629)) (node (lf 16980025501) (lf 1135039055815114838) (lf 16980025501) (lf 16980025501)) (node (lf 6778560549) (lf 936830095480487944) (lf 6778560549) (lf 6778560549)) (node (lf 3506497) (lf 7305793456577180106802) (lf 3506497) (lf 3506497))) (node (node (lf 516123) (lf 95665565057048) (lf 516123) (lf 516123)) (node (lf 1908873) (lf 120952655151116) (lf 1908873) (lf 1908873)) (node (lf 70926084186217) (lf 882786895388639244) (lf 70926084186217) (lf 70926084186217)) (node (lf 3178869) (lf 1098989367538319434) (lf 3178869) (lf 3178869))) (node (node (lf 58827831894059) (lf 864776896133988380) (lf 58827831894059) (lf 58827831894059)) (node (lf 16174948559) (lf 1004410480183771174) (lf 16174948559) (lf 16174948559)) (node (lf 8389615675) (lf 8560036929110215540756) (lf 8389615675) (lf 8389615675)) (lf 10939727896))))) (node (node (node (node (node (lf 155653) (lf 138551552344088) (lf 155653) (lf 155653)) (node (lf 61026049810471) (lf 9298023790048298139676) (lf 61026049810471) (lf 61026049810471)) (node (lf 16174948497) (lf 945860936248999974) (lf 16174948497) (lf 16174948497)) (node (lf 16980599003) (lf 114359141744660) (lf 16980599003) (lf 16980599003))) (node (node (lf 5033287691) (lf 918839882200645667) (lf 5033287691) (lf 5033287691)) (node (lf 135802102669479) (lf 7527109351664846848054) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718491165) (lf 1004423676470984774) (lf 68725718491165) (lf 68725718491165)) (node (lf 3244301) (lf 1098986069003108388) (lf 3244301) (lf 3244301))) (node (node (lf 10182728842672787832836) (lf 6862891436130552741904) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 516155) (lf 1135026961187274842) (lf 516155) (lf 516155)) (node (lf 7449944167) (lf 74769609555976) (lf 7449944167) (lf 7449944167)) (node (lf 3227973) (lf 8560172053591711318066) (lf 3227973) (lf 3227973))) (node (node (lf 1319063) (lf 98961818288152) (lf 1319063) (lf 1319063)) (node (lf 58829979623499) (lf 7248535564) (lf 58829979623499) (lf 58829979623499)) (node (lf 1657395039200706664) (lf 91262015537164) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3424633) (lf 1098999269317050460) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1204363) (lf 107212853674012) (lf 1204363) (lf 1204363)) (node (lf 16174817425) (lf 1080949680529866780) (lf 16174817425) (lf 16174817425)) (node (lf 16443482323) (lf 127556167467050) (lf 16443482323) (lf 16443482323)) (node (lf 17249050845) (lf 8560172037099036901396) (lf 17249050845) (lf 17249050845))) (node (node (lf 3154255887) (lf 1135012670153392192) (lf 3154255887) (lf 3154255887)) (node (lf 8120639543) (lf 9298077853035035983936) (lf 8120639543) (lf 8120639543)) (node (lf 778331) (lf 122610312151132) (lf 778331) (lf 778331)) (node (lf 3391773) (lf 114360349704230) (lf 3391773) (lf 3391773))) (node (node (lf 5838659591) (lf 783705508053106704) (lf 5838659591) (lf 5838659591)) (node (lf 1597507) (lf 122604673597448) (lf 1597507) (lf 1597507)) (node (lf 8121098345) (lf 9002758780282980319240) (lf 8121098345) (lf 8121098345)) (node (lf 3457359) (lf 936857586492817464) (lf 3457359) (lf 3457359))) (node (node (lf 2214797329) (lf 981890277923356696) (lf 2214797329) (lf 2214797329)) (node (lf 8634004080183119200394) (lf 122609506353172) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846332147) (lf 909828284765110284) (lf 16846332147) (lf 16846332147)) (lf 107214463729699))) (node (node (node (lf 10000343173) (lf 95668451147822) (lf 10000343173) (lf 10000343173)) (node (lf 8929061900174174208146) (lf 9298077843139431333934) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 12618104422856248672326) (lf 1004418177973239864) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2056431) (lf 882796790993436708) (lf 2056431) (lf 2056431))) (node (node (lf 9346855575561) (lf 1135020368882270286) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416630964) (lf 1135012667536113728) (lf 12416630964) (lf 12416630964)) (node (lf 942187) (lf 1099000919389798492) (lf 942187) (lf 942187)) (node (lf 3424553) (lf 8560280133385698639910) (lf 3424553) (lf 3424553))) (node (node (lf 3959644171) (lf 918813494592765968) (lf 3959644171) (lf 3959644171)) (node (lf 1876165) (lf 1004418174752014344) (lf 1876165) (lf 1876165)) (node (lf 68727060930661) (lf 8560117987306438590472) (lf 68727060930661) (lf 68727060930661)) (node (lf 3277149) (lf 7453376426261984362564) (lf 3277149) (lf 3277149))) (node (node (lf 1368103) (lf 6443155480) (lf 1368103) (lf 1368103)) (node (lf 114912724082885) (lf 107758515421220) (lf 114912724082885) (lf 114912724082885)) (node (lf 16980549813) (lf 111057922768908) (lf 16980549813) (lf 16980549813)) (lf 89619862126608))) (node (node (node (lf 11208351879) (lf 1080962874132037667) (lf 11208351879) (lf 11208351879)) (node (lf 134702591025331) (lf 864790092555223092) (lf 134702591025331) (lf 134702591025331)) (node (lf 138003407790235) (lf 1004423676336767044) (lf 138003407790235) (lf 138003407790235)) (node (lf 8657969217) (lf 1044932977064558628) (lf 8657969217) (lf 8657969217))) (node (node (lf 3422724115) (lf 138549404860512) (lf 3422724115) (lf 3422724115)) (node (lf 1532061) (lf 1080976068808933452) (lf 1532061) (lf 1532061)) (node (lf 1990819) (lf 114358336192520) (lf 1990819) (lf 1990819)) (node (lf 3522871) (lf 114362765885482) (lf 3522871) (lf 3522871))) (node (node (lf 10478164982626875818004) (lf 85767678558232) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 14027382921) (lf 122606686879756) (lf 14027382921) (lf 14027382921)) (node (lf 16175194343) (lf 114358336978952) (lf 16175194343) (lf 16175194343)) (node (lf 3244397) (lf 936859786455629894) (lf 3244397) (lf 3244397))) (node (node (lf 7046897703) (lf 783712105122873372) (lf 7046897703) (lf 7046897703)) (node (lf 114912858300559) (lf 134153237332004) (lf 114912858300559) (lf 114912858300559)) (node (lf 70926621122665) (lf 828743699055018004) (lf 70926621122665) (lf 70926621122665)) (lf 105564055535640)))) (node (node (node (node (lf 155659) (lf 878301993364799516) (lf 155659) (lf 155659)) (node (lf 16040452263) (lf 8855355975473992138780) (lf 16040452263) (lf 16040452263)) (node (lf 50033618214931) (lf 1044940128051331110) (lf 50033618214931) (lf 50033618214931)) (node (lf 9298289549712696230074) (lf 936846588960456724) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 13624369291) (lf 927847087293972544) (lf 13624369291) (lf 13624369291)) (node (lf 9076653869361651925158) (lf 7527136375461634375738) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832853197) (lf 108858899685446) (lf 14832853197) (lf 14832853197)) (node (lf 3440913) (lf 120960238452772) (lf 3440913) (lf 3440913))) (node (node (lf 10182836931263069331460) (lf 8043483056850111528976) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1564859) (lf 12818571276) (lf 1564859) (lf 1564859)) (node (lf 6912794663) (lf 909801896485879816) (lf 6912794663) (lf 6912794663)) (node (lf 3162439) (lf 1044949474705473586) (lf 3162439) (lf 3162439))) (node (node (lf 1269911) (lf 1135006070465789976) (lf 1269911) (lf 1269911)) (node (lf 99739700883462732043010058) (lf 122605478903828) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175145169) (lf 13958938636) (lf 16175145169) (lf 16175145169)) (node (lf 3187075) (lf 1044956067077619804) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597587) (lf 810743594935025710) (lf 1597587) (lf 1597587)) (node (lf 63225610018867) (lf 6862999539014284247086) (lf 63225610018867) (lf 63225610018867)) (node (lf 1810629) (lf 1004410480989077554) (lf 1810629) (lf 1810629)) (node (lf 1056887) (lf 936859783100186644) (lf 1056887) (lf 1056887))) (node (node (lf 3154239495) (lf 927853686511222860) (lf 3154239495) (lf 3154239495)) (node (lf 66524816023605) (lf 981890277923536960) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827023) (lf 14966980716) (lf 1827023) (lf 1827023)) (node (lf 3522845) (lf 7231952430489609371686) (lf 3522845) (lf 3522845))) (node (node (lf 13745439023113) (lf 8855247882485865283600) (lf 13745439023113) (lf 13745439023113)) (node (lf 680003) (lf 860285394489851912) (lf 680003) (lf 680003)) (node (lf 131957033582820) (lf 114358336438280) (lf 131957033582820) (lf 131957033582820)) (node (lf 3227987) (lf 945870283305795640) (lf 3227987) (lf 3227987))) (node (node (lf 6509830161) (lf 1135012667535654936) (lf 6509830161) (lf 6509830161)) (node (lf 51132458688581) (lf 1044957719029415956) (lf 51132458688581) (lf 51132458688581)) (node (lf 16309182643) (lf 101162317971468) (lf 16309182643) (lf 16309182643)) (lf 119859854393379))) (node (node (node (lf 1543577607) (lf 95668451344430) (lf 1543577607) (lf 1543577607)) (node (lf 31339638579221) (lf 981880384332185646) (lf 31339638579221) (lf 31339638579221)) (node (lf 51133398278171) (lf 1098979471933300792) (lf 51133398278171) (lf 51133398278171)) (node (lf 1958111) (lf 91266713174052) (lf 1958111) (lf 1958111))) (node (node (lf 1224996691971784716) (lf 131954482479190) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 32439015923739) (lf 9298086866831360507980) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925349) (lf 1099005865245966440) (lf 1925349) (lf 1925349)) (node (lf 3326251) (lf 882803388063301674) (lf 3326251) (lf 3326251))) (node (node (lf 14698111123) (lf 9298077826646756917264) (lf 14698111123) (lf 14698111123)) (node (lf 56630687883271) (lf 1044957718224109576) (lf 56630687883271) (lf 56630687883271)) (node (lf 13429788193594314408012) (lf 936856483759947784) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3440993) (lf 909834884116725828) (lf 3440993) (lf 3440993))) (node (node (lf 88859811120685952352403462) (lf 119853210615832) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 990906280989769924) (lf 111063492804644) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 8121147507) (lf 127557308317708) (lf 8121147507) (lf 8121147507)) (lf 107212048367632))) (node (node (node (lf 13745036271623) (lf 98964100112436) (lf 13745036271623) (lf 13745036271623)) (node (lf 12416622741) (lf 9298077846437966217268) (lf 12416622741) (lf 12416622741)) (node (lf 9224371956933029609626) (lf 107764958199876) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304157569216) (lf 891813885987192868) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 5570453523) (lf 138551552344184) (lf 5570453523) (lf 5570453523)) (node (lf 12953493661) (lf 1135020364117229646) (lf 12953493661) (lf 12953493661)) (node (lf 7047258181) (lf 1098953083653816328) (lf 7047258181) (lf 7047258181)) (node (lf 3506491) (lf 127557308317738) (lf 3506491) (lf 3506491))) (node (node (lf 990879889489084564) (lf 85769960259608) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15638077637) (lf 107764957872140) (lf 15638077637) (lf 15638077637)) (node (lf 16040943791) (lf 1044909887589253128) (lf 16040943791) (lf 16040943791)) (node (lf 3285391) (lf 990906280787542090) (lf 3285391) (lf 3285391))) (node (node (lf 7046733833) (lf 810733701276532764) (lf 7046733833) (lf 7046733833)) (node (lf 8191291231262545068174) (lf 122606686912550) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13872496543863466164280) (lf 990873288056274964) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 112163272884248)))) (node (node (node (node (lf 1138821) (lf 918823944650850332) (lf 1138821) (lf 1138821)) (node (lf 1581231) (lf 85768350122012) (lf 1581231) (lf 1581231)) (node (lf 12470512453668770955282) (lf 1098983323579875366) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 70926889558109) (lf 7305739396888977145876) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 81000833945388945089052676) (lf 981890282822516800) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1515577) (lf 9298023806540972556346) (lf 1515577) (lf 1515577)) (node (lf 121510733389981) (lf 122609506795594) (lf 121510733389981) (lf 121510733389981)) (node (lf 3178773) (lf 1044956066809085988) (lf 3178773) (lf 3178773))) (node (node (lf 12147925125) (lf 6641611572038928285712) (lf 12147925125) (lf 12147925125)) (node (lf 1441187619047669792) (lf 122607895044152) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 16040911047) (lf 74774038741000) (lf 16040911047) (lf 16040911047)) (node (lf 3162443) (lf 1098976173398786098) (lf 3162443) (lf 3162443))) (node (node (lf 1237135) (lf 100063611633688) (lf 1237135) (lf 1237135)) (node (lf 129206509478091) (lf 1004400583371014164) (lf 129206509478091) (lf 129206509478091)) (node (lf 7852679251) (lf 801731996492808204) (lf 7852679251) (lf 7852679251)) (lf 3539325))) (node (node (node (lf 2483101701) (lf 878304193596047406) (lf 2483101701) (lf 2483101701)) (node (lf 63225878437907) (lf 7527109347266800336942) (lf 63225878437907) (lf 63225878437907)) (node (lf 1613973) (lf 1044957721042681906) (lf 1613973) (lf 1613973)) (node (lf 974959) (lf 1044949472692207636) (lf 974959) (lf 974959))) (node (node (lf 13892722831) (lf 1080976071694614604) (lf 13892722831) (lf 13892722831)) (node (lf 4362543129) (lf 981890278326222912) (lf 4362543129) (lf 4362543129)) (node (lf 12987084341976450695200) (lf 1044957723190165586) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3490079) (lf 9002839861568947552294) (lf 3490079) (lf 3490079))) (node (node (lf 10330428900450345598996) (lf 7527136352371890192400) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1728707) (lf 1004410478170505224) (lf 1728707) (lf 1728707)) (node (lf 7449960523) (lf 6789203534629336137736) (lf 7449960523) (lf 7449960523)) (node (lf 3424599) (lf 1098992670636671032) (lf 3424599) (lf 3424599))) (node (node (lf 105563922071696) (lf 1080976068271767576) (lf 105563922071696) (lf 105563922071696)) (node (lf 51132458688525) (lf 122606686879780) (lf 51132458688525) (lf 51132458688525)) (node (lf 68727329415221) (lf 945863679390810124) (lf 68727329415221) (lf 68727329415221)) (lf 878287698908119056))) (node (node (node (lf 4764852231) (lf 878304193998700596) (lf 4764852231) (lf 4764852231)) (node (lf 64324987412501) (lf 1135002771931463726) (lf 64324987412501) (lf 64324987412501)) (node (lf 104576584825608357357961290) (lf 909834881834975295) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8658067577) (lf 111055640805412) (lf 8658067577) (lf 8658067577))) (node (node (lf 14026940559) (lf 119853210615875) (lf 14026940559) (lf 14026940559)) (node (lf 16845856947) (lf 1135019264605601868) (lf 16845856947) (lf 16845856947)) (node (lf 1925351) (lf 134155384815724) (lf 1925351) (lf 1925351)) (node (lf 3522863) (lf 882806686598234154) (lf 3522863) (lf 3522863))) (node (node (lf 1286173) (lf 9298140877041540218896) (lf 1286173) (lf 1286173)) (node (lf 12027736550504384708614) (lf 1099000913752653832) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584211051) (lf 9002893888271801679880) (lf 7584211051) (lf 7584211051)) (node (lf 3539297) (lf 1044949475913433156) (lf 3539297) (lf 3539297))) (node (node (lf 1035927981531652258) (lf 8053850136) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 120960239378628) (lf 115461539381284) (lf 120960239378628) (lf 120960239378628)) (node (lf 7986896983) (lf 1044956066809085964) (lf 7986896983) (lf 7986896983)) (lf 107212852920344))) (node (node (node (lf 1677860873) (lf 107214598225974) (lf 1677860873) (lf 1677860873)) (node (lf 1499191) (lf 981883681256456244) (lf 1499191) (lf 1499191)) (node (lf 68725987057755) (lf 1098986069003329604) (lf 68725987057755) (lf 68725987057755)) (node (lf 3219847) (lf 1044936275599491108) (lf 3219847) (lf 3219847))) (node (node (lf 12013756563) (lf 837748699420622864) (lf 12013756563) (lf 12013756563)) (node (lf 16980123805) (lf 119853210615894) (lf 16980123805) (lf 16980123805)) (node (lf 7315693605) (lf 6567707497755597504520) (lf 7315693605) (lf 7315693605)) (node (lf 3408193) (lf 8117396152626348228658) (lf 3408193) (lf 3408193))) (node (node (lf 778273) (lf 95663283355672) (lf 778273) (lf 778273)) (node (lf 1908945) (lf 14966980620) (lf 1908945) (lf 1908945)) (node (lf 8855513644349823500462) (lf 747678904554258444) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3482023) (lf 8560280153176907939914) (lf 3482023) (lf 3482023))) (node (node (lf 1333122668064718856) (lf 8855274910680699322396) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 14027448525) (lf 1004403883113906214) (lf 14027448525) (lf 14027448525)) (node (lf 8389615731) (lf 747678904822841364) (lf 8389615731) (lf 8389615731)) (lf 119859854393368)))) (node (node (node (node (lf 1138823) (lf 107212853395484) (lf 1138823) (lf 1138823)) (node (lf 16174669969) (lf 9298140883638609985564) (lf 16174669969) (lf 16174669969)) (node (lf 1728709) (lf 108864469516330) (lf 1728709) (lf 1728709)) (node (lf 14020102025499227619420) (lf 9002839851673342902292) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 9887797112474236461060) (lf 1080969474624847936) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 4362543159) (lf 8043699256020504772672) (lf 4362543159) (lf 4362543159)) (node (lf 16980353181) (lf 1099000918181838922) (lf 16980353181) (lf 16980353181)) (node (lf 3375385) (lf 1099005860212703268) (lf 3375385) (lf 3375385))) (node (node (lf 1677910023) (lf 7600842263873569800208) (lf 1677910023) (lf 1677910023)) (node (lf 1581241) (lf 127558314950719) (lf 1581241) (lf 1581241)) (node (lf 15503777959) (lf 936839991085285384) (lf 15503777959) (lf 15503777959)) (node (lf 3391821) (lf 8117450199120411656248) (lf 3391821) (lf 3391821))) (node (node (lf 2214830105) (lf 102262634922008) (lf 2214830105) (lf 2214830105)) (node (lf 129207314800843) (lf 1004410478975811604) (lf 129207314800843) (lf 129207314800843)) (node (lf 8255332435) (lf 1098969576328445964) (lf 8255332435) (lf 8255332435)) (lf 3506559))) (node (node (node (lf 4630618117) (lf 918841538044854318) (lf 4630618117) (lf 4630618117)) (node (lf 133602945179827) (lf 864786794020339758) (lf 133602945179827) (lf 133602945179827)) (node (lf 16443285653) (lf 1004410481391730744) (lf 16443285653) (lf 16443285653)) (node (lf 2105591) (lf 1098959680724369428) (lf 2105591) (lf 2105591))) (node (node (lf 13892706439) (lf 113260637192270) (lf 13892706439) (lf 13892706439)) (node (lf 106115288719541) (lf 105561170116672) (lf 106115288719541) (lf 106115288719541)) (node (lf 876647) (lf 1044956066809110620) (lf 876647) (lf 876647)) (node (lf 3260709) (lf 8560172046994641551398) (lf 3260709) (lf 3260709))) (node (node (lf 1269787) (lf 8855301925681393827856) (lf 1269787) (lf 1269787)) (node (lf 1459221259480481796) (lf 1004413776705437704) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 137454927306954) (lf 9002812823478508863496) (lf 137454927306954) (lf 137454927306954)) (node (lf 3440987) (lf 9003002001051137835064) (lf 3440987) (lf 3440987))) (node (node (lf 417827) (lf 113256140750872) (lf 417827) (lf 417827)) (node (lf 59928551661581) (lf 122607492284452) (lf 59928551661581) (lf 59928551661581)) (node (lf 13724918087124272316468) (lf 1098986069003108364) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 864780748316999696))) (node (node (node (lf 9597689991) (lf 981891933230809140) (lf 9597689991) (lf 9597689991)) (node (lf 64324987297813) (lf 8855274923874838855732) (lf 64324987297813) (lf 64324987297813)) (node (lf 138003542139083) (lf 122609506746436) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658034801) (lf 828760191729549348) (lf 8658034801) (lf 8658034801))) (node (node (lf 936836693155233928) (lf 131952334995552) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 16980123835) (lf 9298140910026889052236) (lf 16980123835) (lf 16980123835)) (node (lf 1990891) (lf 801715503818178568) (lf 1990891) (lf 1990891)) (node (lf 3424565) (lf 101162317971498) (lf 3424565) (lf 3424565))) (node (node (lf 51129505521685) (lf 783712100156669976) (lf 51129505521685) (lf 51129505521685)) (node (lf 14027382981) (lf 12818087948) (lf 14027382981) (lf 14027382981)) (node (lf 7449960527) (lf 909801898767892488) (lf 7449960527) (lf 7449960527)) (node (lf 3309923) (lf 990899677409542212) (lf 3309923) (lf 3309923))) (node (node (lf 3825524773) (lf 138546787581976) (lf 3825524773) (lf 3825524773)) (node (lf 61028197556239) (lf 127556167467044) (lf 61028197556239) (lf 61028197556239)) (node (lf 16577880247) (lf 134148204101644) (lf 16577880247) (lf 16577880247)) (lf 107214061027352))) (node (node (node (lf 1138699) (lf 107214866743354) (lf 1138699) (lf 1138699)) (node (lf 93696104730989123407757334) (lf 1135006070466150452) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718605853) (lf 122609506762822) (lf 68725718605853) (lf 68725718605853)) (node (lf 3318163) (lf 114362363183140) (lf 3318163) (lf 3318163))) (node (node (lf 15944596496403) (lf 79172890460176) (lf 15944596496403) (lf 15944596496403)) (node (lf 2072733) (lf 1080983764853325914) (lf 2072733) (lf 2072733)) (node (lf 16443580645) (lf 8559955857719852957704) (lf 16443580645) (lf 16443580645)) (node (lf 3522881) (lf 7453367409167124955186) (lf 3522881) (lf 3522881))) (node (node (lf 188431) (lf 1135002771930857496) (lf 188431) (lf 188431)) (node (lf 1044949476048404616) (lf 122610311200780) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 13577380161132323242088) (lf 909808493555515404) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3277173) (lf 990907380701823058) (lf 3277173) (lf 3277173))) (node (node (lf 10994736874783047434250) (lf 8043645193033766928412) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14027448465) (lf 1004411579695415334) (lf 14027448465) (lf 14027448465)) (node (lf 8255332443) (lf 747678909252026388) (lf 8255332443) (lf 8255332443)) (lf 13087211544))))) (node (node (node (node (node (lf 286725) (lf 783715955829489692) (lf 286725) (lf 286725)) (node (lf 11142328850567594852366) (lf 918820091662532636) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1080978823360118928) (lf 1004418176765280294) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 16846315739) (lf 1098959680723828756) (lf 16846315739) (lf 16846315739))) (node (node (lf 5033385995) (lf 918839888039215168) (lf 5033385995) (lf 5033385995)) (node (lf 100617327796375) (lf 864791192066850870) (lf 100617327796375) (lf 100617327796375)) (node (lf 12839492374438441861196) (lf 1044943972181205062) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 3293453) (lf 114362497417252) (lf 3293453) (lf 3293453))) (node (node (lf 10182836931263069331474) (lf 7084252365015470014480) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 516151) (lf 1135039055815114848) (lf 516151) (lf 516151)) (node (lf 7986815079) (lf 801715503818375176) (lf 7986815079) (lf 7986815079)) (node (lf 3260741) (lf 882803390747803698) (lf 3260741) (lf 3260741))) (node (node (lf 1319055) (lf 981883680853491736) (lf 1319055) (lf 1319055)) (node (lf 58829979639883) (lf 14966161420) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194345) (lf 101158828146700) (lf 16175194345) (lf 16175194345)) (node (lf 3449251) (lf 127557308350568) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1335435) (lf 1134996726765027356) (lf 1335435) (lf 1335435)) (node (lf 131954281660560) (lf 9298239962830412316700) (lf 131954281660560) (lf 131954281660560)) (node (lf 16443400389) (lf 127558314950698) (lf 16443400389) (lf 16443400389)) (node (lf 16980549853) (lf 882786898073387028) (lf 16980549853) (lf 16980549853))) (node (node (lf 5301739535) (lf 1135012667535679552) (lf 5301739535) (lf 5301739535)) (node (lf 66524279136281) (lf 927847082797678656) (lf 66524279136281) (lf 66524279136281)) (node (lf 778327) (lf 127558315802728) (lf 778327) (lf 778327)) (node (lf 3440925) (lf 1044926379994726438) (lf 3440925) (lf 3440925))) (node (node (lf 5838921751) (lf 9297942718657935556624) (lf 5838921751) (lf 5838921751)) (node (lf 565315) (lf 1004393985495842824) (lf 565315) (lf 565315)) (node (lf 13282196226605860044900) (lf 828737101985300488) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3490127) (lf 9002902921859335503928) (lf 3490127) (lf 3490127))) (node (node (lf 4362346521) (lf 105559559241752) (lf 4362346521) (lf 4362346521)) (node (lf 8634058123378647646346) (lf 1004418175557320724) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16443662515) (lf 114361557778444) (lf 16443662515) (lf 16443662515)) (lf 107214597963811))) (node (node (node (lf 13221568645) (lf 107214061436974) (lf 13221568645) (lf 13221568645)) (node (lf 8929061901273685835922) (lf 927837187193028654) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12618104422856248672278) (lf 1044940129259290680) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056415) (lf 114360349671460) (lf 2056415) (lf 2056415))) (node (node (lf 18143082815497) (lf 119859854393430) (lf 18143082815497) (lf 18143082815497)) (node (lf 12886417590) (lf 8043708269816829296716) (lf 12886417590) (lf 12886417590)) (node (lf 876579) (lf 127556167499880) (lf 876579) (lf 876579)) (node (lf 3162411) (lf 1044926380263669798) (lf 3162411) (lf 3162411))) (node (node (lf 6107389979) (lf 918813495263854608) (lf 6107389979) (lf 6107389979)) (node (lf 1613957) (lf 990896930509520904) (lf 1613957) (lf 1613957)) (node (lf 62129722662989) (lf 828737105475076104) (lf 62129722662989) (lf 62129722662989)) (node (lf 3318163) (lf 936859786321412164) (lf 3318163) (lf 3318163))) (node (node (lf 3691372583) (lf 131948912230424) (lf 3691372583) (lf 3691372583)) (node (lf 121510062301387) (lf 122608700391460) (lf 121510062301387) (lf 121510062301387)) (node (lf 16443547829) (lf 1098989367538040844) (lf 16443547829) (lf 16443547829)) (lf 107212048171024))) (node (node (node (lf 11208417415) (lf 1080962874132160564) (lf 11208417415) (lf 11208417415)) (node (lf 12148170901) (lf 8043699249423435006004) (lf 12148170901) (lf 12148170901)) (node (lf 9224371956933029675210) (lf 1044942878508122180) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8657838145) (lf 97863783039012) (lf 8657838145) (lf 8657838145))) (node (node (lf 5570207763) (lf 138551552344160) (lf 5570207763) (lf 5570207763)) (node (lf 2072763) (lf 9298239989218691383372) (lf 2072763) (lf 2072763)) (node (lf 8929278100447367282850) (lf 990866690986311688) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359035) (lf 945866977925742634) (lf 3359035) (lf 3359035))) (node (node (lf 10478164982626875817996) (lf 981870486713761816) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1908935) (lf 105015306240012) (lf 1908935) (lf 1908935)) (node (lf 16175194319) (lf 1098992667415445512) (lf 16175194319) (lf 16175194319)) (node (lf 3260781) (lf 8117477228414757322822) (lf 3260781) (lf 3260781))) (node (node (lf 7046750217) (lf 7527082315773431414812) (lf 7046750217) (lf 7046750217)) (node (lf 131405666967695) (lf 134148203995172) (lf 131405666967695) (lf 131405666967695)) (node (lf 66528306077753) (lf 882786895388770324) (lf 66528306077753) (lf 66528306077753)) (lf 105557613084696)))) (node (node (node (node (lf 286739) (lf 878304192388087836) (lf 286739) (lf 286739)) (node (lf 16040452239) (lf 918820093944234012) (lf 16040452239) (lf 16040452239)) (node (lf 12470512453668972421186) (lf 1044957720237375526) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2072701) (lf 8560090972305744085012) (lf 2072701) (lf 2072701))) (node (node (lf 111061010333835) (lf 927848738507571264) (lf 111061010333835) (lf 111061010333835)) (node (lf 9076653869361651925142) (lf 864793389479493690) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980353243) (lf 122608834936902) (lf 16980353243) (lf 16980353243)) (node (lf 3457297) (lf 127557308317732) (lf 3457297) (lf 3457297))) (node (node (lf 10537312403) (lf 702640713149677584) (lf 10537312403) (lf 10537312403)) (node (lf 1564855) (lf 122605479125012) (lf 1564855) (lf 1564855)) (node (lf 16040927463) (lf 114358336389128) (lf 16040927463) (lf 16040927463)) (node (lf 3211591) (lf 114361155551282) (lf 3211591) (lf 3211591))) (node (node (lf 1269903) (lf 864791188308672536) (lf 1269903) (lf 1269903)) (node (lf 99740291179273090748661770) (lf 860278798225293332) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 17248952529) (lf 120952453365772) (lf 17248952529) (lf 17248952529)) (node (lf 3375485) (lf 1099005860212736104) (lf 3375485) (lf 3375485)))) (node (node (node (lf 7158066364012550996100) (lf 878300895061114926) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 32439150206995) (lf 810743596881182766) (lf 32439150206995) (lf 32439150206995)) (node (lf 2007261) (lf 1004411580500721714) (lf 2007261) (lf 2007261)) (node (lf 1056879) (lf 909808495837659156) (lf 1056879) (lf 1056879))) (node (node (lf 5301723143) (lf 112163272966220) (lf 5301723143) (lf 5301723143)) (node (lf 3825639449) (lf 105559559422016) (lf 3825639449) (lf 3825639449)) (node (lf 1585337444088922204) (lf 134154378182751) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3359007) (lf 936849888703348774) (lf 3359007) (lf 3359007))) (node (node (lf 18143619751945) (lf 810727105817378832) (lf 18143619751945) (lf 18143619751945)) (node (lf 1614019) (lf 860288693024784392) (lf 1614019) (lf 1614019)) (node (lf 1925227) (lf 990866690986557448) (lf 1925227) (lf 1925227)) (node (lf 3277139) (lf 990906279579582520) (lf 3277139) (lf 3277139))) (node (node (lf 6510092321) (lf 112155958018072) (lf 6510092321) (lf 6510092321)) (node (lf 59928551710789) (lf 122605479493652) (lf 59928551710789) (lf 59928551710789)) (node (lf 9224480056519836713138) (lf 1098979471933243404) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 13087014947))) (node (node (node (lf 2617319431) (lf 107214061633582) (lf 2617319431) (lf 2617319431)) (node (lf 64325255864371) (lf 1080959575597514798) (lf 64325255864371) (lf 64325255864371)) (node (lf 67626206978123) (lf 1098979471933562936) (lf 67626206978123) (lf 67626206978123)) (node (lf 1958079) (lf 1098969576328445988) (lf 1958079) (lf 1958079))) (node (node (lf 1224996691971784712) (lf 13087211606) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 11585104751532957909018) (lf 112156629188684) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1990885) (lf 1099005860212703327) (lf 1990885) (lf 1990885)) (node (lf 3359023) (lf 909824986230177834) (lf 3359023) (lf 3359023))) (node (node (lf 14698111115) (lf 79171280355344) (lf 14698111115) (lf 14698111115)) (node (lf 12027736550504854511682) (lf 105012488142856) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13429788191944845590604) (lf 8117450172732132589576) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3473761) (lf 9002920942854914785348) (lf 3473761) (lf 3473761))) (node (node (lf 100617059360903) (lf 119854821228568) (lf 100617059360903) (lf 100617059360903)) (node (lf 114362968260804) (lf 122609103093796) (lf 114362968260804) (lf 114362968260804)) (node (lf 8121147495) (lf 13959528460) (lf 8121147495) (lf 8121147495)) (lf 1134996725959720976))) (node (node (node (lf 1140924423) (lf 107214464286772) (lf 1140924423) (lf 1140924423)) (node (lf 16443187381) (lf 927840485727911988) (lf 16443187381) (lf 16443187381)) (node (lf 9224371956382669815962) (lf 107759388057668) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162371) (lf 114361557778468) (lf 3162371) (lf 3162371))) (node (node (lf 12013707411) (lf 702640708586242064) (lf 12013707411) (lf 12013707411)) (node (lf 16980123829) (lf 981897974907617358) (lf 16980123829) (lf 16980123829)) (node (lf 7047258149) (lf 666607514057605128) (lf 7047258149) (lf 7047258149)) (node (lf 3522875) (lf 134154378182698) (lf 3522875) (lf 3522875))) (node (node (lf 270363) (lf 1134992876326060056) (lf 270363) (lf 270363)) (node (lf 14027366537) (lf 107758515421196) (lf 14027366537) (lf 14027366537)) (node (lf 16040911055) (lf 9003056017858387312648) (lf 16040911055) (lf 16040911055)) (node (lf 3375473) (lf 1044949476316086346) (lf 3375473) (lf 3375473))) (node (node (lf 7046897673) (lf 8855247889082935050268) (lf 7046897673) (lf 7046897673)) (node (lf 8781650092566125297806) (lf 860285396503117862) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13872528070710259417144) (lf 1044916484390027284) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 113262784528408)))) (node (node (node (node (lf 1204357) (lf 927831143905607708) (lf 1204357) (lf 1204357)) (node (lf 1433745) (lf 981870487116922908) (lf 1433745) (lf 1433745)) (node (lf 14698569875) (lf 1099000915765919782) (lf 14698569875) (lf 14698569875)) (node (lf 68727329366109) (lf 936849887495389204) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 9887797105876965343236) (lf 981891934036115520) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 35737953558581) (lf 918836585008037946) (lf 35737953558581) (lf 35737953558581)) (node (lf 139103053766813) (lf 1004418179181199434) (lf 139103053766813) (lf 139103053766813)) (node (lf 3277077) (lf 120953527566372) (lf 3277077) (lf 3277077))) (node (node (lf 810733704834072708) (lf 6862972500923845558288) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1441222253865320504) (lf 122608834625599) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 16040911015) (lf 1098953083654012936) (lf 16040911015) (lf 16040911015)) (node (lf 3260747) (lf 7453367412465659838520) (lf 3260747) (lf 3260747))) (node (node (lf 1826967) (lf 1135007169977434136) (lf 1826967) (lf 1826967)) (node (lf 113813212455051) (lf 828743699524943892) (lf 113813212455051) (lf 113813212455051)) (node (lf 7852679219) (lf 828753594659684364) (lf 7852679219) (lf 7852679219)) (lf 3359103))) (node (node (node (lf 4630585349) (lf 864786796906020910) (lf 4630585349) (lf 4630585349)) (node (lf 92487031301390908245950482) (lf 7600923345159537033262) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 2007189) (lf 122607492759602) (lf 2007189) (lf 2007189)) (node (lf 974911) (lf 114359142285332) (lf 974911) (lf 974911))) (node (node (lf 11745222795) (lf 112163273244748) (lf 11745222795) (lf 11745222795)) (node (lf 8120705081) (lf 981890279936835648) (lf 8120705081) (lf 8120705081)) (node (lf 1585337444088922144) (lf 115455969452114) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3522847) (lf 7453367402570055188518) (lf 3522847) (lf 3522847))) (node (node (lf 10330428896601853558792) (lf 7600923328666862616592) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1613893) (lf 891817738707189768) (lf 1613893) (lf 1613893)) (node (lf 7181262891) (lf 7231925392399170682888) (lf 7181262891) (lf 7181262891)) (node (lf 3490135) (lf 9002956965054864048184) (lf 3490135) (lf 3490135))) (node (node (lf 303139) (lf 112158239719448) (lf 303139) (lf 303139)) (node (lf 59928551710733) (lf 12818137124) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727597867109) (lf 990899676335603724) (lf 68727597867109) (lf 68727597867109)) (lf 783715955024183312))) (node (node (node (lf 4764917767) (lf 878307492533633076) (lf 4764917767) (lf 4764917767)) (node (lf 31339638464533) (lf 6863008549512073887796) (lf 31339638464533) (lf 31339638464533)) (node (lf 104576584825608357357961242) (lf 1004413780731969604) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8658067569) (lf 13958987812) (lf 8658067569) (lf 8658067569))) (node (node (lf 10805715081) (lf 119859854442586) (lf 10805715081) (lf 10805715081)) (node (lf 1126004372998078618) (lf 981896875395989580) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1990887) (lf 666607512983797768) (lf 1990887) (lf 1990887)) (node (lf 3162419) (lf 909828284765110314) (lf 3162419) (lf 3162419))) (node (node (lf 15944730714125) (lf 1080943082923098128) (lf 15944730714125) (lf 15944730714125)) (node (lf 15503843527) (lf 105013292728332) (lf 15503843527) (lf 15503843527)) (node (lf 7584211047) (lf 936857583271591944) (lf 7584211047) (lf 7584211047)) (node (lf 3162467) (lf 114362363510852) (lf 3162467) (lf 3162467))) (node (node (lf 1035923583015338118) (lf 138546787385368) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1695823) (lf 122609640030244) (lf 1695823) (lf 1695823)) (node (lf 7986798679) (lf 120953527566348) (lf 7986798679) (lf 7986798679)) (lf 95660598911000))) (node (node (node (lf 9731907719) (lf 864793393975787578) (lf 9731907719) (lf 9731907719)) (node (lf 31339772796967) (lf 981883682867068980) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555816989) (lf 1099000917779185732) (lf 53332555816989) (lf 53332555816989)) (node (lf 3227907) (lf 101162317971492) (lf 3227907) (lf 3227907))) (node (node (lf 14161240211) (lf 864770297587499024) (lf 14161240211) (lf 14161240211)) (node (lf 1482909) (lf 131948912312406) (lf 1482909) (lf 1482909)) (node (lf 7852564549) (lf 6789068426640514777096) (lf 7852564549) (lf 7852564549)) (node (lf 3440961) (lf 8560118010396182773810) (lf 3440961) (lf 3440961))) (node (node (lf 221207) (lf 95663954444312) (lf 221207) (lf 221207)) (node (lf 1712265) (lf 115461539381260) (lf 1712265) (lf 1712265)) (node (lf 1974385) (lf 801722100888010764) (lf 1974385) (lf 1974385)) (node (lf 3506545) (lf 990902975944425546) (lf 3506545) (lf 3506545))) (node (node (lf 1333122668064702472) (lf 837755300651417628) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 132505178595533) (lf 882810541465698342) (lf 132505178595533) (lf 132505178595533)) (node (lf 8389615723) (lf 6789149498030877360148) (lf 8389615723) (lf 8389615723)) (lf 13087014936)))) (node (node (node (node (lf 1204359) (lf 981891931620196380) (lf 1204359) (lf 1204359)) (node (lf 1581201) (lf 1080949679992864796) (lf 1581201) (lf 1581201)) (node (lf 2007251) (lf 13959421994) (lf 2007251) (lf 2007251)) (node (lf 14020102025499227553884) (lf 7453367392674450538516) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1171471) (lf 1080971125838446656) (lf 1171471) (lf 1171471)) (node (lf 35737953558553) (lf 918839883542921280) (lf 35737953558553) (lf 35737953558553)) (node (lf 1135028616763637916) (lf 115462680338514) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3424537) (lf 134148204101668) (lf 3424537) (lf 3424537))) (node (node (lf 3691192343) (lf 783705505771405328) (lf 3691192343) (lf 3691192343)) (node (lf 17248559289) (lf 122604673400840) (lf 17248559289) (lf 17248559289)) (node (lf 1908841) (lf 8117315064743311228936) (lf 1908841) (lf 1908841)) (node (lf 3359055) (lf 8560172056890246201400) (lf 3359055) (lf 3359055))) (node (node (lf 2214830097) (lf 918839882200645656) (lf 2214830097) (lf 2214830097)) (node (lf 120410416439435) (lf 1004411578487455764) (lf 120410416439435) (lf 120410416439435)) (node (lf 8255332403) (lf 882803388063301644) (lf 8255332403) (lf 8255332403)) (lf 3539327))) (node (node (node (lf 2483200005) (lf 95668451065902) (lf 2483200005) (lf 2483200005)) (node (lf 6863008549520194945170) (lf 9298023799943902789678) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1098999269451923604) (lf 1004411580903374904) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2105567) (lf 91262283989028) (lf 2105567) (lf 2105567))) (node (node (lf 13892968591) (lf 113262784675918) (lf 13892968591) (lf 13892968591)) (node (lf 105565532897460) (lf 1135012667535917120) (lf 105565532897460) (lf 105565532897460)) (node (lf 942183) (lf 1044957723861254236) (lf 942183) (lf 942183)) (node (lf 3309861) (lf 9002893904764476096550) (lf 3309861) (lf 3309861))) (node (node (lf 3959660571) (lf 864770301345923088) (lf 3959660571) (lf 3959660571)) (node (lf 11953940561512599404548) (lf 122609506254856) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 68727060930667) (lf 7231952413996934955016) (lf 68727060930667) (lf 68727060930667)) (node (lf 3490139) (lf 1044936275868319800) (lf 3490139) (lf 3490139))) (node (node (lf 1368227) (lf 113257751363608) (lf 1368227) (lf 1368227)) (node (lf 59929625468941) (lf 105015708942372) (lf 59929625468941) (lf 59929625468941)) (node (lf 13724936101522781798452) (lf 114362765885452) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 878307490117713936))) (node (node (node (lf 10134560903) (lf 98962489376803) (lf 10134560903) (lf 10134560903)) (node (lf 11363716797751741530132) (lf 837768494790950964) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 121510733373595) (lf 945863686705791044) (lf 121510733373595) (lf 121510733373595)) (node (lf 8658034785) (lf 882803388063301668) (lf 8658034785) (lf 8658034785))) (node (node (lf 1204243) (lf 131954482479200) (lf 1204243) (lf 1204243)) (node (lf 1532085) (lf 1080976068271931468) (lf 1532085) (lf 1532085)) (node (lf 1925315) (lf 828737101985054728) (lf 1925315) (lf 1925315)) (node (lf 3359031) (lf 1098979471933243434) (lf 3359031) (lf 3359031))) (node (node (lf 51129505521677) (lf 810733698323546136) (lf 51129505521677) (lf 51129505521677)) (node (lf 1630405) (lf 6375637004) (lf 1630405) (lf 1630405)) (node (lf 7449927727) (lf 945870280084570120) (lf 7449927727) (lf 7449927727)) (node (lf 3342691) (lf 1044942872938086468) (lf 3342691) (lf 3342691))) (node (node (lf 2617548809) (lf 6641611578635998052380) (lf 2617548809) (lf 2617548809)) (node (lf 12322920488879339945998) (lf 127558314950692) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577781943) (lf 747678904554389524) (lf 16577781943) (lf 16577781943)) (lf 107214463729688))) (node (node (node (lf 2885787659) (lf 107214866939962) (lf 2885787659) (lf 2885787659)) (node (lf 101717107957927) (lf 1080962874669400116) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057741) (lf 945864779774967878) (lf 68725987057741) (lf 68725987057741)) (node (lf 3326211) (lf 990899676335603748) (lf 3326211) (lf 3326211))) (node (node (lf 15944596496389) (lf 1134986279256260624) (lf 15944596496389) (lf 15944596496389)) (node (lf 1135012671697354908) (lf 119854821277786) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 16443547845) (lf 666607518889443336) (lf 16443547845) (lf 16443547845)) (node (lf 3547567) (lf 936856486578520114) (lf 3547567) (lf 3547567))) (node (node (lf 516119) (lf 819754091852234776) (lf 516119) (lf 516119)) (node (lf 1663051) (lf 127556167467020) (lf 1663051) (lf 1663051)) (node (lf 1657386792662171752) (lf 114359141564428) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3309941) (lf 115462680445010) (lf 3309941) (lf 3309941))) (node (node (lf 10994736881380117200906) (lf 864776896805077020) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 132505178595473) (lf 1004413778718703654) (lf 132505178595473) (lf 132505178595473)) (node (lf 8255332411) (lf 801722100888190996) (lf 8255332411) (lf 8255332411)) (lf 138546786885656))))))
set_option maxRecDepth 524288 in
private def p23162 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d5a33fc7990cfd1ce63cc87388e671e64399471f8f321c7a373c7990dcd1b7e3cc86de8ebb1db43be47458eda1d123a1c7810e851a163c086848d6b1e3435a466f8f1a19ba395c78d0e5518ee3cf863a8eb71e7431d47598f3618ea3abc7970c7513263ad84c88d6f1d6426446b58eae1322359c75f09911ac63ae84c883031ad40c046af8d660602352c6b703011a0635881808cff1abc0c0405b8d02016a008c67f002119ee33d80108cef19dc00846738ce60042337c66f002112d60d184a3096a1d2c3c986a5027e05943c885fb0c3a1d243cc86e704aa0b3e18282ce85a30c141684457894a115a222c4a70889111e25384468893129c22443e189520f821c6c32b07190e461958390882b0cb420a44b3894612ca257c4a3095d12c625184b0a07706bc81d454d895615326e2c1bf1b893ffe28e8ffea0ab06b48084f918cce3e42801c5ad20053f161938fc4a0a713d47e84fc383823f0a7f1c3051fc5084e188821287e712b41f944678956119a1d4c33307510e8e19983a287430ccc1d043ed895a0fb21f5c4ad07d50fc625683f0851b0c3c1464291861e0a42149c30f05250b5e18682d683b306fc0ec41d5837e07520edc1bf03b508fe0e0823e848707041214419866a10620e9c1bf03a50a2e187828a851f0c3c14742478382091a120c1c1048109160e0824486b70cc41ad43a586660e921d3c333074d11be255846e88d712ac2354469895611a2236c4ab08d902ee19880ba9fbf07047ef5051808a375c08b504f826a41363a6869f8f0e1a7a825c041067941260738a86a08f13f4296904589ae1722362c7870d891cde3a987368dc31e1c3705043890629ea820c5bd067a1c243bf503f81ca2a1a81ec6990efd08463288211033502ee034851d06b502de05d80b7005d0cf6193833ca077128c33384b2a073068481bc13f02c940d60d1875502ca1ab637f86ac8acb06bc7f244b7894612da2b1c5650ac6139a819c74d0f0b1e1c3c2498f85760a9415b898ea0630aec15b87e8a05f144c296502d80c240ae022807a9b8f0ebc1de8dc6a0531b5c38050278c7a190c3144a87864e01040849017067926565438994a04b228c15a87fc9fcb128c33384b31fca0c6a4acc9d500ea2562811c53300fe13240fe875f0d9b1bc43664a87856a0a8c5434995932a0a744d54fab8036008c03d4dd7803e01ea6e2c06103b1370628d85170ca108de0de82369b7706fc28981d48d9f160c7d586ce9b6f029410445718caa16e430e456d8ae215b42734a5b837601fc0ff429f853e296c6db83af1bad296e14f8a5b075a36ea6d8c4ed0679296e1d9829e92ff0e9c1d483e307a90a7e6e28dc1077236c214cc29912fe0a7c52c82b914b50a7e14f82a714c925fe14c898b12fe0a844c050218cae18727aec3b507623d7280fc03d067f13cc19f4671877a13cc2998327037601fc01e86708e131d1c3844fb781ce00fc12e8fbf1f6e042234cc7470d3140762c585870ca1406e15d85bca0330c9c1dd81611f8a3f7480bc70b0d371bc434d501587720eec675460d89aa135c3064f998a3a3e62809c65b0631404625186630969403e27a8533037601fc7e881fd1f4e1ae2806c331095a0d6a805c08903f91b5e3c686d6a01340240f481e31c89402675681df1cd5401e80384f909ea3d8a803ce8309e23a12802d0051eae13dc7c5500589e213cc7ac500381f2106213dc30704f53e461818f90867700dc19d5001837606f47684fff84fe3e627fec6f303331e6436741898312066406e4163894612d40b18ffb8e963fe63c986a49fef160c7d5871e83af06fc0eb4f99837e3e627f6cdcf1eae3fb47a34dcf9fee0ec41d78dce9fef3dc41de8dbe9feb14ec1d283a1004e181c2734ff383be3a427f8c4fd0a593fbe0a084589fdb0edc1d78db29fd7156c2c143ef895a02fc1f74fe99a9a35941de8ce49f073e0c7ab83bb1b9d3e0e1dc83bf1b65372e6e58f83077a3d4a7f3c4a3035e3e4425a8fe58df61d463a987509fc7180c0a382ce9fc33ae40ef8e7c9fbf16b407c82429fbb0954072810a9fb71c0419e4fd98eca1aea7ebc617077e153a7eac70d0e010ce619383389fa7185c2df4fd1836e00ec0e14fcf864e0cfa7e6c5330a953f2e19d854f1f931c143b2c7810ec91b1e7e486c68cf319e43be85be8ce307fc36386710e020cfa38ac7151f931e343804fc782c2026a7e2c4f700820cfa7e1c5ab0c1609127e0c0e702153efe27c825d03853ef60d1818109661abc3cc87489f770cb42ca80e708293ee60858fb78d7a1a5e3b686969f6b04842e881390bde154635087530f111536302846a8977154425d854c9f6714c41d9854e87df15cc1f74fb1895a15cc1f94faf895a0fba389c7470e251c6638c86c69f5b18ec2c187971f571e643b74fa98f1a1c52386c6710e193e9e3c686c69f4b09b47d1c31d05911cbe33c872e8ec314241a946758cea1d8236cc6790db11c3e33a870e8e331e343b1467d8cfa1c62361c78d0d853e860688f9f8e9e1a3e3ba868e9f3b04ac094802e9f3702940674f9980d2076218dc30306350a667cc829905660a6c4c742999f322a1c14c89aa9f330ab414b82ab13293e5e7cb8f2b077a3c5a7cbc3b707623c827cac2ab055a1ff27c9cf931f2a00c401a8d729f2b3e4c677803b19ad3e4e0198039007e33627c8c1af0631) (q (ReplayFast.packedGroup 6 0x1bb2368c6e90da1149e09f85fb0a4e059a867c69f0d0112d624184b4a19b00f4865cfcf2193025c863c6890e15431633d86caa18711d481d50c18bee12ca85fc69f0dee0c6285ec7350e990d661ac83f0a177358c68781e11a3942e639d874aa16f069403a80cea16b0c6c0b386ab0df542ce24c83d4a1633f9419e4fe78a923f9a857c7330e9212da856c19b050e084a357c68f0d5d42ae39d8720925f24bc18c50a98702429e2b083de8b5316a432842078ac2081a852c66f0d72070a7f3c0a50ab63f9a851c13f02cd42863248212a13f1964259509d8e9e1db43478749033202942ad909b9fd61e340f380cea13304fc2fd82d0a12f196c18d861f212b1d7c37a508d8c0a41f60a5907ca09b12dc8268138822304440b6506386fe0f7a818c229059d3f96360870a950706643454a7b8c060e0422c4a778632417409c4a719f3a0a42535c229051929960d0909493e3182c23745d98bf604fc18284830cb2068c25187490e961b9c7fc875f05a20b3c0b281670c3e18747ae807f0a66165c07280910a961d8c7d386d70d6a07f411b85d90abe1d5a437c55914e121ae18d898b01991ab634f81348a4f187c356879487332a0c17e8a830a4e29ac3348a7b10de21ac4f88a6508e211dc53b8605212e418c1cc4a6594f627c40d18fe5211a2992535ca8305fa29ac5418a7b206227c284bc4710b8218a2541c52714f6423453281af15063f9423f8a6b0802424a84ac4831fc9424e2389072a123051c22c508f80c2075a846c2210a4d422e28981d6a113048409c50878cb60c6a236c14b08d942162ac83dea107063c06e5081828211f483cc5f908b129fe0f68d648a4f149c17e8a7f13e241e453281a10cca41dc37d8751096e29ea83fc0a70ab2033c0f68582a0fb0e4c236507b9fb2153a83cc2f30a4f29fc541865714f6149c53281af14630c6c497c6fb0ea212da293c2f10a4e29fc541865713e229ec24181a309663f943a4874f14ca06643b6821f042a24bc518855b1fd607843c6462f872616160a8860b08d915fe2c2862f0afd41de0d09074a063068c2409030a0eb199418d507386820f524c5c6910df5149e29382fd1315158e333831a8733158c1a08401079616441cc852909cd41a61fa83d4a0c7170c31450319fca418a538c0a707bd262e4f88a7b20d212045358471206224bc4c5807503460d041ea840107ea29fc538866320e3029c837d061019d41b634780cea0d71db42c1503194f627c48189069090229ac1a0840307a941a6818852713160bcc53282c9056a39ca818c98b14f6149c2389030a0cf059c7fd84b2a0630bcc53286672061419637e8778a0c70bcc53250618d1e1d3c25b505fa04612da82ec6a10df5416e04f80cea0b315642c150438966408e3a88776a0331c7c3454fdb8ac20822539c69b0d65297e06786930b0521b634786a890d31cbc38347038bf2115a293c98b0e062994541865b0a4e416415a81a703620c5c49786f700ea1a7c09c812114e51c0e1788527a032149c54185f513e229ec32c848309460b6c10f82150442297c4978a3114fe0c1409f90550ab61d243ab86e70b360b3a33ac4b30c37187c2fbc75f0e9514fe82a8f9f019d149e4c5902315063f6c532865b1f4621b443481a7056a0c6437b86f50d8a1d7c53d9059036224bc03a81f103ee142c821847f14d60d0473584ed06721c0438387030d6a1d7433a85f70b7a149c29f861aa0b329ec541865b034e0ad418c86fb0ea21bdc34f903b08e211d453b814b14e6048409a905781f605b2821c65b2063069c15a902586321bec3a884b2a0473f6c80cd01914c9407e38486b08d9b1b34359501993e22a0c4c58a7b0cb6068415a83190df61d447db50138eae1d22805c67f0e913f6e1788fda80bb017402f819a9feb19ec3584fa19f4241527f7c1810eb53f9e06685810d271a4c3bc4fdd8ace0fc27edc9f11506410c4c58a8313e229ec53986590242087c49782db042a297c5188305027e02946d84fd7803a01ea7e9c5670b213f2e2fc87609f7f029c0674fbd8cb23ede24184b29f371bbc3aa4f8381f216b41224f5d8c3a13c430f4dcb89ee3f6a108c311042136de0dd902292ff0ccc4bf4db189463ef24cac3271f95058e0d18162931f13c47e9479f89e23f5a3cec3031fcd1e6e7c18dca8f330edc7ae4797877a407a3c9c0371b611e4681890248f1b0c246db4787931e26523c0c30320251df60db8fb6867f0c9c19f433b864e0cea3bac04120311dce29b900a8ec312947f7475386521d823a3c03f1f7d1cfe1998ff48dff01047ee42078612081a0ffc1bb03fd07f60dd81fc86ab06ac7cd434f86520d3a183c32906a909f6183827c839b06e40e64209861208221c7c32b071d070e0db81c2847306f411c431986060c6218bc303062d0c56181831488270cb4209435186520d421a9c32906a5103e196840e88230cb42084459894a11621efc4a907bd115625284548d4b1bfc35246fd8dfe1bf2377c6ff0ddd1b9637f86e48dab1bfc36a46938dfe1a4a0c0c75303011aae3a986aa8e4f1d4c39346f18ea61cfa348c7530d211a863a986a080231bc400846c18de21b02344c6f10d1119ee3a3867a8d0f1d1c343476d8eea1dca392c7750e491b763c386dc8e6b1e1c39a475f8f261e4239dc7930e751c763c9871c8dd31e4c37447578f32) (ReplayFast.packedGroup 6 0x1ad42998c2496770f5c1a94a8580fe025a11ac23517aa2a1488a8b30950b2a1459bd115169d2a16542853317b12a165428b3b17ca168459b4b3ba22a2cea59bc043061e0c440e981d5222a2cdc00e84d516821c341d3870108b63f3c1dc8b4697cb2a141938bf7037a1adc3878b3796260c3c18881d303aa4454025801d09aa2cdc59d83a507ae1d4a542c043064e2fdc0de83af0a622f941168a850d612fde589830f0622140c28481db00c22cda5f2c3af152b010c54a4a858e123f3a116c30d061e08c41168a8497b344545944bd5846a44545914235837a2c4c187831103da074c0ea8bc317922f945f0804b003a13542818327006e2edc2998233179a0e941eb87530e1a1c3c38086b7067616845ec8bd4846714cc19381bd061a0c3c1d780891f9e1c0435a866f046a08cc5424bd9877210945ec4bf38a661ad25f7c6d501512fae1b58bb3861e0c2c3c382c718812e3e25480b103012d8e33d86be96270c3c188851d00d2076a36ac30f062236ea054c0a90da92a567e7911d0e15229e284834e8db7022429b839083f3020404d40a9a0f6229c35c86d70d7a1d740fc8249176600fc35f86990216042458980a9152a3052054c0a9034207e412486db0b7e16f432d82b906322fcc37b82610dc22fbc8798236952b2a548924b1397662a5460484fb09f22fdc21c8c14914f2ecc01f81f90492229c0e14a95976606dc54a8c150e8e2a5460a86db03f2092435e875d22312a565d9803f03f209242198bf709f62a5435f81c2952b2ecc27d803f0e123f3c1dc8c1095130ca4028867a81532ecc0548c0d09de07e41248a89007e070c35f869920f6042c54a8bf716c62a240b0842d18112a565b18bb30152303427781f904922a2401f81c30d7e1c24193879718212a260fc8b8f04da2ecc0548c0d03d62fca054cbb30152229e27d84f917ee10cc60a40a997661b5401f81f90492070c35f8beb182a301434c81f904922ecc01f907b021604240ce81b716260c34180830f06220c2c2e28ac5114e2a545448a3f21e604fc08f86e3030202b4054867a980b2fac60a8c05224544962178c08980b07e41348bef0b42107c602512397d630545d981f904921b5401f81c30d7e1c2434c86b90e5641ec085842f0daa41ec5d9803f1812121423e8fcf082a2fdc2138c0497d72ecc0fc82490daa00fc0e186bd0eba1b6c5f58c092233263c6084beb976607e412486d5007e070c35f870917d63f142168bf68db7165c36d8beea0f7039c0728c0520362fba5f5cbeb16c5406e186830f180303e42d6824697d730441de8bf706da300236dc30d061e164c2ca824701f2301236acb63171e07e460886db176609c460a84f904ce2fbc12490530daa406c35d86170eca152c5f590530d7e1a1c35c8fa70076403c52d807f222e0b342ad8097033e1e340b286ab0da5406e36d8bb303f2092482986d520f51b6e2998bea8dab0efc88c8c08854b1b5431d42a38b2e039415182370db61b5c34c877b20360422151c2a3054a4486084903d0b79446e2d38240a2330ef421d8bf6a22f01fc04d4a598a66296a52bc50914570144183429d9312261c23a898c83f30c34187830b053a2ecc0fc8bef04823f7c86b91170b4e30145c78a59182a1df415a911883f32ecc14e830f061607e460a825314b207ec5f982b7073107ee187830b057d07e65d9911b061e0a741888a2b061a295c5d9912116c630445f5803b20a607ec0fc86bf0d761a1c3b29123077a0efc5fb84391811448e186830b0a9e026c307815505fd44868908c1509f22eca890cbb309f610cc5fb511f8b2e16f288ec6c103850a76187830b057e44741858bf3053a0a8c4c0511ba22e2fbc187830b2235447688b8bef061e0c2c5d9911b8496446615f8bf2a22f0c34187824121ae169c5c78c1504ba2eca88ac30f062201840e951138ab616027eec3ff1fb9444618285fb0ead21ae0d5886aa21f1bf431d45a98b5616a2886c5fb0c3d429e70b8f3504ba39ba7dec0b1214d132639784c88bef19640d185f71f79437e0d680a721be12da885c1210cbe44260d49107826a1a7c3a684b6a20b0544305846aa2071964372510193160c6287fc13f0bf60b3a7b6c47307023db287ec341087d43ee0d684b6a1f304842e884468a4f121429350f788ea2b6a87acf9d005e08ec14750f3854e047c2e9827ca0b3149482c50f188ea25ba877c1a902713dde2e885ea81ef0a7c3cc8f49077a3dda079c0f701e6066a50ec47f090211cc50e50eda1da11fc2418962a1db26e4240896ea1d7197c826c1a9209943a60d3865b05560c621acc0bd0ace0d62873c9dd08ea273a84dc573017e0fc2848c6e90de9158e0d78562a11b180c8484493892642327f3c39307951aa60cf865701223f9a351c55b014a1a8c35481990d1e1db484d4f9f9f3e0332837c1ad20dd402e2518121201612da870d0e1029a08fa870cfdf21c20902872c1a31f79438e2fc861ea1a343440b250e18b5611aa7e1c6431f860a3a86fc3df0e4b1c943a750dd838a08a414950db8242060286cc22b059d176e09385daa1af03bc11f46e5896617de2fb861c8bb7129c18285db045609ec372863a9493029c0528a488ceb196433a50d5866a0ccc23450cf803e045a391d0cf02711ab609086ad0e451ca63528728a1a705340cd486d819e21b40b250d18d56))) (q (ReplayFast.packedGroup 6 0x2bc33747ff821e12644eb849b12de068c4018bad19a2275c08784710f3a27742e8865f09661ffc3a6825b0f0a17ba401c431021d1ffe216841b18d632d402084f701ce16544c242fb99a2043c17d8593885a31aa17dc4ab008213dc7e2870b0e0e1a6c3ae81090b7e037c0738593083232d2087ccbf09560bec1a6818b032605b421b8cbf19a2043c14ec6171995043e4c88bad197e12ac17d834d1702264c14e8cd102aa1e7425689d10ffe200c4e089d708e6043c5ef8253007630d44af8cb5081a112c64d8997048a135c26e83a900fa00748068c271912445c1a589c6932f32fc17d84ab05ca0d324c9c991175a32fc25582fb02260d324c8c18b197e12ac17d834d0326415a14ec4ab0539257e2558c4085f70bec4af898d85e60b224c3c3bb1f9d257e4af82fa930b042481e85be92bf191c31f826f0c510bee17d86470c7e18a417d8cd1197e12ac4af896521ce261423a85b9130d261662482b1131925964eb89890b7227524afccbf09560d340c58193022605b217dccbf095625944af82fb0b8a0d361a68985139a120c4e8498588ee11f44eb42fb92ca257c6248cbf032e192c25582fb04d20bb414789851322269415089ce930b12ac4c289a713260a844ea498588ea26b44cb82a121cd257e65f818b032612ac4c4898708ee257c21b816c92cb2f7c6248257086e2eb23cec4ab0f3a31244e189c5222a32fc23b847512ca272c4e482fb05ea261415689a2a22b1e74624842d18d610c420d842f175a32d466880e709ee096c54342078162081a878c291048142d60d18fb30965405e80b8104a107039c2ca8ff4a0f72e041de8ccaa0d7199c80dc1af125d3f96332855903563f6667a83189f73198c82a8fb3a046160a4e3c6850ced26ee33283168f3b271425589c3052a26ec4e382211346199c3ce847708ea259417e89ca9377271433184ad1376156414a85830ef21bf47c8831d134533d683586f8991706bc33385f908ea1e0484a861c98cf09fc15f4c41866a400a612c21f05912dde2798b76983b167c2fd8238966f11fc2f58967a06612ca374c3fb07e10d364b390f112d1060e0c1908283930784678412581020ed459b405b8d6a01fc0dd8fa714b607f4196872b0cde10542098125015a07241a68fe30dd2016a60acc1504a609546774c1599ea09746834c119f72414a606c6490b213026209800b060d3016302846697ef02041db809696cf02042988b6697df14240288352971309fc0ec4b6984a234f45b48b8383c234925b4c24904ae090c13f8d4896cf0edc1c74b5d84fe090a5abc3bd1f9d150e00e83a484ef00ec01a8ce083f72d740fd8276860313ec02181c284ef02a40ee8b6883f72d745b6830116ce2d5c13b81fb171109de12884fb008602a45c1827703850b365ea85ea84ef165c072832703721ae435f86bd0dae1a64384875d0dfe3f3c2df85430d6a142c166827683f709bc0fd46a7846e1b5c35c4279834242d213bc597046e08e42df85bd04ee09e484c86130bde1e1437542cd8b2e039435c86bf0d7a1b5c34c87090eba08dc11c86ff02123f3c2df85bd04ee09e4166819d090a19540b385ef0f0a1a9a5f5c0ed0b4210525f2cb8f0eb52f5637e878a979b198418c4bbb87720cfa029c1b90106014c008430186022d725a0c66f0d292c36186830f16190c06114830109f613e45a0826918e52dde7e78fc90a952c362d3826904810c0618081dd01510c065b68bc917762d5c0548043203606e45868b7716d22f345c4825d06021d1a5e6c30d061e169c132824086031654073832d015206e418086b90d7e1af439586990eba104c20a8fc1021216f42df85d1024217e423e8141033a19542f78fb50f12013c37881810cde021422c4bc9861a0c3c13390d6977707840544b478bce16f2367c7650d9d2cee299879e966f112c1c84b3182c2445a36acfd90a951b3e1c8809b08fa3eca327c3110616089a320c07f0d721afc35d8fa70d0e1d940fe80970a96153c2ad86570d9e1e32116c7690d0e2a12054c0a9045a2fbc88a864108020c441858403044d1906327864106220c2c0c48591044d08b605486d504592cb638986b08cf319e4388422d97d608b459684ef09da2f0a596cc6709f62f72116cbeb045a02a2589c0ed0cdd0b0e0908f770533154409a42358bce0e62119c299058630ea116c22d046609245a3823517ba094c619423584922d1c187830b046a2eec12782c1177d08d61248b47061e0c441298b2c846708cc6338bc3222a07b45984233845a2c4c11a859717aa08cc5e481ed1626322c5f28533183908ce5ea823317c207b459b423397aa14242cb81bd064e0c3c1888bf7222a2c8c028803703a6075400e84d5176e14cc11986b1179a1c4c59d83a497ef165c0f6911517ca14cc5944bd597ba331c88a8b4b16fe0ef48298fe5067508d65ea823518652f662a186b497ab2f5411ac30d061e0c445fb81d2845b0c341878311045a08d45ea8bd917ef007c12384d703a92f66187831103a52f56187831117762cb60e9806103da2cb25a3c30d061e0c440edc241047e135c00f81da96830c341878c73223630aa11ac30d061e319c5ee8ccd198e30cc19380430b4e090412481c30d7e1c243cb8b7e845b0c3c18881bd046a319c5ee8cc7064e44545a58b7f077a0cec380870b0d82414c11681d50a06) (q (ReplayFast.packedGroup 6 0xcac58784a10956112c2278ba7066a400c5ca81bd0b2e04942f185e50d6a14d41c3875b0e6e0f34222844700ae0d4a1e6c4ad15d611dc509426b895a142c2848b9101762e7a092c5970b76185c5d74123941e11dc57040eb86d62e9204ac531175d003621a86a1021e020c2108717064e13b401e83bb001a025464b8c9d0b2a3f3c38080eb0d6a06dc5e740eb895a142c2848bff017631ea04ac08309da1084075809503da2f5a075c3bb007a0494074c7151f9d02562108b4506ee3282006c421001a325c2988cb8801b1314350810f0e2e0eec01e808309da12847e787010e161c34395868902462c6464e826b167a131c20a800d01d203ac1e6855d012a057c062809682bf1ca41ef4095877600f40af80c701290f3625584ad158e2fbc1e644c7877600f42768fcf0e021c3425684c717de31ec05d81e717fd131e3008b19077600f42768fcf0e021cac38684c7064e12844018615081a02bc3ff46158c2a2b3c1e6cc7b06c20f323ffc55d163212841e98ae10bc617943ff875a9007157430083bb007a13b47e787070eba131423a85bb0bc617943ab875b0e921ffc0b984b684d7048c13547ff8e4e0f7a30ac4c5097a30221a5c40d069619ba135c3771929048e087853119aa131408786a10e2e0eec01e808309da3f3c380872b08961054207812301be3ea4040838d0a6e1c1c3a2875d0e161a24135861503da2caa30ac081095601ac02286150bce0ddc1e68ad721d626c230ac5bb0b7a1854124811702aa0254244873d814e41ba135c26b058b0ddc5e9426b821e1a8438b84c5077600f404184ed1f9e1c04395844b081e105409180810e0e1d74385868904d641042dd861509562bfc4e78483055e413403a809484d7020c2f3826b177a2f04592826303ce0b1413f8bb48e2f10840418c5718ee318427585950e821cf433ec44b0656049438b867d0e5e1ac400784148e8312b4285850917f602ec629473d8a6231c2377c0d920591b3e2568c170176324a361c0ef04891a960618577080d1a8604186a1169207b45ed46a186ee3292245c4ad0a161424226cc0b01763212087c43717522e840878bae888313bc7e8426b88962faa087c081076a020c2748531021e2e9c2138b9d007a3f3c380870b0e0a3ea434486ce821f14c419581251f521c043cb8433173902162d380ef04d60912041c10f18d62f7c27d8b81007a020c65f8085130d020e2178082810b110465f8bad0e161a240428c26888310dc04143dd8e161a2404d4085810a2e040878c6b007a2cc21c7d117218e0cfa0e6c7850eb1021608787fe81070214635907b010502160418b8119960efc0424083810631ac087c36b194d02162168cbe8107020c01e8b808107334427b8fcf0e0e1d742208595010602142de825d17bd02160878cd1088213dc7e7808301f61024401870b0d120cdc21f80850202073214ec1a90cbe12cc101d0330bdd0736613911717010216238810f0b2a13dc7e787010e56039c20985d102421c1c3ae870b0d363ea458e84a11f8216fc0ce85f90caa02142f78131169a0ddc653408582821e243c186f103021d5c3b0808507ba14d41c7408399a211042ca84f71f9e1c1c3ae8bad01060a742df40838d4a2eb466884410b2a200c27b8fcf0e0e1d14380872b0d861c34193810f163a191c31f84a1056616e42188cbf089a309c0e6848b033a020c3148af8810706ec09085d1081a04d434e87330cfe112404180550cdd0736087910b021e197c0d48b1d094212b4209800b01d204d434e86a10cfe1e242f785cf0ba60c1c64480bb181e080c0e646a5975a3344220859509ee3f3c383875d0b760a7614e89848883200c66884f71f9e1c1c3ae87010dae1c2c0878b1d094212ac65a8335200630d422080538b2e1a6c27b832704aa1bfc07285bf0b7a06740a08c1d047208dc23e8457023e1cf43a086e10dde1a9487980532131200e66884f71f9e1c1c3ae870b0d361c0436b8327021e2c742558803196a0cd48018c35037a165c20d8cbf08422eb412a86ff01ca16f40ce8159046e049c24185be824f128425584ad15ea2bbc09390f9015e1a0639a86809007334427b8fcf0e021cac2ca841501ce2eb44018985886232fa4b7c1210352196482784b29007043c66884f71f9e1c1c3ae85950e021cac207841501ce200c665496585763ed2401c47109ee191c31f84ab0c2e18a458085bf0b761e76159910a80c7018c8064613809e19ba2c9ca6913ce11dc533444188422eb220cc4ab095a0e8c1d0802509ba106217dc5a70489043e087847105f6183c2c983ab086210b420d842f10062eb46358cb519a2039c02085951f8a1c04385872b0d36105408485f9049211043b0873919962e043a4861302b612cc4b24441821e164c1d58803083632d42178cd10b2a10c45d680e7085a31ac7e287010e5610540a082fb0bf23ea43ce8b1d0942329c5c08ccb02b6184c5b383d906c232221ecc44308820f6c1ec8fee8b270bec307810f0956127c0aa8593100710c4216841b085e2eb46358cb519a201047e280e7202d164e2c9810e8fff41ec63542fb821e0bec2c9d07b0b250bee3ff89b3021e26e424e8963034612ac4d88141199611c43138cd1086210b42588bad18d61d243a5804105f60cfc3738ff904aa1c040b38fe31f4e296461347ff821e10bc3ff40af8156) (ReplayFast.packedGroup 6 0x3e8a029c51f00a600345b2405380a6304a043c5bf02aa183c24f405380a6301c055812f17f6049c276833d0e02021c605842f182e1654194806308322fb2043c0ab025e2fec09384ed067a1c2c34487010e563ea40298c07025a2c4425584ad02b2021c5ff83a300fa304c5b283bf1f8d021e25084ab095a112c1d6841115ae105456384c50b3a0e444d88adb010e06a432f83d882b304bc5fd812709da0cf4385868907562d940b0911717d904be0298c0701f6018c0c58193086610b460b8c0b09d616546018b6502da058409783c517fe304c298867c825f302c60b86470c7e304c31483bf0c2e2842029c053083a2fea029c0ab065213b4093833d0e0e1d74385869b0e021b5c255833520062fc40de8409025a2c44250841b083e302c60b82550b2e014a096c4ab01ce03946038c4117e1049e0218bb4821f0c7416040ab8156043a029c6ff20822a1c2df823702b205740298483024d049618e8c66821f12b408740ab815607b422740ab86d20ddc63e40638a3e140c2858509015604b4227806308a210ac092812f04fa094c1e6412f8a3e140c2858509025a113c03184510856122c222812f0799122e03185bc88a3142c284812d089e02ac2818bfd024a094412b827d0b76111213ec4ad0b6904be0558259024902ae284850b01561d041b9844f025b07b409240ab8bca0104284850b09160a5430a8507097212fc26084c30a06128425685230d9e0cf4380870b0e561a6c13e80bb201a0da4025844f025a2fc44af8265098e039c20a8413150e042c337814102421124097845101561a0213ec5e5008212e424585090a16148c367833d0e021b5c14a8507097e140c5fe864d1b8a113c0968c2f0b4e0994121801f03b104b6020833d0e021cac36b80e5150e08dc096827d0dc6107c39b84c70892104a326c27504fe30bc07282368a47179402085228c2b12b458b80bb1621148e25c84bf0a451796284850b097212fc28f842b024a10dc02186cf0a47148c82045bd97fa16ee0308b888b6b30bc05d8bf0898f12b460380bb1901122e284850b088a07ac0924451895a29bc21784770915113e2568b3901762c9a222c4ad187e02ec5fa443b83c207b45934125895a0492215c00d16b510a60d68fa0883306ec2748bf284bf0aac04dd0bf026902162278a26801b02140068b8c810b097c0068083177210c45ed8085086a2f1a042c3bf0a6601fc2748327007a0cac5f4842117ae1e5c33887010e161c14165872b0d121d94042809b0a9e2ef423e8bea879b10dc367432b864e2cec7e4879684bf00345f140958b2a16f2006c00d0666020c25584ef00760f3412f8baf012a0cac65c90030852106461b8c7108560eac7e78cd50e16094c3608440812b12b4285850901290cae19581ed16a10cae25584ad036e13bc21d832b0a5e0e841d5803b09de0784609902d01862a14344870b1f9e0d04638443b80fe00ec25584ad0d061ae422081ed03c209245a88c13008a40b40618a8501260eac0aa83a30793009408b432b865a3e9c35a8a5b0b4216541658c37010a335212fc08304be2e940f683771641097e1e68533001a00ec04184ef095612b412f83a3002a00941e48451098e414c0f681e10492111421d832b0a9615dc2038fcf018614d63858689150910ee21e843b06de2d2459d8b54898f14cc25686bf0d761a1c3b28a850d4a152a228c3bf077a114421d836f03da2d22228c1ed03c20caa1e4c4ab095a0e8426a83a3003a020c0f681e1079111163b48687222e055408b43c9967e300c0eb82172059097e1e6800d0076020c27783ab04be055488b86890e1607b40f08fcf07920d0462e425f87560f34299800d0076020c277825f222e1a0c34486871f4e1c2c3b586bf14b2153c82981ed0596183c0f581e104923f3c1e48c43063a0bfa1e4c3c50655097e00683cd075614cc01d808309de06dc25583c9088a0f14228854b0a9e097c35c86bf1f4e1c2452c82cb1f9e31943a08b3b08fa120c63b88d504e2021435a8a75046230b212fc533007613bc0db905303da07ac0f0852106560c9c7e787011f4e1ad452c85f5046216d409f82cf04be1b743754451807613bc3b4870903da07847e7832a888b0eac041864d0c7e164422283d4889f2c0c23b8b06888b14cc03f803b194a113c3b187691f4e1a1c0fe84451509113e59d843d1961111610080c303d6310c1eec31d044d0f261d5853300fe00ec2778471078e0f2462e8fcf0e021c2c3828fa70d121d9452c81fd150a152c09f819f0af61a8c0b243cd9726020c61081ed03c22cac3778bec870f0f747e7434b833e21b2195cb350dde2fea135cbf30d71025664780bb182500360068431012904962858509021f2ed405d8bca81d706bc3339024812b00345d08095085a2e7401e808309da0ec47e78701065609ac5d7853101d62e544af8ba7007a020c27683b11f9e1c047d48081175e14c41c8845104d61c2c3448b6706562c3c04b810f069606dc5c6410f807a020c27683b11f9e1c047d48b6707b61c2c344870d01021284183805100ae026c0cf86af019d03ae0de86b50b42165c5d384251761025604184ad173e02ec5c8836903ce2c82006c083021e00345d080eb17622ea45ce84eb007a261c3808fa9076a02040c5819302da049404a8390824b09ac275803d130e1c1c3ae87010e1a)))) (q (q (ReplayFast.packedGroup 6 0x36c674a81e71c91364e18084fb008642c26c5c1cf058d356e72681e71d3534863ae86c89a3b13bc7c74d039a3632fc6898d0303ca342265fccbf03d607746904cbf997e351268dcd1b03de078c0f48e4a9a37346472181e71ce934660f681df1d6133d627984ed1d35335627784f509f63d7a668c51703ad332e28b820d03ad32fe0f08d1a99731fcc7544cb59d0239140f38d0a994f34c40f08d18993b16542df4c9b9936324e64e8c931a1d32760f181e91c8d326e7578e6f03be350264bcc892175324e0ee8d1c991f323c0f381ed1c7d323e72c81df1d4d322664481e703da391a644ce8f03be3b0261bc4f3200d2ebe61b8bae9903198c7d94c7b8cca33d483b4c6b8e4a3ef2629c13f04f12ebe5e78bae989717444ca43d9828211dc1ec4c498cca1602621d0230afd28c60d78667146130fe832907481bb06140ca80dc986f2f3c0d381a112d1115e2fc814108fa115a61ac1a7034225b2617d0e51f3642625fac14d17e9309e32f897f078919063208177059d1e660d68c26853f12144a340f7853e03dc3cc83bf07763d32613c0910902419a5eacbd513211dce0a08772984319547db4c1d894e17447f74c19890636c260ac5492219303e3308c0e9827029c0528a469823069c0ce890693fb11d44fe44b7835e12da04cc65f0ba20262607c655157d2ce62418b3898133cfc6d583bd1e3d301e3328318980708ac5454bff88ee2a725fecb2b13b52fee1d88e2697eb105c2374bf39be209547334bf1816a0fb25f6c65f0cc22aea5f5c2531c2126563308994932f19844cb4be385662d125efc54915452f3e0d781a30352258255cca0508ee2ae242bc8571f2a0e6415c87de90af215c45182b30fd12f2e42b88a30b7222a25cfcb9f0f012ebe4d3819d13fd17c609085f0975b121423e8ad685a703d4169823e912b070444a89c510ed299e23f847514cd2ea623b81411b612e86238843e973f1c9c37d4b9383420c625c7c2ad01d515d626b84dd0ae929de080819d06321bdc37d869f0d5629da5c4c13f0e2d04ae147828d0256075a5c0c6590202120c5b142cd857243a42dc82cc968b19540d18b4496cb06fc0e0828c96c70674259874d0e961a7c7fc8a7794ee04d25a2c4830b722d14259450f8a1e14b25add0ff027e4342260c56f098117c60d38101013517b62f8862d0bd92d362e885ee968f196423f84ae968b1d343a587850ebe17ac318857096831c9438a4b3f8dfe42ac38a4b3d8242274259cd0c12219027615c809c96631b8413d446d892e11b214cc2990bd52c4632f84b6936340d4259459d8b3a2c445988e9c8b6b16d47498de904aa398209dc13b13612cc612a825d1cc90b7616e82ef048907362fc81cc9657120c0754b278bce43aa58ec0fb087d2c6608f8640962f17442244b158cc612da588c59d1bdd2c3e2e982a70bdd2c0e2e3850095df3e5c6d68da3075e3692563c0e516c52a566b68d5b076e33a22a8c1390aa217aa543cf791bb20ec47af499381ea264a53dc1a10f0105c639d86f48277305468082511a7904de09d8171026d29de0bb816494b7097433e44b58cb212d2513c66113a1284e15d89a893a3069c53b49cb84aa37824e3ce831b260ec474449c582a20b5a034c06903ad270e13782c89363305468b4997834e265618c8bd50bdd264e1698244932319542dc85ea80bf018402f8292930f197c0d484b6930b3a4c1278e60925f17e43ab4203815e1dea04ec1a70139000e00190c706710276333892e8133080c25b4003813a000c04c497fa06612da46ac8d51cf60edc6c448d5877a0ebc6c5486d9682042a401cf631ef60ec46ee47ff8a1236da3f9c0e504c91fc63c185ea8f2f0c9c6e5479380763042151c25b05451dce0d4900a8e8f14e44bf474189e6265239bc4eb168d141e0d18506897f06b425f472989da412a38bc309171d1c5605890a88dff051c53d411189360442377c4fb0d011ba62b386e884ef010c13b46e38342421a36ec49520f91b3e19387968d5f0c9c3c946a583761dca351c1b70e8d1a8605a8fdc86b30fec1ac405380a6303a340c0431f9d19f627d8a9483fb01fc29981fc8c9b143c28886508c83174c13d43e189661c941f0461584ae096c68b45e58a720ea2059c1b10166066a2dec5330c8116ee6968ce51aca403c68745b58b6a094412e8f108b6b38e41298e0c8b3b1674789825d1c1d167612982511c7515ee05481e103ba311a291c5a90489142e0d381348a0f11dc25944c78fe21fcc27344c5834206ac0d388ee89871d0c39644c18ad6139a25fc0a51f3e415225cc0a70ab20f82245c08d08be0e9a228c4ab21a5113e2399054888b15647dc43d9834605921e6c1a121450f1632f8f7687071d5437e8f9084fb0ca438686b507062fba132c597046d057632f81a9215e43e20acc25d04aa2ef2097c265048504b62d385c880c7018c219812d024e30f2096c1eb08662f1a031c06303d604b4276851f16c2003401c80e7067a1c2c34d812f020a0abc085412f885e04ba031c06304de0b2418e8062825f2d840b08bda80c72f0428f8b6b001a00e405584ed067a1c143b2870b0d121c047d3812d01ce2c541948063094206dc62583bd18321064299807f0ce22a1488b85990b3a152c0fe866f027e056c2bd8579014a015c7f7412d883e04b40938c44825b07ac5eb412784de) (q (ReplayFast.packedGroup 6 0x3a0e05f8fb09ccf0bec7c180f50a99271e2a48e6691ab23544e34e5185760adc4d64e298cfa3c62705ce851e46095c7144d37855a41aa663c47713612dfe66383bd16fd3316231843e8d6f382c35b42a7823e0a9c8774c8599aa304474184e91d012df65cd8dcc96231b3c01e90c894af116c24f42398b2e08e2397c20100d10ffe05a856707fe3eba389cfd50ddd1c460d68b108d6f2df474246b187fa409220ac3bd190a3bfc69b83bd190a0efc781841508363c0220ac3bd190a105478483bf085e3c0a20ac3bd190a3bfc6628595077a32147288f05082a0144284832d006213a41de8c851d9a06ec03f85330d6e1ac4387867b081a295a20acc85077a394478285090b2a0cb427483b7082a2fbc7668db703ce041a20ac595065a13a438887130e5e105400786b10a663b32728c3bd190a0dd477f4d3786ee34da662c3611df5330e04583e50745329622e8f9a990b0dac6424bd989e216545ec8c9c990b0efc2168f0a800b1a640024c73814e12a437b86fb0d3e1a440c0898b8266055c06442659316032a0e5c6d70372165c07286b50cde072c1324c6d8df61c9c2ac80a720c60f42123c5a9048d105e2ca80e7224105ce0a6841708d1034610581d68197032c0b980d098cb197437b86f90f0a1db472885ee98bf16dc2a28618988711cc1c08458987717741488293047a0b2222cc4b321721162615c631059d308e0f181e70bdd305632b8c149837310c82a4a839506033a605c6631f66400a600c4d509ba09140954bc397863742157c2af05760e625edc26305911fb64458887005d1fae3f687eb005d08de076823697873d641de8f8a97373d541de8f8696fb382c78482511c512db627984ed09ee3e3a5a4c3bd1d21284e15b8a1293b3276415a8ac08f070ad44ee46df89aa1334296423b89b21344296423389b6134c29641c784760a2a02dc0a9178608cc1248c1b16da31b4829900f0d721b5c3c18c7300b6077461d826d173603940e3826480b71e0c6398bc316da08cc1248c6d20a61ae427a8c1b0a6600ec05481b9061a0c3c6158c010dbe317c196859503be016a3c1cbc3046602a413781dd187508ce187830b04651b7e06f830d061e300411f826718be039c5cd45bd834e06ac47d444d8a66153a0ffc1bb00fe19ba02cc1b900b102ee5ed80bb16920dec36f40bb96fa1e0c66286df017640d463240bb984601fc27c803b0176031c1de8cc2818f432419d40bb895a077c60580bb190a0ca40f6803b0dbe308c03f84f9089a06dc06180c7194a163420383ab0676330c38085330b7a1d047d3866f03fe1a8c180838f045e2d6a81ac36d19491136256804f00a211323c1c6df03be302c2898ff10b1a329236fc08303da07845a48063198a1b7c12e8d9306e6319236fc00d16f919062ca841485370a6c11585d30bf619043c189908c831b7c37386408bef120c2fb414f829e40d2821c08b0749410630e9095179940f63b18fcca06b0534017446f831e11ba4f8c15113e1181e303860909cd409605a83f0881f13dc20750238a9231ba80dc21700d10e3620e8b7881d300f4074838c8e6f096c39b47978a621c343cb4e5f894a129c2518af4871b12a4252838c90d32de42108b58881f0cf44348595094a129c20744c3894a129c2ca84870986103a243c4a50946121a453c4110e631cc436086a2867f12942538595114e0cfa243c617090d229e434840e8a6312a425388a6871b02041c6448982c21222208c4a5094e039c20842378b4208da1c8c5310721112658a90bd0891041e05881068d4b06ec3524965834a01d44b24e0b9cbe09741298e0a9cbf379c12a8e5e8b4b16a412045a38b4a168c3284fdb81623f6a80bcff90dea0c522c0c5590b01402e0d5900aa01b06ac03a900ba202033a58bc121162d400e33190fa9fe7197487d874d0e9e1e143b685e91ca318d42c149cb85723e4238bc5610612129437b86fb0de61cd438b875708a6111a2edc9cb1ca10a5e14b85da871f0ef41c745198a3219427f2c1bf0425389e0d58e269fbb42841494fd183560c6a083c5611f7a041c10442a589520c242b082a504113f1e2ad87569f6f15647134fa18a4a3f927cdc53b07410436330901a820f1c9c369406380c6020a002c10d000a041a7bdc663216933d60bc83de956b27fc55f847d15692bf657e8b0708fa287a608c4fb19e9303e32f8c0e97db06946084b198cba2fb228ec2a7163111b6302846c80d31474034415f8952057a13ec50904f92cde32a8b369ec70c448564c8199022c52758cf631d622a8a7b1c2b70576267a757cf311d5e07847374f4d9e66369c1de8f189d8b197c25943399f920ce229ac5351f9d3ad676081dd1d1d048e0918ada9d630ad44db4ea78272417418a4e8980c2334273dc7430e0938966f38df903c238926d8ce7d1d7207847aa4d1f856e2752366cd1f1b6207b40ef8ec48a2f145c0ea46a58a6e1b343524e678cc6410c2c04c499892301a724c1150091390e29885331dad348e6918e771c863452691ce491c8607746914e499a8e077c7594e4383d2078c7264e3f9d863fcc6b24d5b9ab63b1c74d81df1ad9356e6ad8d1503c2348a6adc1ed1ab5389e83a8c49a0ca312268fcd1f1a2207846b44e119b22077c6cd4ddd83d2077c75a4dcb83c6393a02cc0591fe9336e66d81e119d137166c881e71b09) (ReplayFast.packedGroup 6 0x12cc3a687850bd616dc2d985ef0e921ce439a832502f618cc282811b21de04d4019817721f222bc463870308aa038c1c28a73021505de019850501ce3f0434a870d0e561ad4209855d17de2c5a08dc32502ee048408d88af118e1c0c83c8413070a13220bdc659035212cc3a687850bde17ac3a487390e6a1d44251817b071209f409c817f02420a9a1c4c1a90cb212cc3a484a3026a25bc0bf82a7925e231a0bdd0f9118e17e4381817b0eb509f601985b30e9a1cd43a88325065e0ccc0738fc10d2a1a5c386872b0e0e190420986af0bf22c5c3ad805117de31541c4866e847306a432c8325065e0cd43d18f9f103a0484877813501f600cc21f847109661d343a487350f0a1c7c58b90f90a3a17ac2f7850900a2039c2db8fc10d2a1c3439586b50cde1d4c320838b015e15741ef4145857606a432c832f066a08e421f847109661d343c28145054e04e40908874847303ec0898135023e20320a2c6590dc205144e58b0e828b19640a2851d0e6a06a41248325065e0cd440687a7022610fc238849b096621cc3a5871d0472039c019810b0d2a1a5c34c872b0e0e1dfc2098b17078a2d3428487290b6e2f6413e83c08a3b16642d985ea847325bc43a41458dc21cd40d4824921f2051409a811f10e905160d48659065e0cd407d8033087e11c42598749179e038c08586950dae0514463814710ea174c28e82390bd505161928333066a27c4248880f0f4620340a2861321e52f3e39c84710e06231c2488f9f101a17bc4e5c1e721e5220e40288ed0352197c5e7847109661d243aa86fd1f1e20a424888db139620a40a382e111053e3e19983351f1e050409f88db13e2220a7c7c805035223b432f8bcf08e212cc3aa86fd0e92272e402887b11da06a425187d110a6272c78447d1861219fc05280b10fa12f3e402887b11da06a42fb832f066a10fc07d89870e9a1a7c44fc2bb026921ee09088d28bef17dc47688050b62227c3c482bb10f5227e3a8898690f70f1446945f78b62196417b842f10f63c2444f85f70faa3e7c15c85eb0f121d4425b45f786660cd459584830bee0ae42f985f908ce1fd244fc333066a209424185f70be617e423388d890f70bdc21785b106660cd47c78467209e21ec1748bcf20761d2c3aa875f0dfa3eac44f88d89f571e0444f82b90fe921ee2d8887a9f1f16c42f98f8f21aa413c2fb4f9f8ba220727c7c6450be619642518331066604f40c783f31f1e120c3ea88251012207440c81a9061204842e88be49f1f17cc2d885f697cb15845f2487b86660cd42fb85f30bf617e423382d910f52cc64e582e8918b0b0c46345f78bee440c0d487d48fa31f4435488c48dd72cc43754f03843e0ba25e5c5251f592d6e18183091e12211a5a3c6650b052d062ac855b167f22fc79188468f7f029c05287be915b024425f48a9842e21020b2c1a10282059244fc5f90cb6187244dc19f16b5225e18183091e1220ba449d09121fd223e0c98650911703647d548799f4e40f2425cf09109520e60db803b01024292409c0a70fd22164791882e8fdb088417447e9814a02c43dd86a910b11efe41e8f2311591cee2ad855911861c86791884e8ceb13cc2a58fc906750ffe33190030ab23eca174c67507fe22a4016802300520cbc00d83330d520ba43f6840307951b9623883d4879712641e546a986620ccc82e42e987fe22a417488970d43123c60242e9911e226c1ff88a91e1220e423983810e2a2cfc390871f10f21cec3a486a105d2204a350c7610c56141a33ac3ff1152008c00d802d005219d43f6849920cd19d61ff88a91e1220e43df80a520ce11c444d81ad09621d3c347849d10260244066461b835a03321ffc61b07fe1a84409860f05ee2f2a30dc89b0d42204c238847520690ffe30d86a110263c2441c833320ce126c248888b112e152444f86750f7e0ffc4478b41168d19d644d86590d5206b4372461b8d52226c30d86a110263bec44b84750fd206a433a461b9126186a766c33106663c0a30dc88b0c362d1e5a3889a8c37226c23f86590d52186a451c1ad1f3e12ca449cfb10d431a8444d46a986660cd42fd8f8e8d431a8435488a30caa224c784883906120ccc19a84a30346120c25987490ea21d6c8888f8e8d533c2441c83310666154c2ad8561113e3b3444743f987f22fc2350c33120fa421c35486a1113d421e44d81a30cb2222c2428f0910720ccc19a888f09661d243a5871f1ff21d7c38a8fbd112e27c443c90a3076e443283ec89b03461964445848502aa183c1978333066a1efc07b84b3093e1d2c4f88ff9209a21e2354c88b1e1220e419883330d521efc82ec3fd17e1413e827905d10513c2610b8f08a0f7124477d5067865e0ccc1e980f71115297e32e80a70ab2149452f4e11850a07626e2cdc503da3842831c12111953c2610a8f08a0bb239c23b88da92cb197429289649cc73a64731824f1ce5301619983351809415e87284b50bb1413e827847d0906235a827c82308ea207a826c0912145224e2e888929e130864784504b822610fa81acefb112d3ec624d88129e131efc784889f1e46223c053889b1f3706b4067868f0e9e400a214c09108513c8e2b98f229f1f21e42fc89f1112d3c8e1988333017e0fca785c40106f93c263df80750fd1026e07d809a9e07159c1f54efb82964352766c3f707d5))) (q (ReplayFast.packedGroup 6 0x3fc07e848f0b2a13ac42e85bf04062ea2014c023000e046c3ef8029000e046c24e886302eb048419783350cbe06a461391070b622c7208dc49d065e0cd42e2904a80530bd442b402380460bf4003402382ea001c0118249005a0cbc00d8335022e1f5421f85b10fee30143fa82490cbe141c3a68785015e0f12011c175094e001c01680230052006c238849d0932123c3ea87f70fd61fd40d18ec5171e05043a48f0905d21c7c3ee8309043e1ec405280910cfe1c5425f811b0ff20fec766417582420acc2e8800701360ba433085f1034e1984159832f066a0c6412f86f70df603ec3c287510bd616c421f8471093a40ec4114167865e0cd432f81a9053204d42d8869f087e1d342388ec482270cbc19983ca81370bcc003c11311ce001c27184d10b92044c476809b02ea11c4438880511a6129c0b383131e12214c18482b310f6197c0d484b30e9a1d2434f87350fa204d487c8101105241ec46d822108a63f1c4754175805a0cbc00d8335087e0bc408b41678ba2234a04dc113000e21c44768805056621ec27184d10b920cbc19a82e90cc2069c0b3809b087d059e159847101d6239a0a2cde11bfe094c703411382ee001c05781450ffa1fdc08989910f121d4432a8b450faa41ec3fa8475095d05160038177015e138c26885c902ce08741748239028a06a41788655005a0cbc00d8335022e3e7c21f899108e2259a0a2c167104605dc0dc8167043a0ba411c8655000e02bc184907b04fa156c0bd8175028a235c0e6899084fb088446f417b843a0ba40bb8167047216e432a8007015e138c26885c904fa41ec32a8471093605140bd88d684fb0cbc19a843f01f60514831829884730bc4412421d82ce001c0bb80af09c613442e4821d04fa209210ed0e90dee1e1432d85b91eee08e20b3c00702ee02bc27184d10b920874174865b02cd087627184d1000e172400d802d02aa045c0bb80af1702040447185b9063a38720dcc17703723e5478487dd0566213a0dcc17709c6134400385c9043a1ff44278f090cb606e213ed07b11b2238c23a80ea843b05dc27184d1000e172432a85b9043a09f42e88f77059a1e2c37e8f910fed09f627184d109be136426382398b7219541978333066a0b340b381a70c623e7c820907b08e210fc07d88c508f20f4c457421d8b72195419783351e121f74423884103522f8c2e882c310122cdc07d883d093610fa0bbc0070fbe0874784882f015e1f7c11c83990caa1e9444b88630352216c09087e904fa217423a8ba909661d343a8869f0e6a1e140bb427d912e0ccc19a89f120f62154405813f183108e619983350bf617e442a89f110b9087600383990572218c1c1821c82ef128c32a83250ba204841e2896f21f22d343ad90ef0b6e16cc0bb421da07611d4595885d20f6202a0dcd0e90df61d440b3882520f6238c86188d882cf00b4197801b066a055453b81171741050e090850a8227138c26884df09b2174426340af855e1ff415887de800f001c0578823022641ec46b4113815e001c471811311be1fb43fb82231046059c47386550f8e050c8064113800e238c0a280af1046239c32a8577022611c424d817b916617e4252854916822d6c3ab875b0ede05ec45f8f232226211a0bdc7270de20e0467a90788227001c05788230226237c5a088e711c619545ad87f7065e0cd477d843f11ae16c4465817b0bf217443ac87850bd6059e15c816682ff1f3446180a50e4105ee25384a5118d059e17682e882371fbc09088ba815f001c473800702361fdc47188b303721f1c057884702ce22fc058856102f5059e198833307f102be0dc87c70caa067483187af064a0ccc19a8f231e1222fc15c817f09521bdc37d86f30dea1a7c35586f10ebe142c07e80ff043a237c5a0817b02f202bc341816711ae27c443e81452221059e23e8fcb21c62fdc0b341b9a0c60cbc198814302f618d45a088df037222fc2b088471e120ae44cb8a270a3e01ac78541b987ee3b320bfc2b914f505ee32a819d20c62d6c199833502f6235c24690d508ce04f42f98c1d119505ee32a819d20c62d6c25285f9028206043ad81458ba2232a0a1c0a7014a2cfa08dc00705d60ba432d81a1090a1fdc47182b906321bec37a86ab0ebe0b7c43e904d182a1f1c11188de81c714945a640079106001c2418659034612cc3aa86fd05d61b8c1744007800e0bdc3ea4007910617dc1978335000e2094089843f08e2126c24888b711b2233c0d4865909661d2438f85f90242046c31a863701c6230c621838119e9038e0d484a31e461aa442787cd014a19fc0a380e28237196425985f90e92128c19883330236230c791884f06121d5c2a9873b07d60fec474411b8cb212cc3a487390dfe038e170887e800f001c007c69f0e9a261a003c1a9110619642fb8249064a0cbc1988333066a051415d8239022610fc238849b092212cc3a687490f0a1ce400385cd0b9e17443d588af118e003c2f685b7023643bc09a803301c61a5434b870d0d6a1c1c1c2833d14563d12071c10b1f82050c381400f8ba222bc31881a90cb212cc3aa86fd0e961d7c2f186190a9223341108b30800f06a432c84b30e9a1e1439a832f066617bc0718007001e06e40de87ad0f561ea4090896f162e43bc08586950d2e1c343838bef0d5e0e0477e8eb704fe3c5a071c6590352) (q (ReplayFast.packedGroup 6 0x13840e683a901c5073624a90728373085c01541b19d663cfc0f08e7682ff1594410417b87a210b41e741778356301a014c2b70a4a00a20bacc891f7d05766e28cdb19b1051e6cb8d8703be337a0a1c2b5201903de05f85731fc9038e24d83d0805700ac41b8143100e0684071815d107603dc42882e70cd20be4419882b027e05d418a86f70df61bcc3c286ab0dce211424c8177028e18a42f98605059e210c12a825108ee3a620a3c82b02ea051a0bbc17507b2210c30281470c5104de03a813681ef038c0ae8143100e15dc01588370c1e03dc16f8833108a120c2fd813f0cb606843718c53212e1bcc37a86e70ebe0b447ae887903f90576071822302ba00ac41b8143100e1edc048817710a2196c07b82df18a620ca07bc851100e00ac07b4177805620dc0a1880703420b9c17c883310560f340ba901682bb050c40384811089050e422802b106e199c0a187b705fa0bdc428882b02ba1bec3a890fa8287088c07141178b1a326a071c0e3022e0bf4403411781c60be4415811702021f6208bc82b107e00ac41b81a1109219940ba83190dee1a7c0a187d881ef20ac08b884301ee0bfa08bc15d0dea1d7c23e85f90ae22132071c851022e201c0bb8849005620dc0d087810dee1e14332883f01c621320bbc02b106e1f6415c884c822f045c0ba82f7105505d601582a9106d045e0ba86fb0ea200ac41b88490cca045c3db90fb1089045e0ba86f50ebe1bdc34f884910a20bdc1728833036220ac42281170b72213208bc5fb005620dc8108c8b08e2210c0a5816d0fb203ec08b4175805620dc4dd884882bb00ac41b90e90fb105462408564822f050c41f402b82ea0544015883105b620cc14d884c80570c740e081bf107e0a342e581750fb22134090815d09ca00ac01084d3037e0064307865502ee0bac178821f1056172408b807b04660acc73c8ddd1c3a2da46b741778fb2057411287b7034a01d415d85508267069403a813282bb05740bac2f310a1059e615827a82bb21342dc815185d620aa07bc15101ed051e2d8884d078a20fa09ac1a31841046e0ce90ff09061bb43a8909e822722e445888151656221a02cc50d00b103fe0d181a1033e24ea07bc1c10c160b5a057c1a1033e1ef204dc4c5062900a63328fd88047200c6e38f4f076e36f2007c1a7180d001e003809b05d1001e00788e30046003c014817f000d00a600780230f9a029c471800786060c4c00787fd000e1a8446c866720d6215c08d88cf0ee62092011c00f11c6087c1748667096e1d5437e87911f21006e15b810c801f008c007800709c6134426f832f09b20cc42638029015e006c11d837c8037233435088c7130e1d2438f801b115e11cc07b849d103a03fc79186a9108222b43e140ff915e22ec2038715115103de457832f066603da057c377001e001c08988af06f601ac0078029119a008c26f84d909a2138c26381a9000e1a8446383310666261c3a7868f015e22ec5f883ed20b61f0a057c9870e921c7c7b68381210a10bc7b7817d164e3dca014c02309be136400784d109c6131c0d480070d42231c3d5865f064a0cbc19883330052222c0898ecd115e22ec2398f6d070212cc24e8f651e8e1d2440e837b08621ce43b08f6f1c5a18042fe84ed0e52142480f40298046137c26c800f09a2138c26381a9000e1a84463865f005211c424e849909662074457874d0e9205043c2871f015e10141fd87c31176029c1c08c430c660f7a057c1a90cbe0cbc1988ecd06fa22ec28f8c430c620aec2f740298d42231c199802902263b344578f6d117500a6197833106660fec2008375117622bc23983811ece3d246ac8f7500a214241838fd50d5d008e00788ca80370cbc199801a801f001c011800f05f21f7a00dc49907a5003e01480070d420cbc19a812100361714007881f033a02bc34e874901fe10fc07d889e81ff1a842388ec511ad02be00386a10052003c40f80230e6643e435088d70c1e0aec32f819d0242441c613809901fa1904275872b0ef63272007c007003604840078147005b0ae4513400f801e00b403a87c6805b003c003801b024217440ae8f030cc2069c35488bf042e211c38b8318801f001c00d85c50242008c2e8860f065e0cc419a865f035202bc00780ff02ba04e409a80fb087e11c4762874d0e921d5439a878503321bf487c8b170bd617bc20580510a3e00b41be84050a4a308c7c88fdb1095057615c814785de0ba207fc06b21de0bbc3c840af803600a401180070352197c09084a7015e03ec4c380ff0282331a057c1a90b8a0484253832f066a10fc2388ec5015e03fe3a487b501fe051c33f80a7014a20647918808828f051c171880e81ff0c0c1848f09101102be0d4832f0b8a0cd421f84711d8a1d3439a90f9081a102c32f8121028202bc5d48303060a0c2478482e905b220d2057c1a9065e171419a843f08e23b143a68735162e126430780af0f420aec02a81a9024217441928167184e026407f84eb005a080c2df40af83523b143a68735162e01543a7868f0cbe183c3df80a70122058c0578c27005a0262057c131019500b627586790ea5006e09080290046001c35088971016006c42e87bb10c6197c4098ba88037008c014801b005a045c40585d102420674431815d0cbe1e9444b80070c1e0c943548859015e059c0ba8c270132) (ReplayFast.packedGroup 6 0xc142568ac9094215841508221153e06ac1568661221e0c620cbc4ab15ae180c2568ac9159e065c3258223042e087c56f8a41153e1564058866505520a5c4dd8a8b0de60664373820921ba3f8a150c0c305960a841e8845514d212ac56b84ad1592065c32584071942112c64a810707420e8c0e284dd004a09142298c3085430f442558ad7159e128422c8a970c060a841828a9f042a08845208adf0ab62b8418bc5d10cba2f2a150c3d112be116454b8acf06060a8457085d10cc21174379831688bb12ac56b8603095a2b2425087570ab2158456f82191481116617382e507fd115617c82f707fd0a861e88ae1032e192c14a82a1051e2a2a229c2931805105e5ff89f8881b43dc574440b953a11d45524405824244221ffc3d109560fe45718ad708fa282a1fcc3f7142211d450443f788ee120c56e438b87a212ac1c58a6c87bf0f44255859282b332ec12e8bd6815702ac5d88b8d04a62e52055c159187209445f4404f809e014405543d98b2a165c630895f18590f461e883d9077e0dac5ba43d987a20dac65643d187a231c41df8b7087a30ee41dd8b868797117466243c583d607a454a42e38af60b8a1e0cbf304ba2faa098c25b0262105a1c5ca6714d211e453a438993da11f453a438584ba38221c1c6f121010e063419116866b198c2c1417188fa05c2199c47f20210cc605e802e82e30504381817114f50c960a081a308b1002e0d6853e80030004005810885672cb41a9429988fe271a13ec5150a31097e1568bd50f01001e0038606829f001c0a7423b800e29c210ec0070981080e00390f48373001c2b64167800e3e72017c007005d044e00384e6815f1bdc37986e10dce059a010c6170975006601082750032009e18e82c68043006418e8295015e009c10081bf0042089c2bb833104920be417b826d04de097c10181b90476044c10e84011c8d08ee1df809104762082101c1c1037e36146ca8d750406367212fc1c1037e39347558dfd1d96080e07282030d4508760e081bf09ea414c35c86bb0dae1d947e68ea1197237d2102c0e50407165c35341b986661ef2010c223004102be19882df0042088c19880af040a080c013830905f20bdc1758881104e1f3c5f688a5027e029418a88d103721bea102c2f9100102be19880af04060bac3f282b70ff5080e01082b504420a62057c02104420cc40108223004e0bdc184820310221ef412f87e5015e029403a8891094e09f2101c0270042088c32d82030ff61f2c052814284070cc4010822305ee081437d87510dee1e14379865b04061f4c10e881a8407196c10182b3043a2322101c6e7004e0c2427284d309c2136c26387e1094e17442fd82032131087609085d10649008619882f905ee0bac010829504390c9661189d0843b009c1848325113a229440887e51142224444c855b0cba087425385d120260aca010c4d309b614b4013820106620bac0108226866728c43e243319f460062197c54d05fd0c9651888dd11c226ec119c52518c905d670c81e11bc900860df8020803306fc00c82230466008668180d902e900660df8019004201ec68184d309b6045c2964313991e329c68242ed834e3a9a174c49b20e50b8e0548bdd03ca2efa170cd9703c236aa0c8c191111d0b0e0d182c285b3196c88642d18ab62d1a074c3b101d10ae615c8cbe838f06bc2de41298252071a05bc0070402009c05b42cd834626c2161c65916710ae60f48d188567067461042a79d4a077c696429b9e0e10546cf40b5816a3eba14cc2bb114109f6090872284f7158c7fe820884bf21dc09f881084771594408422588ee1d8210ec5f30bf217ec44a42058cb63f4437187b2840708143ab41b9894e436a07bc6fb0e4e3ef2071c03d222d00ae84e9002804f00ac01380e3042a2262071c303005603dc01388bd0952085c3e280a70356086446e866520ea1bec37986f90d221c9c3b680e2804f00ac10b802b01ee00840df8019037201ec0138d03052a41ac3de888d0fca06b403a8fbf0d1a1a7c09c81211121009e0dc851f004e28c401580f70f7a22341ff889c804f163401341b9804e0ddc1ba81b8839b14942c141b9837e0c74681417f86820f4a071c0cf038206fc2ac84b90b02421483f85830652147c274852103ce323c72086a50b36167c3ab40278056086401580f701c605fc01388bd11ba06e43e28215113206ac10e8fb71042152417e88e4804f085c27080f7004e0e9407b8215039a1f24460889d014e1594333886b04060ed47b841cd8cc608943de81cd0a92229417e82e7102221dc11cc13f0f3107360df8e911d8607740e64225837e15942b186f90eda080c7488ec303c215fa101c3b3077e36fa0bfc0e3005603dc0df88b1115622d42ac8663042e1f040d68215110e3f4437d86f90d221db47df907f0406160a0bac175037e3abc0df8eb482eb06fc28f8eaf03ca07ac72340ff814e402a071c02b042a038c46e82251139038e0dc80e30f8a08943de40e38372038c01580f7037e05fc44688111132156407f909320aa3dec3a7851f0d1e05d20bfc0e3005603dc3328fd10472205c0bf847118d908e601580f7043a22f4112d0930ac908763328fd10df21db437d8691035606fc2ac8fbf20fe31ec101c1e71c8d07360d681df03c215fc3bb87790d221bf47df8f911119038e01580f7004e))))) (q (q (q (ReplayFast.packedGroup 6 0x26fa260c4c1056a0aec55e413581d604d48764581959e2a7c59e89b2826b3e444e886fb02421d4456a8ad3026a281a2bdc65f158908ee5b2823a896341ac258874d0e921a7c38f90ef12e23ef44d04571875e3ca207ac0f500c515b669f83bd1a8d15761db8f288aa72b848358aa28a3317ec28c45518aa2338c1d78cea8aa30ef41d88d5c8a7f11fc2408a0484830b54120453b811a0e8a291c06703ad1486034837c8a3b18140364519827e2f92116c22d1f991456054851503c60774591433989e60ce42a5451581522cbc0ef8bbe8a1b402469f45079b5e0efc79e40838152020a102c205038514162c88fd30bc9139e0c6808f02cd0a9605882a489cb350c79c81ed1ce5138e0218d8689c301046b944d3855e134c15482b11355134e269839889bf3ab473581e11e3d13660f281eb1c89134e15d82b713010b861708d86805b048401644d18c7a3032267c43306f904b6134812c826300cc09844c9858e12b424c44c785760ad450144c5a05208da02cc32900b1072e0e587008983347c4d343ff8a2217821cdc3ff0736096471c44bf88260a3a25dc65d0bdd12e632f8655160d12de27b84fb186e3a7a042c085090611d450c44ad8c8612b2257c48313f912b629e84128957182c4e24397872e3eba250c34106f9127603381d28937190c16a828e84ab39e472e82551bc91266148829304c20b22237c49f083627c2235c08303b11176142806c88b306d4163828300c5115602885091fe9114e24189e6889706a447b44439f16179c7c3442b9b5a36941d98da8884b2fec71744179af6360c1d78d7c8827177c2ee8112881b14ec03642d784a63682079c06d05ae03cc2f0440b8a3638421ffc39b1bd10fce1f9840687f303bc01743d99b1a395c01c8a8487a3053c235439b84ae096c749438b81e6090a180c14f0736023a162ce8d02c23632156cd871ce605846f2429798d6439213ec39d0c1211bc1f9406780ce0194031424784a219f207cc0f90b5a2d72108c2550fe5066e02780ea832709746c9418b874a0e8c29d846a800b001413e4159800a169209cc005048d048e0028522821700142d140b3800a02ca084c0050c990416002901c81e700142d440bb800a03ca055c0051ec50176002805c810f00141084083800a3702036c0050ca1018e002819a809f28741fc400d807600e46f2400580da013c1bd808309da0da41bb8c7d163601ac0068005017612842188ba50082018c217841b067a32c465087010e161c1c2ca80e70e1a1cac34d875d082619040858737193a110c0a0819d02721a7439c867f210201541ed875280db062c62e8377009f001405d806d02b201b45928b61024604145c683270062001405d804f09da106c19e8bd70e02039c0ff8bb880db02ac036818b020a2e72036c193010e01b40c58b7080db01b40c58c7080db001405d842d001a414c35f86870d3213d401a80050176106c630832d01ce0a5c62b883917ee01b40844297800a02ec1e38c5c810f003400280bb095610bc216841b16e231c463b900718c2414c1ec80e70d7a1e4c3ae80868327001405d8193085a2cd20c9cb1f001a064c3678b5080c7003400280bb20923284212895f1962018c618425f899e14b20c9c70b0d820c02055c00d1b25018e27b838a80a7176409a400d800a02ec2188053058a014c03180ab001a092418e8c67176a014c14b8123881a020a029c06301560034124805304ba10ac1bd812303be04945c8405380c602ac029837b0246018c006824903be049460b405380c602ac00682490106078409280528317001421680ba82b310b45e3412380c62d5412e8b20801b00340318c51178209740828b988027004c867400d800a02ec03184310019041600284310175018e002842f017500360068be904b62e32006c25704b22ec2002c40b000a018c1e8895f02b2003413982ae80c70ffc006808303ca018a006c3ff01060564006806303c22f02006c3ff085605642258c3d07a231444af8416800b0ffc006806301060784002400d87fe020c00281eb02b22dac09183ab07fe020c00284ef02b2062c61e86810e161a6c00681590956058401c810508a6039c12f8c28800b064c1ff808302b22f045e3843317d20ab45b0800d02c21cdc12d80050efd114e0ac80e50212093412a8c508717095481f419387fe0cdc0c980630715064e0ac8bc107fe0794041418b8c7e191c2388629031610d40c984ab02da0d321ffc3ff08970d0409143898712120c23a89ea88771b5c11b441798521dd45b5440d86ea2f4a0acc12702460d0423883d5081611c409190fd0812105c1a083ab06ea020c0ac838b0cfa07b459a440b886e03ec2068375001a020c20b81230682102c58f441786ee103609183410dca048a205c1ed0715056625580ab188205645d343ff824611c41efc37507a90ab62ca8597055a2f5a1e8c12308e243f21c5c47117d22f1c5b0800d01f61dd421f82ad92be2ef2150c913121a11d44874297838a10ec0f38b2484bf31046224197835e174412f4123832e0f44255829707fe0bcc20b8123032e115469b83de852f065c22a83d109560bc417e840b071634dc206419787a2065c22c8a96832f0f4422a8a69095a2b240cb894715c20a5c520821504322a7c56f82b11f410a5e1e88acf08aa29a40cb894715c217442558ad70c06) (q (ReplayFast.packedGroup 6 0x3532340c07f018d06260c482268cf30c9c1968f508ceb2db427c84ef1ec1174e2e981d68c9b1934603466f8cfa3aec0ef8d4e8cd714947f5466984c6319a329ce851aaa077c75f46519a2e3a740f38e4e81970244065464da0ca15fa325c03d1b190af615e804680a72a6c49a899f154a01d4029464799b207bc6c843b187620ef47bc4591856e25b2282c59115560aec2824641a02a354c1df8ce08bd307a40f78e948bcf197c4bf865f0bd104c62f384eb0261150e26a85428183007c06080f487cb0f9403144e7832a3924273463f8a661692314c3bd1a9d15b62b68cde8c1b00f45bb4607807a17f62998b76822f045c68145ad832a139a2d4c5a90b5a0eec1de8f3a8b5b36b41dc8da88ae30abc4c182b1136d0eb61d685ad077215c21d6cf211e760eb479545eb85ee134a23ec47d15fd176e78f8d3f03da39aa2e0c21900d116be2e085c3022516b678e83b31e2d16a67908f1d077e368a2d2c4f50daa070a2c0cd4904ba33da28cc519056a16a228cc8f7056e23f2282c5911341140e2818259049e341a281cd3d0496345a0a9c01f02a5140604185228397072c77944d199be36ac0f68d86899342e484044b187e202f484542138ae602fc109440b80ea251a204c58d1fd9054e00e815300cd0e0e209828c868704ac6dd42ed89da13cc79f429b80ea069452f426b9e6235040f68e6e828f0ef40a3423b868242ca0e5cf3504a639ba0dccddd1cf102d610e83fd016905c623e8952828b03d41224135843a0faa05dc05b03f60ef46544047808e0c3c163407d8cfa2f42023c377008d017e0a285db04a209747694047824e011a029c6590e79011e164837b008e01f41b4817106e60b1c268805f04ea092402982610536106c3cd405385f215dc124829500d606e416f82f7017616b47e98653026a24d44428aa313f222245468053154906e617c82c709a2017c2d2829500d60f541e7859b05d211c420d837f0a0a397c5d7865303720b7c3068119032a1ba42588baf0a320c6417686fb13ae27341c189688373321413a824904fe423c28190010bfa3d447ab8ee11c423d6473e832d0b2a09ac35141718432011a05dcae1181e1602023c37b008d02de1088f04808f01f411382c70b92169400c80bb008e01ec0b380b700c230ec1a281b8817701f405d82f902e102ee11380bb058d05c61b4817100fa089c84d82c704ea092414a806b04c20bdc2d68fed0a020a6a0b8c07d044e0b1c2e485a5003205c4023834300f6059c05b8061187606e60dc821282e301f411382c701760be4336836900fa089c84d82c704ea09242d282610b3e0f3c20682850bfa36c205dc5c90b4a0064022902d04c6059c05b8fdc80fb0b24163826d04c2092411d807900ee035c069822306d20a5417c82f708160dcc1bd81cb081202ec264902519960064017807d073e106c3cd81708993035c069837304ea01e403b82230992140652b879a89930dec1b9806b0c0e00642648063023218fc29285fd1ea9072e1bd83730a02102c1368261049208ec03c807701ae034c11180c306d217ac00c81cb204a16bc2f145eb858e09d414d41cb858e09d414a806b0c0e006426480630232072c31f429b8a722f0c2f28d9309f2070c35c86d70bd608dc14d45eb9e020844711440b86e60f541bd83ab05f20b7c10b826d049201dc11180c30cda12342058628839732142f585251b26072c771807f1b7118a62f58d931b6113260a7853a84770b24163826101a601e403b80d70446085c16f82f906e60dec31485010032018c11d814f0cda102a11dc2c70476132231fcaa305da26da319cf5904a63bfa314c01909cd18662fc83248bd7321472b8d8d00fe363473e85eb2195072e2f286130cfa1ae435f86d70d0e025c6da82371b3d05c664281710c32396474e8e811d36392c6f78e650a660c9c2f581cb1f9d186633e8db08c2717940e1460d89a21262256c6490959182626590448aeb09142ba81228817102c8478e890c1a01b207ac0f101e9181e5728aa1136a00b456842cd82020b322edc5db1cb5109670c8e7504a23bda20bc417084a0edc1de8e1e8c0b10341d045399cfa2d246c6451d8cd61472206c53908191806737839b1c5104ce34f81328bcb010c2f245fd9b263a4c6c98e611d1e37a43949029042117de50989d88be31e0c56245ed92d62ff44d445eb8cfa138601e84e08bcb00ec01f8d7a8b5f19242d7417182e2176212fc4d704bd16be32285ae8bc708741f845e195860b0c54845d9941a149450745d38c1a020a2e4c0171bad05c62e4852515d22a8c0b88ada8b932b9c550817115b11716292894a8b7b14944fb423b8c920a4a02fd02d0b4a011403d823b17b6017a192c477064916ae1de85bc8ad713d422643f789020fda1c7c03d071d09062d582408973197425c427d8ad609f2097c5a7025d020e0e280828b7f069463940c7806e031a2dec5330ce916e632e90588b6f197462f420396ca080a2d6c5ad181e2ba432c8ae08b5b2ebc2c08135153641c449a45a9857624fa2d2c0151fad168e060806287370e6c853459f879e0ea42cdc48d07a9146655f8abd0caa14622cccaa5090627e225fc28f16ca059a145c4bf037e0a2a28ccbaf134e2abc51c8abd151e2a9c4ff8abf0ba20484184851887470e841d184d5003a075a2c9c2b7056a25ea2c8c2b7056a) (ReplayFast.packedGroup 6 0x5bc4e484a70cca0c1406c90770de602340178167040611442e585df139e423c30187570ab226fc1b4909a811b088c2fb807900ee034c06b808f02de41dc37d86f10de60adc15a80191392199406c808d139e0c0475881510981023637384a7060a1e1c3018fe3045202342d6837f044a1302046c7870b820a54031828f011a172c05e87570ab214120b7c12905be134a047c4d305be023c094c129056a0aec5494129933a0adc4cc408f847a088c2fb8305011e0aec15b8e51134617ec18b82b7057615642ad8505042625c2047c23d0be2085c11185f702de28f42ad82950f0e17ec32b84d300f204a403b801901b2034c2a8808f0ede0e7c7588593051a172c32483970a0a0a940f285828b2726ac269822904f6046c260439f982a121413d408f844617dc2ad82950f0e2ac4253865709a604a401786e70e3e44442e5828d045243fc7f18a03156e023c1cf837f1f7a14122a8c2950f0e2ac425382230bee195c269878f0dce44442e5828d045243fc13dc2f7140505be2fd82230bee195c14a8787056a164c4e4855b094e09ec3c787950dce444437e85cb06360a340b7903084f70a543c382b51392129c11185f70ab6195c2a881e5098217ec2b1827b0de605e43739111059e172c5354551856a08f4269855105ee1aa627384c08aa3088c2fb8c151d62088c2fb80d905d230d42a8423d85f2134a095c23d02550a16321863d01060a12140c63d050208fa353c5e115351a962d684ad052119a672a86691dc91a561248f828cd31a9434a8ea303d207b476b86691dd11a9606c8d2a8d2b1a540ef8d2a8d2b036477246698446144c7f88eeb06f634ac10b8dbb04ea09fc7678e550cd21a5435c86d7042208dc70184211dcd19a612e86688d2b13e401a81c30d4619a61298e031d9e0c743344653842a011a30dc6531e2639a430d81ed1a7919be16786d10f19194e1ba8f108c370ddc788426584ca05da001c5db00061342066c0cd0c360812319ce7b1f9d187e7ef910521c1014e11180528c1b1d3c0be906c8bc705f483745e18cc6417c2dc45c186160c3c3c345bf863a011a1c3c03d070d13862f284e08b4b087c023459b91261b8a2a8cc3f05a114fe2f08a008a77196c30f415980da0a040ac4285850a0752295c347009114a666e84151a7514762b28a6089df1544352445da06612ea1f1c1eb03d235420c8c3e3011a11740c843c187823c5474f82511c7912de25b900689cb02341d244658a3a139222ec465074d114e106845c8827114c2f1841288a729b42298a68846b096c11a44eb83ba3af222fc45f0a750ec61d883b71e9512be2578db91bb20ee46ea44af895e3d7c1dd8f8c895f0efc1de8f5a8943077c5ee432fa20a0cba24fc49f1d3613c474e449f89de13ac2748e9e882727cc2408a7c87972b842dc8ac8873b35bc67e825d1a250e2e0e3838a840b071c10281a512750ce60c98cf080a7014c149c221059108160e3838b134d052603a85be817f12bc55c40b78d9a05741df8d5a80a702dc294837504420b1c1878149043209242bb80530756166c17481b505be14fc34a8e3f1fc2364c19c85331cad014e05b852b05f20dd428f822102920b1c1248577052a00641f58261036a02fc2e58285082612b4297820500a60e7424f804f0cde363c73f860d1d2d014e5d7855300a6265454f42058a72364c34a81df1d7102fe16f852b0a520c3c10c8221017e041439f80070a7e0a4a05bc261044205241248577016e100425085c107560f542188f93079502de136822102920b1c10c82490aee0a547c982f9016e08141be85c10797356c189815d0a6618342d28cb4840b0fec2a98053181e2a7c4a389b31826050a05bc30f04ea086405b8205050a0f2c2e0837c87970fec2c7858907960e8a102cf930c66356c0ae83bd082a32d432982051c4902de7c9863311aa105c0118d9303861a9435c81ed0dae02da029d06b00a50d666fe83bd1ae902fe1b383590dd202fc0ca908b09311a966a98d4b076e3382225cd8d1ba209746bf438b835a112a11fc23f07151a862b984068bd3128c25384a915d511e6241848112990fae17882f70591013e1f5804f1416288c23c8a168bc711fc24289ec8bbb01d44c4457d83ca3a3a135c26b0afa358c0f58d0e8afb07bc0f48e8e8a3b17a46b481eb1a210d5e1ab85e287ef022c2f143eb87ee0faa23ec30b0a390fe601a8031006e36246c8836d1b190c360e083f881e70c340794317894e0c5a159c329056511d623e8a21145211d450d4137857604da2b7cce503da37321e4c015079111f623e848308ee2c12095c4d70bba04aa290c5211a0510a6240842888f719742be43eb975a11ea099c6650632050c37b817d02650af61ab856f07d5052615e82c6811f0524047467599b2335c12e8cec817b0fbc03480bc87e70d741f9405d82d605a402e46338cea2db474284eb1d0116663198e7c847f0c3411f4397805e02e41cb431f863e19b229fc15303ad11ee571847b160111f623e8b0887970f2c03643ed8a7e166205ec3ed07d602f466845a380ce0a0c2d1469d80ea25da34dcd6f03be3b2234bc1ed17051a566878d931a99139e4ee848312d90a4e2738292866312e432c8663161502e605c8330862303d409c4189862206221f2c48b07c9062618581888d1b399472081e71a0d1a0e73e8eb903be))) (q (ReplayFast.packedGroup 6 0x328a0a5c3610082129c251814b142a17a41fa83fd159e02444a7414b86020d840a584a5094e128c57a85e9092a125c1fd8acf15f2408c57b414b86020d841a78c630bd20fd423880410c72129425384a315ea2b3c2f4814b077e0fec1fe816d15ee253c0d98e27155d0d86074843318b50d3e074834f087a316a1a7c361069e0d8c1bc8b3286c70d3c074858d178a077c5fc85131fe10d861a78c6906c2116c599436198d22f140f0845117f10d4621b80e8869f10f4074404181d2010421b8b58808303a402087010e56104420f8b7880830c045b78041067e2dec5dd8b84867f10bc0744301886603a60748301071a03a419f8b5906c6229c5af433f886a0c060748b6f06c60c040748b8516f60ee4261833f008221a219fc36309ee03a45c28b7b077218cc243430181d210c45ac80e906c6129420d8b7906022d7a074c0e906c632ac19f8ca3069e1d143b38b3b183d0cfe07483631956145419f8c5b06a210b46514351877e130a19fc03d077a0cfa074c0e906d631bc1ba840f199103a61b580e8869f0efc24340e986ea0d8c27884a9094a129c251852318d200f41a88361077a14140748c870e021c1464c870d0eca0d3c25e879f078e32f2291c40f08b60ddc599445b83da2f12207c36106a20d8c01e840f0f2e3232207c4f701d200f41de85050e021c1c38687450a6231e420784871905103e25284a3078f116c1e38ad686a30d8c01e840f196e1414380870d06a20d8463f43518a620d446598379168514765b98ca30776316a28ac41b193d0d8e669836317cd14162798b5686c7141428a8c7517160ef41b18c910e260d421b1c505195e07b41b18cce86a312a4253805106a11456657851506da333a28ac1ed0a0b2d4c657850506f2333a282cb5303d616fc627450185e2089a275c07f010219a2270c3290ffd0c5e18b8a8689bf39ac1de8e7683630ee401040d38362034a26cc367021e0dec08b43858c6a12ea185c6570a4d019e033830a84ab09541c282250963094430d438584a60e12141c4f5050512860f68e5287cb33fc1f28cea85c304fc167428389e239e209dc59d03da04ea0f2c5bf03c9034e06984de845b36641de8ec281a7034c11641e59d5e07940ee81eb1d8107962be8e46836306c414182e1077a3a6c0f28e4c85c336440f28d84836306c41de82e0850707740f58d9b077a3b1a02dc05b0505017602d805c82b3016c0ac445380b6114a235c05b0a450c4602d83108223016c088445980b614020a2c05b0289054e02d815281eb016c07a440d80b610321c0c05b0c090c3e02d84588617016c235406780b6019a002c05b000904e602d81388247016c091410b80b6042a059c05b0165042602d8108820b016c082406d80b601b2031c05b00c50b8e01790508583120c0d190e51ff6428a125c24b04ae383a123c2590449030602d8575004a0302101c1a1133d07ee690911e831307fc1c0410f8ace426c25840bb8c2e0892054c31d1b4d01f62b486a080b72ecc1b5807d017602a45a58bdd00b60c2c0878bab1792011c6198c4704962dfc33e410f80b602a403e8bdd16fe296c6668b0d048e30ca054c30b021e011c05d80a903c22c8a087c07d05c502ee03e80bb03ce02a205dc4a1015101f603e80bb06f6145205dc30f04da043a03ec37b00b60acc0fd807d017615dc1ba8188817702a405d81df176e080c5f040bb9652080c5a7407d8a2a016c187830b0186193c2c680bb0582092403e43438a260d0a25cc6ef1f9e13b473a417582ea37da24ec6651725114603083f7805e40aa1f2c1611ad50f7e03f8386876700e4019804119c10ec62e2894880f700bc03d43af840207521d3c5bd13e90a0e141849c873f01a4845837c806b00d46f480331a1d0b36331813f059907362ad820881c319740e640c58ce20e3c44d8a84809b01fc27983270a66056c0ab80310e822ddc19d80c70cae1c040628fa703fa156c2c187770302038402681fe825f09fc09743359b220cd421a8d80866b10cc6ed86a3066a10746e943358d7a1d7412e8595131e10b46ea4305860a0ebc1db83351b710e5e13482fa86af045c1134335885a0c141db83b31ba90c5e18b830507663a5218bc305075e10b474043059b860efc7ba842d07610c063988fba82a30cb40a842818c920a02068c06501a10ace19b84e0840b0e2c10242a586e20f7a147c30f0b4504461e383e48173061c08880b8851b1c4430690ea84f70e9c1fb83a0847b033c3498334806b00d401f8cfa819b06b483080cc845b13ac74042259c7237cc1bb8d0106ea07b471d4203877a13cc11641bd8442011a0b8c24b0c3505be6d381611c2d02160428afc82cf120c0b84151837a2c4a095cc0f044212e206bc51d14d1034e26c84de817f35241298d34817b1654159402f8b4a00ba047c03b150900be1b9802f01b2369c06c802f06f63d3406180bd011e3c6205ec07f1db1023e17690cc80f302fc55a40778a7207ac5be402f843e134c04781c502de00bc03c82bb00ee141410b8a3d1fb61b4c558812104f602360ce8b8880f3036411185f7005e26ac069808f038a00642698787052a085c0958971211e132c1ab85051fb606643b785b8805f0adc15a802f0bd625b203bc0d300ee023c06c8ccb20360fc2017c2b7056a01e403b80d301ae0a542e08787044617dc2698019011e) (q (ReplayFast.packedGroup 6 0xa540df8513205e03a426e83610686086c75840ed86ea0dec1b381ff024e0874792805101d907fe1ba81271e6503b61b883751e3200dc1938ed909fa13cc19d8701083e3cb46d381ff01da04b4779421d86ea35020d0c38f1a4d047e24088a2815f04fc15581a1023e08ac05783190c5618b4375821c841f374416b8d8c82a7054c2e940e98b1603a2032c1d300ca083a1b1c59112c10d8625683fe86bb368420a8f0e80af029c2ac805686b705bc0b342fb86820bea087c5590cc6437a02ec069021d0116022807b00ba004a1abc3771f150d4e27a8d1c86a33cfc0f68e76866b05a400943178c8e07ac0f48ce8861b0cd46ec430b9d22363472b8e8d1d2607f438c8b3a84ab38cc71b8d7f16763812127ce910cfa3d5a0e5c1cb01022612126c255049a096412743018d361942122c19f0122091217dc48d1fcd08d61fa83ee8047008c20b8aef046a0c5a16ac64119ce18a46b542d3835e06b449f4133856a04ca09cc63d02710ace27a8fcc831b1974335405b831a016a0d9c2b3036508c626d823082eb19940ba412d800a04b2099c1a7026506462068190847f08fc1448122849f093c12d8de2849b089430d824d04a905160c281950289080e6ec8335095d043608682eb05b6266c10189b91366260c25a82f102cd080e16989b5136e14941798eb1133e0bf40b38203189626ba169c221021b26cc4cf89b71d620432150c37306d60a7e1b8826a848f41ac53042458a920c2a121c25b04b237c2120c31b20ea05d211ec46908ce06347e14231899613540e8838281d3161c07440818102072a021c231008600ec6d942318c9639f20cec19d04ee342c0188d88836717946c480391bcd044e0d98112843b04fc86c420f80d2145c1f84135872a04d20d9c2950102398a0c4c5cd0bea16cc32a81b30fe105ae0b58e6b1ce239742628fce82d7070c33e86b91de210ec78d40bf817e34220b4c16902d6018a0bac6610cb62c2a006c25d016a00320b8c16102cd05061828f8c826338cc7978f7d1ac23e040988f84824701b416a8122818b37346c681ed19c9025e67d81ed1c69020612c817080af06b411e4055814a033c80c8fbc806735fc71083bd1c6d0036006836f1a910036004842d1e7a36bc0b0803306ba3c9c20e80511e6e039c1ae8f27065236bc7a1850703123b7a004c00d041e386c6bc8337018a020401e81751c32385c67b83651c2a141438586890e021c347d38509077a13cc5cb8de503c205041a9800900aa015c1c38097033e033c345830d027e296470041419c02041c0fe40819c2e33dc006847101020d9470a408181020ef401e84f30a0a0e1c380870b1f521a241c88b6717ee05041ed834a82eb05d467b8337018905d61bc8e16801b003467b821d018b03146f2400d9af200346f28e1706de0d941bc81751c36384c2d48cd51c2a386425c81c5064e1424380870b0e0a19f47d386890eca38047e68671071e10640fe8a850af217fc09f82310cdd08be38486ee843b0dac70b420f885a384a0e0c20d1d11031670d81c11c26083c33e80c51c01083e1de8d788383384c27d8037064e35e47008e1b00fe0ef4282867d018e1c040378fa703fe296406f82cb045e0e5c70440c5844a3794709804304aa08a4377870b0e0a1a243b2856b0c2e03146bc406784820b4c033419d807a00dc0218cd88317062c05a85808317342430a8cee830f199c32c857a830310bc029416d80ea067437b86fb0d3e1a444c5818082cf283c503818702da088c484896300ea0694844869f0dee2f340b3416d941e2834503816d121225944b1416d941a061c5078a070ba2176425d878b0dfa05b40c3800f12c5061e4b182bb141d05b610f89f882cf08844fc4159818613ac04b41098dfa0c0207ac58900d903ce60785ee81e30a840b3895508ee256a06ac479053e256a05ac257048d021e27b8fce804b197c03a82bb0bc643aa002c623004a088c310800509fa04242964005804a00bc31180870486169c134862103820b9c122801f099e00142e1835b016a08741a88360810f009413480d505f50096134898d0b4e09a4173824505e60bf401281b501e9009631181870b4e09a4173824501e2090c4c98621004a19240438290804b0bcc31381590b4e09a41738245002e03cc0128f830486264c0e0816d0512170c352818b07d2426c2e4835682b3169c13482e7048a03cc3138e6705e60bf412186230c4207040da80f519860ddc107816d02b214f414485df01d2340a107c58907ce083c06040d581b6035407a42fb85ce0bea121c26905ce446a079c62708660f4c2d382691326188c310906906c6446c121861f004a1d1c1d484d501e50d8e219862707aa0ddc1ba83d30b4e09a44c986230c42107c1a8854d05ce0914012874706c30564681416f82de3cba1a8c6230c4207040418289081a16ba0ebc08303ad07667488f3303d2359209cc2890a36076400f8138809b02940664041808201321a7c0411fdd0cfe0209110830301040c0430d808219fa180c0410c7506ce020875682db188c310806c82970c3425f4087810e1162089cf3d1ce6094c77a410b88a60b1a074c4fd0216044a020c0e90bd20fd425384a3067e2b3c0a58041077a0eec66040e981d20d445d140e981d205b420f8c9e82db03a4217814b08221cb43a1833700821294251851d0912) (ReplayFast.packedGroup 6 0x88c0868a9f14d22b7c0b38097001e002437d83c900261aac081902705ce2a5c0578a8b0296005c10b84b718020ff41d28030812f043404b8a68823b046c1b58aef043e01641b5811d091e0b242d4411d843e016416483fd07560dac06c82170746051c286411b843e0164164410388e229a40868167020205942478ad681fb0644272405985f2016207cc36b0b5103ce56f906b154100c61b580d901862bbc0188edd1b5a351c3408f2080630dac06c8e430a9e1da4343870901be368c69f803102b1037e367833b19bd016610b805881132f7c562405981be0bdc02c8089043e41ac3318baf01fa12cc3a6874f0f0a1db407c80f3147a156c14c8403154503ce29280f30c6a038207ccac5031a28fa044c0df05ee087c07c808901fb100c1f6408985ee037c02c821f01f22ebc331836b01b212cc3a7876d01fa131c15d8ac501120b7c09440fd92e206344d540f9856e0ad42738564811343943a5875f1ff2120c16185fb023640dc810854507660a8a02cc3fd01be088c17b836b043e17dc07c8103023a28ec5008aa9052e0dfc02c840315420eb47cb846f05822a4202cc2f701be087c11185f701f2047456089870e9206645548331175e28ec2b08a01090602c41f0830903120a5c1b580d9147602c42b08a01040e082429b808905be09bc5b1853f186e0ecc07e8058823b2cac04e8a2482072b0c04e8b0a81f3088c2f640df843e037c17b80f90cae040c4ff8abd0a4a0ff42018aa7153e15642a4848508f61dc43af910d05be2a3a081c2f701be03e42608baf180e1be43b68103189215241fe84030795040e5d784c1180e156c081821714a1040e260823281f313045118abf161208cc24e40df84462aec11189d3056a088c17b8a1f160e0ff42018adf01be0b7c54c40df890a29ec37a875f0df61aac1e682d9076e085c06f40e79a8e34fc0d08cde81bf088c07589d3149e2bc458381a7173e3ef2056c10d012f04040b34093896e03a46424071860a2a1a028c00707a100060008011886a00fa000c03f06e600fc14f8011007e025c1b88d0f006a080464b80011cae06ec7488de91b1a07f403f86cb0d0e01c4745832d01ce19ec037805101263a1c1628fff087216d2038c24901f2109c2da4001992e395c0dd8d0f1d2237a401a82011b1a07f403f86cb00023a2c056807101be0394730812f08460c2a038c69900e219ea056c32906be3a1a038c071023a040a000c6991a1e0cb4073867b00e2000204bc011007e02b404b8201062e06dc0ab81511ace13fc2dd8251025a34e20a8c1b703da3e2427f815104a204b478641b794fe3e1a0abc25d02a3403c2b740ad86e200fa022c35d1e1e0acc7684011807e0dcc01f8035015a01a40088cfb1bd2381471581e903da01440048e3502b603a471b8d7f1c1a16d4112905300fe1ae435d81510eca38c42118254802300d40228d0f1cae0a7c0348e8700a20ca40dd81c502b63a446c68e6100fe039433980110cee0b5c387868502ae0dc474741578ed61c6c299832903762fbc27485091fb6041c35986d3076e1b6c0fc85a10de2115c226404584ae01140ad8156808b09ac074804482af095c034803504c603a40ab82511a7207b4786415781d20c5c2b7806905961afc35d86870eca055c07281b68597414c2208f86836f01fc07481b71ac6359422082cb0d710c5e77681ed1a590b2e03f80e9036e358c6ab83290a1210642d084271abd06de0db81ed15123da2131c1b7006a3e2c6b38eef1ed6374430d85b500fe0ca40288ac720a5095e01a8257053e0c7435186b90d7e1aec36b86870eca055c1088275058d055e787835d1da236841598a850aee055a12bc15b053d048e2c3858b0245056e18e826118cd055e06183dc815b02b401f411d88460b12056c371192d01167498d6703d23cd201fcee11eae04746a6803f015a39f46d98a591f4e1ae48298249008904766d98e7d015a29647d386b903da077c8298f551d7207a412480e91e3204942cc403f9c4204747aa803f1a9a07b473e411d815a39f40748f59023a1a8a01fc5bf1cfa388401f80ad09ea3c6412b81c3023b1ae47d38a591b6502b66d980ad1eb239f40748f55023a07ac78c411d815a3d640748f551cfa07b42df8d4c815b0b2c0568e2102ae3bfc08e826321ae09fc18e80470d0504760568e211cfa00ec27a8f1904b204720abc0ad1c4239f401d84f504a604760e186bb0eca2cec2188f52815b39f427a8533007601fc12e900f062e055c0ad80ad0d461aec3b28b3b08363d4a056ce7d0d461af43ae86b90e561b0435f825d036e316433c8f510b2a1df40738fbb012a1acc33d8c9d0bf219542e7855f023a02b41a743179cfa097435186bb0eca2cec7a9803b0d7e1a647e0841b1ea10b5e03f90c503f90af6437872520a90aae7a08d4903da39e213dc3bd162108ae6cb8eb3077a3ab20a3c1471a45087618b84d08373372c0dc421b89be361a03dc54908fe306a00ac01d002a01ea0ffc0a70ab23fdc84240e986ea10bc074843307a906fe05380cc81d303a41b88375085e1e6a074c37506ce03a484d84fd003206fc7f8850f0dbe097c28882bd0d6209ec113847d05d6411a0dfc375024e1362076c2211d6103a61ba80ed06f613f40748c93038a40bc0868eb10576086c5658107148503a61ba80ed06f60dfc64984fd025a)))) (q (q (ReplayFast.packedGroup 6 0xb66200801e84770fd411d42d78d3a07e207ec40d01f90606216818080633e640184185803e089a09ac4cd026904e6324813880b7061402d418f86ae35c205fc503017d04d626e81348173063c05c40f58b1e03d2169c54913510b360e8822682c7058c0bc88a285970da41bb909a858b0fec00f41bf8aee35ac688863f1a5d024e5598aaf13f62ab426484b280a303a4049401980320142007c00f037d0ace00783dc854f003c1694135803204d206ac00f01a903c600780f08547003c205404d801e0132150c00f0a01030600780c080fb003c03e40b9803202e214fc00f0761033600780cc840b003c1024299801e0e2a14bc00f07e50a3e007828e8503003c28c426b801e1722131c00f061d026e007809a838f003c0e340078032001a0a7c019029d09660078958844f003c11341b5801e06d212bc00f122d095600787b884a3003c4944247801e24aa116c00f11e508ae00789308447003c47a421f801e240210bc00f1229083e00789268413003c48d4207801e24620fcc00f12410776007891c83b3003c49b41bd801e23fa0dcc00f12ad069e007893c8343003c4a14191801e251a0c4c00f1295060e007892c82cb003c4a24159801e247a0abc00f11e1054600789248297003c4814147801e23ea097c00f11f104b600788fc824b003c4834123801e241208ec00f11dd046e0078910820b003c4914103801e23da07cc00f127103ce007893a81df003c49f40dd801e242a06dc00f12250366007840681af003c49940c7801e24d2062c00f12b502ce00789508153003c4a0402f9a0603a40548d49005e345a054cddd0371025e21583bf0ab9025673b8f4304a63be2043c075051902062c6801e805b01d4016405d8682167a022c3251349010604a8f7e806f01fc1de84f300820e1a010c377003f02cc0228577003e025c07480811d22004c7468d0f1d260fe401087690e12021c000401f803e025c02e8de900220cdc29c8d0f006e3a442bb80a880bb031402e80b301d215dc00f8e571d2614cc278854b0ed21c247e280c6818b0314748801f803e031a062c043077a031a059c04501023a3a049c37100a501160228081803e0002022c001012e343c02180450aee16ac72b40459d2229fc0228373007d01760008045803e3a4201dce9100d629fa00fc0430076025c2bb801f036e0ef4022401f803e03a404b8093008501165bb8533062d007e00f84fb008600ec04b82190aee01747e7867d0e0a094c3b280811b7609fc02240819c7e3f34153405d803e0cdc04b8043077a373c71f879b0756086402e8285194a041200fc0970432010c08b908b003e02041de81d8810316c408b867d049202042c3858b047d025e1bd81bd012d02a62fe8e56812f010c04b80a9066e2d245cd81eb1e9902a6150803e812f15dc0218097007a000204bc00118223f3c3828765012e3f347c38e9103d63cca04bce571dda07ac76c40938aee3e2c6b385ab1ddd01a60fe8e5680cb131c1b140438086024c6e84043812e36342d880690086092412c844b041e369c0778281024615ba021c0011b1a02cc19b80430d7e1c24377879b083637243be8064808700046c684fb066e010c0e140979b1a01a467281e9012e003c054822680d3024c6e88d8d018a096403440c59b1a030e6c980008127024c6c64097812e36341b383690add025e6c680c301d20dec67281e9012e369a061c001066e0df432980c2816702cc06282bb1b4d03166c685bf012e03a42b740979f4a025a059c0b306f602cc2df80c39b9a369c0f58d8c816733946c680b303d2369a059cd8d19ca031407480b30186092410781df024a3662061c26d073102ce06280e9012f37446c68001032635fa049c0e91b9a15bc0f580698b7e369a032c4311afd01662ab8db6801b0034004403589f20d4a018d09b00c900be0ee8d248027363474883bf1d19003e0078013066e0002009c00f005e004c01a8217018600fc04980311f9e1c2c344805907b237a202cc00f007e085c00980310cfa092402c4031801e00fc0178539016600cc034819306fa03a45e14013801e10d401f8013049200c46c985388063004c124800f086a024c01f80c30cfa363404b8e568027003c0178435042e087c06e818300260e7c01840b3801e00bc01f85391fd2077c11640138166004a063c42d007d02be19b900509e613b40748f86812f00f429a4059805e003c0008337043e085c06e803100d20df407485132116034419a82c9073500c61648c9a801f100c10b80db001e087c02c836b01b2088c3368c2506ea134c1fe8031012e30242b685a908be329422c81e7045500c602c821f09a60dd4612840306d6036411180c301e600c42928552806336ac78f8d4505da031c03f8eda802f135c28990f0801f01646128059043e134c17e800f015e03e42018059043e134c00b8030815f10bc007409786d62bba018c4370011005e0868167012e0404123400f843e016426983fd0806003c17e82e7015e00c400b821f00b20b2406b4031843e0164111810d0062059a06bc36b01b2088c07c8ca508be189424783a10ada1b7c68d821701b61162057c2fd001e087c02c836b08e20b242d4821f175e088c2a9906b0d4e03ca018c0eb01ae2a841668a8c802f087c02c82c90c1e0dac25b8030801f100c08d811d043e0bf4307805906d6) (q (ReplayFast.packedGroup 6 0xbe412880b7157a198c4d581011562134c202403d86fe043c5554031957a031c17e8a0305ce02dc33180ef04722a4a013c1fd05d604fa00ac03d06e60ddc01383d5086206cc1bd8c850b7e0eac01f8fcf0e023e9c018804b002a0372025c04304020104217839a808300fc127867d00d100560138377002a085484784d500b900c61bb8373007a07040308027079e09ac2df8369026a0b2c1c9803107e2037484781950996135c14582dd0646020c24d85d2807b0dec1bb81e4804f16fc1bb804306e600fc01381850402010479986cf0e023e9c01e404186ee009c1b9837b00ee3ac201ec1fd1db1009e020837306ee00fc021803d06f602bc19e87070eba009c0a482f502ce012c177857080970bd40b782ef05c501061b98377007e010c01e836906f602bc19e87010e0e1c14386875d0eca009c0a480411e623c9479781170a12012c178835a80973ccc086843707ee3cd402581b10c2e0c1c4b28ae8829300fc0578043007a0cf4383875d004e10c4217860100830bac2b84027808600fc3cd83bd1e9a10c4217841b004e2f0c2218040828301d4067413f84020372001c0030599049e00182b2824b000c1204123800605d2090c0030541030600180c08237000c1d3411780060a7a042c003010904260018296820b000c18f40fd80060cc207bc00304bd03d60018a1281db000c58c40dd8006089a06dc0030cd9036600189ee81af000c52e40d5800625e2069c00313a5033e00181b88193000c0d340bb8006060a05bc003158102c60018a78812f000c55d408d8006294a045c003020902060018a8080e3000c527406b8006219202dc00310cd015600189a880a7000c06c40518006276a019c00315f500b60018b06804f2f0c019825b1e990076074801c8043000c16989ac80070b64001401f816a090c74f401d885e1192007c6510d2e0c02001c003024e074c02940038442000c7588003018e41ac0108003018e0b1408b81c51592064457081ab179a1bcc0cc82191fb62902001c003001e00742168aee803b0c3404b8f3a801f000c00e800f081201c200ec01f06da000c0a0800f83de008400f800309de0db41e283191a29000e162800f00a2009c110800305ee2ebc10c82f906fe007c02d80c702ce043400e80750341009e02a822100060bdc007804704da09bc10c82f905be0a5412480270a3e00b400f805b80aa003c11080470432000c17b858f036a02dc02d80cf050a03f4045828e805b3e4c5d780c702ce0434181809b0df61a4401680a702da01d40648121037e0f9456a8161017500b610480d702ca04840464027801e000c10c82f704420a5403585cb0c6e00b40638167021a026c01386f70de61b140cc80d3038a126408c8149031217440b2402d80d60dfc001800f04420bdc16f82f9043200b4058808101ba174408d40b181f2174407740818c6218b414a809b0de61bd4373875f01ee056412b820f04aa175c2ea813f2132121429d8f5d1b6e09e2035c37f0006003c11082f705be0be410c829500d600b406a808102ae06f411181030612158432d8a7b0bf60422040c29501aa2ebc0408207045603e41848561016204fc090815e81030a545d7809b0df61c9c7de808081ab087c09180db024a0c242b085fb0cb6042404d402d86fe000c007822105ee01540238219003e163405b8203038a024408389e113c6257401689e480d7000c007822105ee015413680471f262ebc14a82490aee031c0b3810d01361bdc37d86c50d2201ac0538075019206fc1f281f702c218fc67940d39fb607d403a82088103081c4ca815080d726540c440558302003e0e9800e803b007437d869100aa159453280d51f7e2b3202acac903220154520401d8dc6158c571400f801e00541d284d50a5e01ac04080030492086484780d301da15dc0e6822f16ee19f473b400f801e023c00e810d0546088483580c6803b003c047808102a9003e00180ed04420bdc17c821905020194048800e8007007c1bb80030442134a001c01f06d60a4c04080030432190c31e811703ae00741d2852f033a023c2ed80f502ab086c0f68c0881eb15dc5bb83508007007c00182210b1e03d41c080fd194a118c197400381020a4c010811703a63214149802102aa088410c83a309a6023c24885a9021a01d400141d386d6007a045c08b00c5061e18284ae819f07542a181d2819b0924304404d8146033a007c2810982061c066800f009a09ec51b431999b20edc686430d88e2025c21583b51e5509ee05380a51492304c04e8972845f00f427141cd811e0ddc01f819f80020dbc04740e784ba0022047cd471a12067c6938d4901ce002435186bb0eca337c0478d3f167610b46a1419f811e10cc69f40e7811e10d469f408f9a8e0cdc0738d4901d2342404782b881cf067c6938d3f19be0cac03f86cf0ce2039c13d8701027e3e9c0fe80a50695067e2b68d3f14b63422047c56d19be023c18640e383fa08bc365408f838a34fc01e84f31f9e1c043858fa70d12349c0fe808f01c602940e6819f15050c362b68cdf1a7e181c6934141885a0502182c2d503de16a20a0c305061a05041da8f788223122c088904300c5031e54f80c7021a009455141e783ce1e3218bc37f021d0c3e1bf817e8617420c22342ed8a4a0bb2128c39904a226040128a6285db302c58a863508b9) (ReplayFast.packedGroup 6 0x372012c069004a25dc0fc896514950096034806f004a1f5c022805707ae14948018ff318163e6c3a6874f0c6a15542ab817d01461cd43b6857f09e225d422480bd088d01be02280690cba149401482bb1f6a056202bc0690a4a01bc0228057004a17840ee40578052015c4b9406f92ee07e414d8a4680d3022c06a8071035a0aec14640619bde37ec0ef8cfc80b70bac06e4059811601d406a4051841e01d44be4045835a06a4014403d948204840b380dd05e60b6c5228059146900e615a834c806726ac4b689dd0b36267200bc511028a005a016c02d006608541644033824e00b6019802d08620bc4269843502420bc401081c7002a03ec04785a9062a1bdc37d869f0e4e00e4834817f07aa0dfc1ba906b1a06082c0b481190a1600a4069886f137900e60868a31054500b600a801b01f610dc21a84310072085419082db064600f404785a9005a0434151807500c100b600a801b20d205fc1ea80c106fe0dd4089802d0556185c04a403d802a006c157803d0ae241a406080bf02260ac402d403d802a0b543cd837503de12ba01cc01509a6023c0108421086210d417f8045220a00f483482a50072119201ec19b007900ce00a801b0c1e263421b843508620bcc2698045033a0b9c019837501ee1b0c0e5403d85460432019cc85007a023a016c02d025603f4584402d805a01a401980c515f2275c0d286ad10dd00ce0878029080a02ca016c051005a1014019406993822bcc2028aec80ab0bcc52a404d831e33fc12e8d14801b02d4006401180220e6a023c3e30bb5011616484d30b5100c61fa82e880430154018852501da0084022804d0052268422281ff08e2011c1bf817f018d013602a80310042011410280250bc20762022c0f3134e0a6c55340218062015401080f3134e259455740218062081402a80210a4a0aec012809901f1008602280c7006201542928029008e008460d4047890211fc4b082fd1359008602280c7004201542a085470fce1f8c014803101da149410289a3200632040348ff30ba21d343a7855705fa019439a868f0902011c2148091009a05f405080730616058a022c03101da0154292820507ea00ec11d818505d20fbc03c837f00de01dc04985d10132179c15d80650c220112018c20500aa2af407789ab00ea020c063808515560fd40188184810b03bc0538fbf00161a2c238871f061e21ba018c055040a03bc4d580750106031c0188ab7157a198c1fa823b046a0ba4562837f0c32280a041c031156e2af433180ef089e11cc3a4909d00161ce451e809f02f2029c555808306fe41e48468ac505ce2a4a041c57307560fbc741810906ca13ba040c2df0035015605b8097019206b407a808700a901f68078ee280ef061484d801506ce06dc748406f935a02a44b28ab280d70bdc00d406985320bb44d54061815a05943ce818880bb2c0c2e384350081007e00f8e7701ce3d0a02dc4e704b10106139824d003500e604280f1069a11d414d802512ca2baa014c147007206f4014811d0082016416d822280b312d4029c2eb00350106014811d14ca040a01cc14705e604b40818d3700570be400d402985e20bdc00d812d05fa06f40a38103032e04ba00dc02b003600a40a5401b808200ac00d8251042a085c2ad803903460e642928c8080530e640158039045a014c10a802880a702741284029808200ac10b855b073200e41788251035e00a201dc3f505f500ae02c80dd007206b402086630056016401d82f3146500ee02c8039035a010401d882d0732149417889df090643947dc87490e9618d47fc875f00a60b6c516403b85e201042ad803b0eee03841cc403b808200e43a8872720aa4394238805b00760e2202cc21500b1016e1798412807705fc1bf83930075016601c8a3104a1014e3738663214617ec87f910d067e30bc2db90210b2e0162026c06f0099010601c801b04a20bcc0208080808f024408f404180d6016c05d82db05e2035c82b80d880370e6400d80388077052c06c886f13d100e64c482af0162091c023803900a609440d580410c9a00ec6b240418072014c0c2820100020cdc02183bd0d9e1b1c02040538162014c12340398162091c01c80539312085402e4039848e02c412881770df61a4437981990df21db40308a2f03561994023805310be21844c482bf00ea04cc0a1826501fe013401c80a114de0fd453480cb10da0394294827f042501862ad835503ce0b42023c0b1048e2624023805d945e029485b86910eee06341cc4047842a011c029c015011e1774123404b802a023a01fc19501a20a4201ec03d1f9e176a01ec7050eca00f42268350807b128476d403180622b1407780b7157a00f450190e50cc60a9c01f909d147900fe0188ac5016e2af401e8a0321ca1d2c3af87490dce120c3318201007e12340258a93096a30bc16185fb05820b840fe854503f61872025c031158a2af401e8a03090603bc05b862f0b0a2aac1bf82bc807f00c456280ef016e2af401e8a0321ca1d2c38e848301b6031c044824501220f0c549804306fe182c16f84ab00a601f45fa823f042500f605b803d018e00c45628abd054e0ccc3a5875f08fe0b9460a8a92807b125401e8aab07261b740b9864501720fd47d7403d892a05fc05b80ef062e2af2018cabd01de02dc018803f1406124c01e846c807f))) (q (ReplayFast.packedGroup 6 0x1a004c0530003005400180e9001e000c1b884b7001203ec002806b010200ac5d78021027e049437d86ab0022006400f8001003a003400940118042019409482b7056a1aa481c40098012003e001800506e2011c00c80e90506003a004c00301d20084181802b010201ac001800506e2147c0208229005e001e02580090032007c00980370039001618e83eb0042000c14a851f175e0c5437b86c50022006a001c003005a0132001c00705e200540018d03038a001c026800b00060b6c191832105e601240028c85004610bc0668187083e0ebc01f814d008a0dfc0838033006a0ac4012803a806708742ed801300720f7a011c007009a000c0058005007a0b6c19082f30646012439780410d2a00cc021828704fa0fd421f8111004600ec0568008809b014c00340498402054a00bc249002d00b6124802c8003000410d4023800209240114045849208f2021c2010492030201fc20108d500f61008520807709242b8403980020ab201ac249055d00ce100824903b500c61248992805300046ef40278002393a00fc0011cd500760008d86803700040fb4019800239da009c0011ca500468358259046605040694007802a001c17c80110035001e00380118006004c001833708660dac0084013990a003e000802101ba0aa41008e771ca6361c10d8e6b001b07f436380de800f006c17b80dd0042000c003827104d23e4c681821d083e003413a8231039e017400e852b000a10bc6428187003200e40b5400d8002340c3c38f99011e39d473b8e531cba00247388e6d09d206ec299807f01ca0cb42d08454800f008409182f705be03740018baf06361bdc379869f0dce340c10e820d0416003407d8267000e08c40e7805d022a10c42108465003203c423a8137069900360008d03036a036c010804104520c4409c80ab00da04f42f982cf0252023c73a800d0236118415640078002127c10087871f3239d473b8e531cf23974736859709c1000e18e8002800b0dac216834100023a340218de9002605c2001c00304920b22001c5bf063a000400d82f901ba041417b826f04da098410082c704ea000c6ad815d06261a3400781fd0d961b247d387090db21d8c3678211046e2cec65a8ded084637aa001c001058e0a54010809b0dee1b1406e81c504160014131810b000607c40f9800d029e001c1a48048801b003403a80f101d6096429280ce801b0d3407580d30a4a2752000c001001a0134124801e801b0054013837101d209dc25b81c30d723e9c00d805b0402003433e83710002005401881e906ea3fa2006c001002a01140f4800d1b45009e000801b00b6080401940059b160372000c00500020dd40614001800a000400d826d04de00547c9803503861ae47d3831d01ba08046c9802680030cdc1b58000800b0924016802906e203a40024029863a270c01f4005800a00ec1e0831d044a03741298201005200f200fc01f003500f6002803b0d6e017c1e0822504a6038c6bb4033802a087401e8033011d007e016801e809b00540f581ed011d011e1548020807f001400a813a80630dd47a64029882a35da00fc005049a03a4018400d9daa07f47904005800a10cc002800d0052006c21a815b002a0dc40238371003d0036014801b000a00b4006839a807b00540f581e91a62403c6b64029800a0dc4124826105d603741008029066e067c019c015043a07b479f900f1db500be15a82b7006500a61758787000a0bac06e826104d20be417b802f04ce00540e781d1005100be0028371002a0ae2014c42d083a0dc41a2836b068e0d0400c804f0261007e00a801e804f005402281ed0051007e03081ed0391001600282670059001600f800504d23e8a002c027003e03a413485a71326006c00285b1002a00bc01e83210646019c143828900c6182401f403d802a087401083030552023c00481ed1e7e00dc76d4027803e03a401e401f804e007c130801b063a014428f80dd00420804181804d03be319c02a4051803e009c130801b02b6015c0f681df00a1015e00a839d03c20ce4007405580aa0d646ba8dfd01c637d202ac25d1b3a3b2c01b8ea880a3005400781931bf5013606e8201002a013433a86cf0e023e9c0fe8cf304ba34ca023c25d001d009e00f831d04c2006c01381df18ce3afc12e8df8804f005467c825d1aa9007e0138d93002a062c05a801f03da002412e8daf189a011a013c051003612dc30986b91f4e009a028c0b501ce382a023c0371dbd01166708d5303fa34a2013c04503d2368c79080271da9011600a8ce11aa6009c694403d802a011a01dc25d096100c6125842480533d7c03e8db8804b41a44df400b842a0094528802501ba01540148025011a25ec03a800b085204844f2400b80520094046897b00ea00f401d905500161d240bc8a490e720fd40bd837f072600c201dc02501ba120c17889e4806341e4526402982a2009601282d7004a037402b8051005201d4018848305e22572018c025005201d43eb87db00b2015c028804500d200f42928fb91836111431a85550aae15144b983f500020cec38086b50b66179a014c02500ae0114034803d00b2149401482bb0bc20774018803b01e20a742e8815880d3009403480dd00b2149416b807b05e60142034c02500b2149401482bb05ae01144c3874d19021e141c2405785e6) (q (ReplayFast.packedGroup 1 0xc0748001005a0022000c0050012000c00380410002002c07b818b05b60c8401881e3002e00fc014825b004d001e000800b0612001400183710a3e) (ReplayFast.packedGroup 0 0x2a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23162 : (runProg 6 (evenMask 217) (s23162,get4 s23162 0) p23162).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4695 := (m.poolC true [44, 47] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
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
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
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
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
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
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [27, 57] [30] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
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
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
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
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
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
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h40 h84 h86 h88 h94 h100 h106 h108
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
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
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s23162 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4118 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1129,Z5145,Z1129,Z1129⟩,⟨(R u100 Z2068 100),(R Z6266 u40 40),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u63 Z3138 63),(R Z7070 u85 85),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u1 Z201 1),Z4510,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1371,Z5585,Z1371,Z1371⟩,⟨Z2363,Z6580,Z2363,Z2363⟩,⟨Z3342,(R Z7254 u82 82),Z3342,Z3342⟩⟩,⟨⟨Z471,Z4753,Z471,Z471⟩,⟨Z1553,(R Z5865 u112 112),Z1553,Z1553⟩,⟨(R (R Z2593 u82 82) u118 118),Z6747,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3632,Z7591,Z3632,Z3632⟩⟩,⟨⟨(R u15 Z741 15),(R Z4968 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1873,(R Z6092 u70 70),Z1873,Z1873⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6898 u70 70),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3854,(R Z7827 u40 40),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4174 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R Z5188 u112 112) u124 124),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R (R Z6324 u40 40) u85 85),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u94 Z3210 94),(R Z7130 u40 40),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4546 u124 124),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1401,Z5722,Z1401,Z1401⟩,⟨Z2401,(R Z6632 u40 40),Z2401,Z2401⟩,⟨Z3437,(R Z7294 u85 85),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z519 15),(R Z4809 u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u94 (R u88 Z1646 88) 94),Z5960,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u20 Z2654 20),Z6776,(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3682,(R Z7650 u118 118),Z3682,Z3682⟩⟩,⟨⟨(R u15 Z761 15),(R Z5004 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1918,Z6140,Z1918,Z1918⟩,⟨(R u49 Z2932 49),(R (R Z6964 u40 40) u70 70),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3894⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4348 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1283,(R Z5477 u112 112),Z1283,Z1283⟩,⟨Z2203,(R Z6466 u40 40),Z2203,Z2203⟩,⟨(R u127 Z3252 127),(R Z7175 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z349,Z4638,Z349,Z349⟩,⟨(R (R Z1442 u84 84) u124 124),(R Z5750 u124 124),(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨(R u49 Z2516 49),(R Z6695 u118 118),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3496,(R Z7380 u40 40),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z622 15),Z4858,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u106 (R u100 Z1749 100) 106),Z6006,(R u106 (R u100 Z1749 100) 106),(R u106 (R u100 Z1749 100) 106)⟩,⟨Z2756,(R Z6822 u40 40),Z2756,Z2756⟩,⟨Z3741,Z7686,Z3741,Z3741⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5035 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1945 u40 40),(R Z6188 u82 82),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u106 Z2997 106),(R Z7012 u70 70),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z4014⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4407 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u94 Z1315 94),Z5533,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2331,Z6548,Z2331,Z2331⟩,⟨(R u63 Z3271 63),(R (R Z7220 u40 40) u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4714 u112 112) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u94 Z1532 94),(R (R Z5812 u112 112) u124 124),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u113 Z2536 113),(R Z6721 u70 70),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3575,(R (R Z7446 u40 40) u85 85),Z3575,Z3575⟩⟩,⟨⟨Z689,(R Z4910 u76 76),Z689,Z689⟩,⟨(R u108 (R u100 Z1849 100) 108),(R (R Z6036 u70 70) u82 82),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u63 Z2826 63),(R Z6865 u40 40),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3794,Z7767,Z3794,Z3794⟩⟩,⟨⟨(R u20 Z974 20),Z5091,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z2002 u40 40),(R (R Z6226 u82 82) u118 118),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z3068 u107 107) u124 124),(R (R Z7038 u82 82) u85 85),(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩,(R Z4074 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4132,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1154 u24 24),Z5160,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2083,Z6278,Z2083,Z2083⟩,⟨(R u127 Z3164 127),Z7095,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z213 1),Z4519,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1382,Z5607,Z1382,Z1382⟩,⟨(R Z2370 u42 42),Z6592,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3380,(R (R Z7270 u82 82) u118 118),Z3380,Z3380⟩⟩,⟨⟨(R Z483 u42 42),Z4759,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5871 u112 112) u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2597 49),(R Z6752 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3639,Z7596,Z3639,Z3639⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4975 u76 76) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1886,(R Z6098 u70 70),Z1886,Z1886⟩,⟨(R u88 Z2895 88),(R (R Z6907 u70 70) u82 82),(R u88 Z2895 88),(R u88 Z2895 88)⟩,⟨Z3863,(R Z7831 u40 40),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4188,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1235,(R Z5192 u124 124),Z1235,Z1235⟩,⟨(R u106 Z2171 106),Z6404,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3224 u118 118),Z7136,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z314 15),Z4552,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u20 Z1405 20),Z5729,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6646 u40 40) u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3455,(R Z7306 u85 85),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z550 79),Z4815,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5970 u85 85),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u100 Z2679 100),(R Z6783 u85 85),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3688,Z7663,Z3688,Z3688⟩⟩,⟨⟨(R u15 Z765 15),(R Z5009 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1923,Z6156,Z1923,Z1923⟩,⟨(R u113 Z2953 113),(R Z6978 u70 70),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3938⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z4358,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z1288,(R Z5486 u124 124),Z1288,Z1288⟩,⟨(R Z2214 u44 44),Z6484,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3257 127),(R Z7184 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4678 u107 107) u112 112),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),(R Z5792 u112 112),(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨(R u49 Z2524 49),(R Z6703 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3522,Z7396,Z3522,Z3522⟩⟩,⟨⟨(R u79 Z646 79),Z4873,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u100 Z1754 100),Z6016,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2767,Z6828,Z2767,Z2767⟩,⟨Z3758,Z7744,Z3758,Z3758⟩⟩,⟨⟨Z936,(R (R (R Z5045 u76 76) u107 107) u124 124),Z936,Z936⟩,⟨Z1955,(R Z6198 u82 82),Z1955,Z1955⟩,⟨(R Z3013 u124 124),(R (R Z7016 u40 40) u70 70),(R Z3013 u124 124),(R Z3013 u124 124)⟩,Z4038⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4413 u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u94 Z1321 94),(R Z5555 u112 112),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2343,Z6559,Z2343,Z2343⟩,⟨(R u127 Z3292 127),(R Z7226 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4724 u124 124),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u94 Z1536 94),(R Z5816 u124 124),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2542 49),(R Z6728 u70 70),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3591,(R Z7465 u85 85),Z3591,Z3591⟩⟩,⟨⟨(R u94 Z703 94),(R (R Z4917 u76 76) u112 112),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z6054 u70 70),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u127 Z2841 127),Z6878,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3816,(R Z7779 u40 40),Z3816,Z3816⟩⟩,⟨⟨(R u20 Z984 20),Z5107,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z2016,(R Z6232 u82 82),Z2016,Z2016⟩,⟨(R Z3092 u44 44),(R (R Z7046 u40 40) u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩,(R Z4080 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4146,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1174,Z5164,Z1174,Z1174⟩,⟨(R Z2105 u42 42),(R Z6286 u118 118),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3182,(R Z7105 u118 118),Z3182,Z3182⟩⟩,⟨⟨Z262,(R Z4530 u107 107),Z262,Z262⟩,⟨Z1392,Z5660,Z1392,Z1392⟩,⟨(R u106 Z2381 106),Z6599,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3397,(R (R (R Z7276 u40 40) u82 82) u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u106 Z503 106),(R Z4766 u124 124),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5890,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2622 113),(R Z6760 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3647,(R Z7617 u40 40),Z3647,Z3647⟩⟩,⟨⟨(R u79 Z749 79),(R Z4986 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1896,Z6108,Z1896,Z1896⟩,⟨(R Z2906 u118 118),(R (R Z6914 u70 70) u82 82),(R Z2906 u118 118),(R Z2906 u118 118)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4318,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1242,(R Z5429 u124 124),Z1242,Z1242⟩,⟨(R u108 (R u106 Z2175 106) 108),(R Z6424 u40 40),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u63 Z3237 63),(R Z7152 u40 40),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4606 u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u20 Z1409 20),(R (R Z5741 u107 107) u124 124),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6652 u40 40),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3463,Z7340,Z3463,Z3463⟩⟩,⟨⟨Z579,Z4838,Z579,Z579⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5990,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2706 49),(R Z6790 u85 85),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3706,(R Z7670 u40 40),Z3706,Z3706⟩⟩,⟨⟨(R u79 Z786 79),(R Z5024 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1931,Z6168,Z1931,Z1931⟩,⟨Z2965,(R Z6993 u70 70),Z2965,Z2965⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4366,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1296,(R (R Z5504 u112 112) u124 124),Z1296,Z1296⟩,⟨Z2313,Z6492,Z2313,Z2313⟩,⟨(R u127 Z3263 127),(R (R Z7189 u82 82) u85 85),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4690 u107 107),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1471 u30 30),(R Z5804 u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2528 113),Z6708,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3538,(R (R Z7416 u40 40) u85 85),Z3538,Z3538⟩⟩,⟨⟨(R u79 Z660 79),(R Z4893 u107 107),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1787 u36 36),(R Z6024 u118 118),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2779 u22 22),Z6845,(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3762,(R Z7748 u40 40),Z3762,Z3762⟩⟩,⟨⟨Z961,(R Z5050 u76 76),Z961,Z961⟩,⟨(R (R Z1974 u70 70) u118 118),(R (R Z6206 u40 40) u82 82),(R (R Z1974 u70 70) u118 118),(R (R Z1974 u70 70) u118 118)⟩,⟨(R u63 Z3024 63),(R (R Z7021 u40 40) u70 70),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4048⟩⟩,⟨⟨⟨(R u20 Z149 20),Z4420,(R u20 Z149 20),(R u20 Z149 20)⟩,⟨(R u94 Z1333 94),(R Z5564 u124 124),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2348,(R Z6564 u118 118),Z2348,Z2348⟩,⟨Z3318,(R Z7232 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z446 65),(R Z4736 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 (R u86 Z1540 86) 94),(R Z5832 u112 112),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u49 Z2546 49),Z6732,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3613,Z7568,Z3613,Z3613⟩⟩,⟨⟨(R u15 Z727 15),(R Z4955 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z6064 u70 70),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u127 Z2850 127),(R Z6883 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3827,(R (R Z7801 u40 40) u118 118),Z3827,Z3827⟩⟩,⟨⟨(R (R u20 Z991 20) u24 24),(R Z5113 u124 124),(R (R u20 Z991 20) u24 24),(R (R u20 Z991 20) u24 24)⟩,⟨Z2028,Z6244,Z2028,Z2028⟩,⟨(R Z3097 u44 44),(R (R Z7051 u82 82) u118 118),(R Z3097 u44 44),(R Z3097 u44 44)⟩,(R (R Z4098 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4160,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z5184,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R Z2135 u107 107),(R Z6304 u85 85),(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨Z3198,Z7115,Z3198,Z3198⟩⟩,⟨⟨(R Z271 u22 22),(R Z4538 u112 112),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1397,(R Z5702 u112 112),Z1397,Z1397⟩,⟨(R u106 Z2391 106),Z6619,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3418,(R Z7289 u82 82),Z3418,Z3418⟩⟩,⟨⟨Z512,Z4802,Z512,Z512⟩,⟨(R Z1629 u30 30),Z5922,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2634 113),(R Z6764 u85 85),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3668,(R Z7645 u40 40),Z3668,Z3668⟩⟩,⟨⟨(R u79 Z754 79),(R Z4991 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1905,Z6124,Z1905,Z1905⟩,⟨(R u49 Z2926 49),(R (R Z6925 u40 40) u70 70),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4328,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1260,(R Z5460 u112 112),Z1260,Z1260⟩,⟨(R u106 Z2179 106),Z6448,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u63 Z3244 63),(R Z7157 u40 40),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4618,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1413,Z5746,Z1413,Z1413⟩,⟨(R u49 Z2509 49),(R Z6668 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3488,(R Z7355 u40 40),Z3488,Z3488⟩⟩,⟨⟨(R Z590 u44 44),(R Z4853 u107 107),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R Z1733 u36 36) u42 42),Z5996,(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R u113 Z2738 113),(R Z6811 u40 40),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3733,Z7682,Z3733,Z3733⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5028 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1941,(R (R Z6176 u82 82) u85 85),Z1941,Z1941⟩,⟨Z2978,(R Z6998 u70 70),Z2978,Z2978⟩,Z3991⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4392,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1303,Z5510,Z1303,Z1303⟩,⟨Z2319,(R Z6541 u40 40),Z2319,Z2319⟩,⟨(R u63 Z3267 63),(R (R Z7199 u82 82) u85 85),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u88 Z398 88),(R Z4704 u124 124),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R u94 Z1527 94),Z5808,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u113 Z2532 113),(R (R Z6714 u70 70) u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3559,(R (R Z7427 u40 40) u85 85),Z3559,Z3559⟩⟩,⟨⟨Z678,(R (R Z4899 u112 112) u124 124),Z678,Z678⟩,⟨(R u100 Z1798 100),(R Z6031 u70 70),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u63 Z2814 63),Z6859,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3767,(R Z7753 u40 40),Z3767,Z3767⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z5054 u76 76) u124 124),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1989,(R Z6218 u82 82),Z1989,Z1989⟩,⟨(R u63 Z3036 63),(R (R Z7034 u70 70) u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩,(R Z4062 u76 76)⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4472,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1356,(R Z5581 u112 112),Z1356,Z1356⟩,⟨Z2356,Z6571,Z2356,Z2356⟩,⟨Z3324,(R Z7237 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4745 u76 76) u107 107),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u94 (R u86 Z1544 86) 94),(R (R Z5859 u107 107) u112 112),(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨(R u49 Z2550 49),Z6738,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3617,(R Z7576 u118 118),Z3617,Z3617⟩⟩,⟨⟨(R u15 Z732 15),(R Z4963 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z1863 100),(R Z6079 u70 70),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2860,(R Z6889 u70 70),Z2860,Z2860⟩,⟨Z3832,(R Z7815 u118 118),Z3832,Z3832⟩⟩,⟨⟨Z1037,Z5139,Z1037,Z1037⟩,⟨Z2060,Z6255,Z2060,Z2060⟩,⟨(R u63 Z3127 63),Z7058,(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4112 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4119 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1141,(R Z5146 u124 124),Z1141,Z1141⟩,⟨(R u100 Z2069 100),(R Z6268 u40 40),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u63 Z3140 63),(R Z7074 u85 85),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z206 1),Z4512,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1375,(R Z5586 u124 124),Z1375,Z1375⟩,⟨Z2364,Z6587,Z2364,Z2364⟩,⟨Z3372,(R (R Z7255 u82 82) u118 118),Z3372,Z3372⟩⟩,⟨⟨Z480,Z4754,Z480,Z480⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5867,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2594,(R Z6748 u82 82),Z2594,Z2594⟩,⟨Z3633,Z7593,Z3633,Z3633⟩⟩,⟨⟨(R u79 Z742 79),(R Z4970 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1874,(R (R Z6094 u70 70) u118 118),Z1874,Z1874⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6899 u70 70) u118 118),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3858,(R (R Z7828 u40 40) u118 118),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4176 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5189 u112 112),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u106 Z2167 106),(R Z6336 u85 85),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u94 Z3216 94),Z7131,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4548 u124 124),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u20 Z1402 20),(R Z5723 u124 124),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6639 u40 40),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3451,(R Z7299 u85 85),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z525 15),Z4810,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R Z5962 u82 82),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u20 Z2656 20),(R Z6777 u118 118),(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3683,Z7651,Z3683,Z3683⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5006 u76 76) u107 107),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1919,(R Z6143 u40 40),Z1919,Z1919⟩,⟨(R u113 Z2940 113),(R Z6972 u70 70),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3902⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4350,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1285,(R Z5479 u124 124),Z1285,Z1285⟩,⟨Z2204,(R Z6468 u40 40),Z2204,Z2204⟩,⟨(R u127 Z3253 127),(R Z7176 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z353,(R Z4644 u124 124),Z353,Z353⟩,⟨(R (R Z1443 u76 76) u124 124),Z5751,(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨(R u49 Z2517 49),(R Z6696 u118 118),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3498,(R (R Z7381 u40 40) u118 118),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z631 15),Z4868,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u100 Z1750 100),Z6007,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2761,Z6825,Z2761,Z2761⟩,⟨Z3745,(R Z7687 u118 118),Z3745,Z3745⟩⟩,⟨⟨(R Z889 u22 22),(R (R Z5042 u76 76) u107 107),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R Z1948 u40 40),(R Z6194 u82 82),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u106 Z3008 106),(R Z7013 u70 70),(R u106 Z3008 106),(R u106 Z3008 106)⟩,(R Z4028 u107 107)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4408 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1317,(R Z5538 u112 112),Z1317,Z1317⟩,⟨Z2338,Z6555,Z2338,Z2338⟩,⟨(R u63 Z3272 63),(R Z7223 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4716 u112 112) u124 124),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u94 Z1533 94),(R Z5813 u112 112),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u113 Z2537 113),(R Z6723 u70 70),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3578,(R Z7450 u85 85),Z3578,Z3578⟩⟩,⟨⟨Z693,(R Z4912 u76 76),Z693,Z693⟩,⟨(R u100 Z1850 100),(R Z6038 u70 70),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u127 Z2834 127),(R Z6866 u40 40),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3810,(R Z7768 u118 118),Z3810,Z3810⟩⟩,⟨⟨(R u20 Z978 20),(R Z5096 u107 107),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2006,(R (R Z6228 u82 82) u118 118),Z2006,Z2006⟩,⟨Z3073,(R Z7040 u82 82),Z3073,Z3073⟩,(R Z4077 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4136,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 Z1161 88),(R Z5161 u112 112),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2095,Z6280,Z2095,Z2095⟩,⟨(R u127 Z3166 127),Z7097,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4520,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1388,(R Z5621 u112 112),Z1388,Z1388⟩,⟨(R Z2374 u42 42),(R Z6594 u118 118),(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨Z3392,(R (R Z7272 u40 40) u82 82),Z3392,Z3392⟩⟩,⟨⟨(R Z484 u42 42),(R Z4762 u107 107),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5872 u124 124),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2598 49),(R Z6754 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3641,(R Z7614 u40 40),Z3641,Z3641⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4977 u76 76) u124 124),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1891,(R Z6099 u70 70),Z1891,Z1891⟩,⟨(R u88 Z2903 88),(R (R Z6909 u70 70) u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3864,(R (R Z7832 u40 40) u118 118),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4314,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1236,Z5418,Z1236,Z1236⟩,⟨(R u106 Z2172 106),Z6410,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3232 63),(R Z7138 u40 40),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z315 15),Z4590,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1406,(R Z5730 u124 124),Z1406,Z1406⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6647 u40 40) u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3456,(R Z7330 u118 118),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z555 79),(R Z4822 u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5972 u85 85),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u100 Z2685 100),(R Z6785 u85 85),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3697,(R Z7665 u118 118),Z3697,Z3697⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5010 u76 76) u124 124),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1924,Z6158,Z1924,Z1924⟩,⟨(R u113 Z2956 113),(R Z6979 u70 70),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z3950 u107 107)⟩⟩,⟨⟨⟨Z88,Z4360,Z88,Z88⟩,⟨Z1290,(R (R Z5495 u107 107) u112 112),Z1290,Z1290⟩,⟨Z2300,(R Z6488 u118 118),Z2300,Z2300⟩,⟨(R u127 Z3258 127),(R Z7185 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4680 u107 107) u112 112),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1447,(R Z5794 u124 124),Z1447,Z1447⟩,⟨(R u113 Z2525 113),(R Z6704 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3524,(R Z7397 u118 118),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z648 79),(R Z4874 u124 124),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1783,Z6018,Z1783,Z1783⟩,⟨(R Z2776 u22 22),Z6840,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3759,Z7745,Z3759,Z3759⟩⟩,⟨⟨Z937,(R (R Z5046 u76 76) u107 107),Z937,Z937⟩,⟨(R Z1971 u118 118),(R Z6200 u82 82),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z3018,(R (R Z7018 u40 40) u70 70),Z3018,Z3018⟩,(R Z4042 u124 124)⟩⟩,⟨⟨⟨Z141,(R Z4414 u124 124),Z141,Z141⟩,⟨Z1324,(R Z5557 u124 124),Z1324,Z1324⟩,⟨Z2344,Z6560,Z2344,Z2344⟩,⟨(R u127 Z3294 127),(R Z7228 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4728,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u94 (R u86 Z1537 86) 94),(R (R Z5824 u107 107) u112 112),(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨(R u49 Z2543 49),(R (R Z6729 u70 70) u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3593,(R Z7467 u85 85),Z3593,Z3593⟩⟩,⟨⟨(R u94 Z709 94),(R Z4918 u76 76),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u108 (R u100 Z1855 100) 108),(R Z6056 u70 70),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R u127 Z2846 127),(R Z6879 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3817,(R Z7781 u40 40),Z3817,Z3817⟩⟩,⟨⟨(R u20 Z985 20),Z5110,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z2024,(R Z6234 u85 85),Z2024,Z2024⟩,⟨(R Z3094 u44 44),(R Z7047 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩,(R Z4086 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4148,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1181 u85 85),(R Z5166 u107 107),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R Z2107 u42 42),(R Z6288 u118 118),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3188,Z7108,Z3188,Z3188⟩⟩,⟨⟨(R Z268 u22 22),(R Z4532 u107 107),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1393,(R Z5661 u124 124),Z1393,Z1393⟩,⟨Z2382,Z6600,Z2382,Z2382⟩,⟨Z3399,(R (R Z7277 u40 40) u82 82),Z3399,Z3399⟩⟩,⟨⟨(R u106 Z504 106),Z4767,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1606,Z5891,Z1606,Z1606⟩,⟨(R u113 Z2624 113),(R Z6761 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3649,Z7631,Z3649,Z3649⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4987 u76 76) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1899,(R Z6112 u85 85),Z1899,Z1899⟩,⟨Z2912,(R (R (R Z6915 u70 70) u82 82) u118 118),Z2912,Z2912⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4322,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1251,Z5430,Z1251,Z1251⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6438,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u63 Z3238 63),(R Z7154 u40 40),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4608 u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1410,(R Z5742 u107 107),Z1410,Z1410⟩,⟨(R Z2477 u44 44),Z6663,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3464,(R Z7341 u118 118),Z3464,Z3464⟩⟩,⟨⟨Z586,Z4840,Z586,Z586⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5991,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2707 49),(R Z6792 u85 85),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3716,(R (R Z7671 u40 40) u118 118),Z3716,Z3716⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z5025 u76 76) u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1932,(R Z6170 u82 82),Z1932,Z1932⟩,⟨Z2966,(R (R Z6994 u40 40) u70 70),Z2966,Z2966⟩,Z3978⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4368,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1297,(R Z5506 u124 124),Z1297,Z1297⟩,⟨Z2314,Z6536,Z2314,Z2314⟩,⟨Z3264,(R (R Z7190 u82 82) u85 85),Z3264,Z3264⟩⟩,⟨⟨(R u88 Z385 88),(R Z4692 u107 107),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u94 Z1479 94),(R (R Z5805 u107 107) u124 124),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2529 113),(R Z6711 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3542,(R Z7422 u85 85),Z3542,Z3542⟩⟩,⟨⟨Z669,(R Z4894 u112 112),Z669,Z669⟩,⟨(R Z1788 u36 36),Z6027,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2806,(R Z6846 u118 118),Z2806,Z2806⟩,⟨Z3763,(R Z7750 u40 40),Z3763,Z3763⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z5051 u76 76) u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1975 u70 70) u118 118),(R (R Z6208 u40 40) u82 82),(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R u63 Z3025 63),(R Z7024 u70 70),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4050 u76 76)⟩⟩,⟨⟨⟨(R u20 Z153 20),Z4436,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨(R Z1338 u82 82),(R (R Z5575 u107 107) u124 124),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2350,Z6566,Z2350,Z2350⟩,⟨Z3319,(R Z7234 u82 82),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z447 65),(R Z4737 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 (R u86 Z1541 86) 94),(R Z5834 u112 112),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u49 Z2547 49),(R Z6733 u85 85),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3614,(R Z7571 u40 40),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z728 15),(R Z4958 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R (R Z6075 u40 40) u70 70),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u127 Z2852 127),(R (R Z6884 u70 70) u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3829,(R Z7802 u40 40),Z3829,Z3829⟩⟩,⟨⟨(R (R u20 Z992 20) u24 24),Z5114,(R (R u20 Z992 20) u24 24),(R (R u20 Z992 20) u24 24)⟩,⟨Z2029,Z6246,Z2029,Z2029⟩,⟨Z3124,(R Z7052 u82 82),Z3124,Z3124⟩,(R (R Z4100 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4166 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1217 88),(R Z5185 u124 124),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u108 (R u106 Z2163 106) 108),(R Z6310 u85 85),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R Z3199 u30 30),(R Z7116 u118 118),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4540 u112 112),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1398,Z5717,Z1398,Z1398⟩,⟨(R u106 Z2392 106),Z6620,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨Z3420,(R (R Z7290 u82 82) u118 118),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z513 15),Z4804,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5926 u40 40),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2635 113),Z6767,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3670,Z7646,Z3670,Z3670⟩⟩,⟨⟨(R u79 Z757 79),(R Z4993 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1906,Z6130,Z1906,Z1906⟩,⟨(R u49 Z2927 49),(R Z6929 u70 70),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4334,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1264,Z5461,Z1264,Z1264⟩,⟨(R u106 Z2180 106),Z6454,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u63 Z3247 63),Z7171,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4628 u107 107),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u20 Z1414 20),(R Z5747 u112 112),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u49 Z2510 49),Z6672,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3491,Z7358,Z3491,Z3491⟩⟩,⟨⟨(R Z591 u44 44),(R Z4855 u112 112),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1735 u36 36),Z5998,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2743 113),(R Z6816 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3735,(R Z7683 u118 118),Z3735,Z3735⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5030 u76 76) u107 107),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1942,(R Z6182 u82 82),Z1942,Z1942⟩,⟨(R Z2986 u42 42),(R (R Z6999 u70 70) u118 118),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3996⟩⟩,⟨⟨⟨Z113,(R Z4400 u107 107),Z113,Z113⟩,⟨Z1304,(R Z5519 u124 124),Z1304,Z1304⟩,⟨Z2326,(R Z6543 u40 40),Z2326,Z2326⟩,⟨(R u63 Z3268 63),(R (R Z7201 u82 82) u85 85),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u88 Z399 88),Z4708,(R u88 Z399 88),(R u88 Z399 88)⟩,⟨(R u94 (R u86 Z1528 86) 94),(R Z5809 u124 124),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u113 Z2533 113),(R Z6715 u70 70),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3560,(R Z7431 u85 85),Z3560,Z3560⟩⟩,⟨⟨Z682,(R Z4900 u112 112),Z682,Z682⟩,⟨(R Z1817 u107 107),(R Z6032 u70 70),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u63 Z2815 63),Z6860,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3771,Z7763,Z3771,Z3771⟩⟩,⟨⟨Z969,(R Z5055 u76 76),Z969,Z969⟩,⟨Z1990,(R Z6220 u82 82),Z1990,Z1990⟩,⟨(R u63 Z3037 63),(R Z7035 u70 70),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4063 u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4496,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1364,(R (R Z5582 u112 112) u124 124),Z1364,Z1364⟩,⟨Z2357,Z6572,Z2357,Z2357⟩,⟨Z3325,(R Z7249 u82 82),Z3325,Z3325⟩⟩,⟨⟨Z459,(R (R Z4747 u76 76) u112 112),Z459,Z459⟩,⟨(R u94 Z1545 94),(R Z5861 u107 107),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u49 Z2551 49),(R Z6741 u40 40),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3618,Z7588,Z3618,Z3618⟩⟩,⟨⟨(R u15 Z733 15),(R (R Z4964 u76 76) u124 124),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z6087 u70 70),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2870,(R Z6891 u70 70),Z2870,Z2870⟩,⟨Z3842,(R Z7817 u118 118),Z3842,Z3842⟩⟩,⟨⟨Z1038,(R Z5142 u107 107),Z1038,Z1038⟩,⟨(R u100 Z2062 100),Z6256,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u63 Z3128 63),Z7065,(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R (R Z4114 u76 76) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4120 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1142,Z5147,Z1142,Z1142⟩,⟨(R u100 Z2075 100),Z6270,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u127 Z3153 127),(R (R Z7075 u40 40) u85 85),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z207 1),Z4517,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1376,Z5589,Z1376,Z1376⟩,⟨Z2368,Z6588,Z2368,Z2368⟩,⟨Z3375,(R Z7256 u82 82),Z3375,Z3375⟩⟩,⟨⟨(R Z481 u42 42),Z4756,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5868 u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2595 49),(R (R Z6749 u82 82) u85 85),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3635,Z7594,Z3635,Z3635⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4973 u76 76) u107 107),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1879,(R (R Z6095 u70 70) u118 118),Z1879,Z1879⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6901 u70 70) u82 82),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3860,(R Z7829 u40 40),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4184 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1228 88),(R Z5190 u124 124),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u106 Z2168 106),(R Z6338 u85 85),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u94 Z3219 94),Z7134,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u15 Z308 15),Z4550,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u20 Z1403 20),Z5724,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6640 u40 40),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3452,(R (R Z7300 u40 40) u85 85),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z530 15),(R Z4811 u124 124),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1659,(R Z5964 u82 82),Z1659,Z1659⟩,⟨(R u20 Z2665 20),Z6778,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3684,(R Z7653 u40 40),Z3684,Z3684⟩⟩,⟨⟨(R u15 Z763 15),(R Z5007 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1920,(R Z6144 u40 40),Z1920,Z1920⟩,⟨(R u113 Z2943 113),(R Z6974 u70 70),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3918⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4354 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1286,Z5480,Z1286,Z1286⟩,⟨(R Z2210 u44 44),Z6472,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3254 127),(R Z7178 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z354,Z4648,Z354,Z354⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R Z5752 u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨(R u49 Z2518 49),Z6700,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3510,Z7392,Z3510,Z3510⟩⟩,⟨⟨(R u15 Z632 15),(R Z4870 u107 107),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u106 (R u100 Z1752 100) 106),Z6008,(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,⟨Z2764,Z6826,Z2764,Z2764⟩,⟨Z3746,Z7733,Z3746,Z3746⟩⟩,⟨⟨Z917,(R (R (R Z5043 u76 76) u107 107) u112 112),Z917,Z917⟩,⟨Z1951,(R Z6195 u82 82),Z1951,Z1951⟩,⟨(R u106 Z3010 106),(R (R Z7014 u70 70) u118 118),(R u106 Z3010 106),(R u106 Z3010 106)⟩,(R Z4034 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4409,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1318,(R Z5540 u124 124),Z1318,Z1318⟩,⟨Z2341,Z6556,Z2341,Z2341⟩,⟨(R u63 Z3273 63),(R Z7224 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4718 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 (R u86 Z1534 86) 94),(R Z5814 u124 124),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u113 Z2538 113),(R (R Z6724 u40 40) u70 70),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3579,(R (R Z7461 u40 40) u85 85),Z3579,Z3579⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z4915 u76 76) u107 107),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u100 Z1851 100),(R Z6040 u70 70),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u127 Z2837 127),(R (R Z6867 u40 40) u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3813,(R Z7769 u40 40),Z3813,Z3813⟩⟩,⟨⟨(R u20 Z979 20),(R Z5100 u124 124),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2007,(R Z6230 u82 82),Z2007,Z2007⟩,⟨Z3082,(R Z7041 u82 82),Z3082,Z3082⟩,(R Z4078 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4140,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 Z1162 88),Z5162,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2096,Z6282,Z2096,Z2096⟩,⟨Z3175,(R Z7100 u40 40),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z238 65),Z4522,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1389,Z5654,Z1389,Z1389⟩,⟨(R u106 Z2379 106),(R Z6595 u118 118),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3394,(R (R Z7274 u40 40) u82 82),Z3394,Z3394⟩⟩,⟨⟨(R Z485 u42 42),Z4763,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5879 u70 70),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2610 49),(R Z6756 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3642,(R Z7615 u40 40),Z3642,Z3642⟩⟩,⟨⟨(R u79 Z747 79),(R Z4978 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1893,(R Z6104 u82 82),Z1893,Z1893⟩,⟨(R u88 Z2904 88),(R (R (R Z6910 u40 40) u70 70) u82 82),(R u88 Z2904 88),(R u88 Z2904 88)⟩,⟨Z3866,(R Z7849 u118 118),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4315,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1239,Z5419,Z1239,Z1239⟩,⟨(R u108 (R u106 Z2173 106) 108),Z6412,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u63 Z3233 63),(R Z7145 u40 40),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z317 15),Z4592,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1407,(R Z5738 u107 107),Z1407,Z1407⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6648 u40 40) u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3458,Z7333,Z3458,Z3458⟩⟩,⟨⟨Z567,Z4823,Z567,Z567⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5978,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2695 u84 84) u124 124),(R (R Z6786 u40 40) u85 85),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3701,(R Z7667 u40 40),Z3701,Z3701⟩⟩,⟨⟨(R u15 Z767 15),(R Z5011 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1929,Z6160,Z1929,Z1929⟩,⟨(R u113 Z2958 113),(R (R Z6980 u70 70) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3954⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4362 u124 124),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1291,(R Z5501 u124 124),Z1291,Z1291⟩,⟨Z2302,Z6489,Z2302,Z2302⟩,⟨(R u127 Z3260 127),(R (R Z7186 u82 82) u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4684 u107 107),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1464,Z5795,Z1464,Z1464⟩,⟨(R u113 Z2526 113),Z6706,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3525,(R Z7413 u85 85),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z657 79),Z4875,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1785,Z6020,Z1785,Z1785⟩,⟨(R Z2777 u22 22),(R Z6841 u40 40),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3760,(R Z7746 u118 118),Z3760,Z3760⟩⟩,⟨⟨Z943,(R (R Z5047 u76 76) u112 112),Z943,Z943⟩,⟨(R Z1972 u70 70),(R Z6202 u82 82),(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨(R u63 Z3019 63),(R (R Z7019 u40 40) u70 70),(R u63 Z3019 63),(R u63 Z3019 63)⟩,(R Z4044 u124 124)⟩⟩,⟨⟨⟨Z146,(R Z4415 u124 124),Z146,Z146⟩,⟨(R u94 Z1326 94),Z5558,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2345,(R Z6562 u118 118),Z2345,Z2345⟩,⟨(R (R Z3316 u112 112) u124 124),(R Z7229 u82 82),(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4732 u124 124),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 Z1538 94),(R Z5827 u107 107),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u49 Z2544 49),(R Z6730 u70 70),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3595,(R (R Z7471 u40 40) u85 85),Z3595,Z3595⟩⟩,⟨⟨(R Z719 u70 70),(R (R Z4919 u76 76) u124 124),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u100 Z1856 100),(R Z6062 u70 70),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u127 Z2847 127),(R Z6881 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3823,(R Z7799 u40 40),Z3823,Z3823⟩⟩,⟨⟨(R u20 Z986 20),(R Z5111 u112 112),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2025,(R Z6236 u85 85),Z2025,Z2025⟩,⟨(R Z3095 u44 44),(R Z7049 u82 82),(R Z3095 u44 44),(R Z3095 u44 44)⟩,(R Z4088 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4154,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z5179 u107 107) u112 112),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R Z2108 u42 42),Z6290,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3189,Z7109,Z3189,Z3189⟩⟩,⟨⟨Z269,Z4534,Z269,Z269⟩,⟨Z1394,Z5662,Z1394,Z1394⟩,⟨Z2383,(R Z6604 u40 40),Z2383,Z2383⟩,⟨Z3412,(R Z7287 u82 82),Z3412,Z3412⟩⟩,⟨⟨(R u106 Z505 106),Z4799,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R (R Z1627 u24 24) u30 30),Z5906,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2632 113),(R (R Z6762 u82 82) u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3661,(R Z7632 u118 118),Z3661,Z3661⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4989 u76 76) u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1900,Z6120,Z1900,Z1900⟩,⟨(R u49 Z2920 49),(R Z6919 u70 70),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4324,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1254,Z5445,Z1254,Z1254⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6440,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u63 Z3241 63),(R Z7155 u40 40),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4610,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u20 Z1411 20),(R Z5743 u112 112),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R Z2478 u40 40),Z6664,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3465,Z7342,Z3465,Z3465⟩⟩,⟨⟨(R Z588 u44 44),Z4850,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5992,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2712 49),Z6806,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3719,(R Z7672 u40 40),Z3719,Z3719⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z5026 u76 76),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1933,(R Z6172 u82 82),Z1933,Z1933⟩,⟨Z2972,(R Z6995 u70 70),Z2972,Z2972⟩,Z3980⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4376,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1298,(R Z5508 u124 124),Z1298,Z1298⟩,⟨Z2316,Z6537,Z2316,Z2316⟩,⟨(R u63 Z3265 63),(R (R Z7194 u82 82) u85 85),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u88 Z389 88),(R Z4695 u112 112),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R u94 Z1480 94),(R Z5806 u107 107),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2530 113),(R Z6712 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3543,(R Z7424 u85 85),Z3543,Z3543⟩⟩,⟨⟨Z671,Z4897,Z671,Z671⟩,⟨(R Z1789 u36 36),Z6028,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z2808 63),Z6847,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3764,(R Z7751 u40 40),Z3764,Z3764⟩⟩,⟨⟨(R Z965 u84 84),(R (R (R Z5052 u76 76) u112 112) u124 124),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R (R Z1976 u70 70) u118 118),(R Z6210 u82 82),(R (R Z1976 u70 70) u118 118),(R (R Z1976 u70 70) u118 118)⟩,⟨(R u63 Z3030 63),(R Z7031 u70 70),(R u63 Z3030 63),(R u63 Z3030 63)⟩,(R Z4052 u76 76)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4448 u107 107),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1341,(R Z5577 u112 112),Z1341,Z1341⟩,⟨Z2351,Z6567,Z2351,Z2351⟩,⟨Z3320,(R Z7235 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z449 65),(R Z4739 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u94 Z1542 94),(R (R Z5853 u107 107) u112 112),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2548 49),Z6735,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3615,Z7574,Z3615,Z3615⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4960 u76 76) u107 107),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u108 (R u100 Z1861 100) 108),(R (R Z6076 u40 40) u70 70),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨Z2855,(R Z6885 u70 70),Z2855,Z2855⟩,⟨Z3830,Z7812,Z3830,Z3830⟩⟩,⟨⟨(R (R u20 Z995 20) u24 24),Z5135,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨(R u100 Z2057 100),Z6248,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u63 Z3125 63),(R Z7053 u85 85),(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R Z4104 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4168 u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1218 88),Z5186,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z6314 u85 85),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R Z3200 u30 30),Z7117,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R Z273 u22 22),Z4542,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R u20 Z1399 20),Z5720,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u106 Z2393 106),Z6628,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3432,(R Z7291 u82 82),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z517 15),Z4805,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u94 (R u88 Z1643 88) 94),Z5942,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u113 Z2636 113),(R Z6772 u40 40),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3672,Z7648,Z3672,Z3672⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z5000 u76 76) u124 124),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1911,Z6132,Z1911,Z1911⟩,⟨(R u49 Z2929 49),(R Z6931 u70 70),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4336,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1265,(R Z5462 u124 124),Z1265,Z1265⟩,⟨(R u106 Z2182 106),Z6456,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3249 127),(R Z7172 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4634 u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1421,(R (R Z5748 u112 112) u124 124),Z1421,Z1421⟩,⟨(R u49 Z2514 49),Z6691,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3493,Z7359,Z3493,Z3493⟩⟩,⟨⟨Z618,Z4856,Z618,Z618⟩,⟨(R (R Z1736 u36 36) u42 42),Z6000,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R (R Z2750 u85 85) u118 118),Z6817,(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3737,Z7684,Z3737,Z3737⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5032 u76 76) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1943,(R Z6184 u82 82),Z1943,Z1943⟩,⟨(R Z2989 u42 42),(R Z7000 u70 70),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z4006⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4404,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1308,Z5529,Z1308,Z1308⟩,⟨Z2329,(R Z6544 u40 40),Z2329,Z2329⟩,⟨(R u63 Z3269 63),(R Z7215 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z401 u70 70),(R Z4710 u112 112),(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R u94 Z1530 94),Z5810,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2534 113),(R Z6718 u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3566,(R (R Z7432 u85 85) u118 118),Z3566,Z3566⟩⟩,⟨⟨Z684,(R Z4906 u76 76),Z684,Z684⟩,⟨(R u100 Z1845 100),(R (R Z6034 u70 70) u82 82),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u63 Z2820 63),(R Z6861 u118 118),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3773,(R Z7764 u118 118),Z3773,Z3773⟩⟩,⟨⟨(R u20 Z972 20),(R (R Z5056 u76 76) u124 124),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1993,(R Z6222 u82 82),Z1993,Z1993⟩,⟨(R u127 Z3057 127),(R (R Z7036 u70 70) u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4064 u76 76)⟩⟩,⟨⟨⟨Z194,(R Z4500 u112 112),Z194,Z194⟩,⟨Z1366,(R Z5583 u112 112),Z1366,Z1366⟩,⟨Z2358,(R Z6576 u40 40),Z2358,Z2358⟩,⟨Z3326,(R (R Z7250 u40 40) u82 82),Z3326,Z3326⟩⟩,⟨⟨Z460,(R (R Z4749 u76 76) u124 124),Z460,Z460⟩,⟨(R u94 (R u86 Z1546 86) 94),(R Z5863 u112 112),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u113 Z2569 113),Z6745,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3619,Z7589,Z3619,Z3619⟩⟩,⟨⟨(R u15 Z735 15),(R Z4965 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u100 Z1867 100),(R Z6088 u70 70),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R Z2880 u40 40),(R Z6893 u70 70),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3847,(R Z7819 u40 40),Z3847,Z3847⟩⟩,⟨⟨(R Z1046 u22 22),Z5143,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u100 Z2063 100),Z6260,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u63 Z3136 63),(R Z7066 u118 118),(R u63 Z3136 63),(R u63 Z3136 63)⟩,(R (R Z4116 u76 76) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4130,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1153 u24 24),(R Z5159 u107 107),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2080 u112 112),Z6272,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u127 Z3162 127),(R Z7081 u85 85),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z212 1),Z4518,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1381,(R Z5606 u124 124),Z1381,Z1381⟩,⟨(R Z2369 u42 42),Z6591,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3378,(R (R Z7258 u40 40) u82 82),Z3378,Z3378⟩⟩,⟨⟨(R Z482 u42 42),Z4757,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5870 u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2596 49),(R Z6751 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3637,(R Z7595 u118 118),Z3637,Z3637⟩⟩,⟨⟨(R u79 Z744 79),(R Z4974 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1885,(R (R Z6096 u70 70) u118 118),Z1885,Z1885⟩,⟨(R u88 Z2892 88),(R (R Z6905 u70 70) u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3861,(R (R Z7830 u40 40) u118 118),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4186,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5191,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u106 Z2170 106),(R Z6340 u85 85),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u94 Z3222 94),(R Z7135 u118 118),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u15 Z309 15),Z4551,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1404,(R Z5728 u112 112),Z1404,Z1404⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6644 u40 40),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3454,(R Z7304 u85 85),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z531 15),Z4812,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5968,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2668 u36 36),(R Z6781 u85 85),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3686,Z7659,Z3686,Z3686⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z5008 u76 76) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1922,Z6148,Z1922,Z1922⟩,⟨(R u113 Z2947 113),(R (R Z6975 u40 40) u70 70),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3922⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4356 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1287,(R Z5484 u112 112),Z1287,Z1287⟩,⟨(R Z2212 u44 44),Z6482,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3255 127),(R (R Z7181 u40 40) u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z364,(R Z4676 u107 107),Z364,Z364⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),Z5791,(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R u49 Z2520 49),(R Z6702 u118 118),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3517,(R Z7395 u118 118),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z634 15),(R Z4872 u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u106 (R u100 Z1753 100) 106),Z6014,(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,⟨Z2765,(R Z6827 u118 118),Z2765,Z2765⟩,⟨Z3756,(R Z7741 u40 40),Z3756,Z3756⟩⟩,⟨⟨(R u20 Z922 20),(R (R Z5044 u76 76) u107 107),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1952,(R Z6196 u82 82),Z1952,Z1952⟩,⟨(R u106 Z3011 106),(R Z7015 u70 70),(R u106 Z3011 106),(R u106 Z3011 106)⟩,(R Z4036 u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4411,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u94 Z1320 94),Z5554,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2342,Z6558,Z2342,Z2342⟩,⟨(R u63 Z3274 63),(R (R Z7225 u82 82) u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4720 u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 (R u86 Z1535 86) 94),Z5815,(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u113 Z2540 113),(R Z6727 u70 70),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3589,(R Z7462 u85 85),Z3589,Z3589⟩⟩,⟨⟨(R Z695 u30 30),(R Z4916 u76 76),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z6050 u70 70),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u127 Z2840 127),(R Z6868 u40 40),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3814,Z7772,Z3814,Z3814⟩⟩,⟨⟨(R u20 Z980 20),Z5106,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2013,(R Z6231 u82 82),Z2013,Z2013⟩,⟨Z3086,(R Z7043 u82 82),Z3086,Z3086⟩,(R Z4079 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4144,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u88 Z1165 88),(R Z5163 u124 124),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2104 u42 42),Z6284,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3177,Z7104,Z3177,Z3177⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z4524,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1390,(R Z5659 u112 112),Z1390,Z1390⟩,⟨(R u106 Z2380 106),(R Z6596 u118 118),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3395,(R (R Z7275 u40 40) u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u106 Z492 106),(R Z4764 u112 112),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5882,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2621 113),(R (R Z6757 u40 40) u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3644,(R (R Z7616 u40 40) u118 118),Z3644,Z3644⟩⟩,⟨⟨(R u79 Z748 79),(R Z4980 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1894,Z6106,Z1894,Z1894⟩,⟨(R u88 Z2905 88),(R (R Z6913 u70 70) u82 82),(R u88 Z2905 88),(R u88 Z2905 88)⟩,⟨Z3873,(R Z7852 u118 118),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4316,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1241,(R Z5427 u112 112),Z1241,Z1241⟩,⟨(R u108 (R u106 Z2174 106) 108),Z6416,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u63 Z3234 63),(R Z7150 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4600 u107 107),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u20 Z1408 20),(R (R Z5739 u107 107) u112 112),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6651 u40 40),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3460,(R Z7336 u40 40),Z3460,Z3460⟩⟩,⟨⟨Z576,(R Z4824 u124 124),Z576,Z576⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5982,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2700,(R Z6789 u85 85),Z2700,Z2700⟩,⟨Z3703,(R Z7669 u40 40),Z3703,Z3703⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z5023 u76 76) u107 107),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1930,(R Z6164 u118 118),Z1930,Z1930⟩,⟨Z2961,(R Z6981 u70 70),Z2961,Z2961⟩,(R Z3958 u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4364 u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1292,(R Z5503 u112 112),Z1292,Z1292⟩,⟨Z2303,Z6491,Z2303,Z2303⟩,⟨(R u127 Z3261 127),(R Z7187 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4688 u107 107) u124 124),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1470 u30 30),(R (R Z5803 u107 107) u112 112),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2527 113),Z6707,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3536,(R Z7415 u85 85),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4890 u107 107) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1786 u36 36),(R Z6022 u118 118),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2778 u22 22),Z6844,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3761,Z7747,Z3761,Z3761⟩⟩,⟨⟨Z960,(R (R Z5049 u76 76) u124 124),Z960,Z960⟩,⟨(R (R Z1973 u70 70) u118 118),(R Z6204 u82 82),(R (R Z1973 u70 70) u118 118),(R (R Z1973 u70 70) u118 118)⟩,⟨(R u63 Z3023 63),(R (R (R Z7020 u40 40) u70 70) u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z4046⟩⟩,⟨⟨⟨(R u20 Z147 20),(R Z4416 u124 124),(R u20 Z147 20),(R u20 Z147 20)⟩,⟨(R u94 Z1327 94),(R Z5562 u112 112),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2347,(R Z6563 u118 118),Z2347,Z2347⟩,⟨Z3317,(R (R Z7231 u40 40) u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z440 65),(R Z4733 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 Z1539 94),(R Z5828 u112 112),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u49 Z2545 49),(R Z6731 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3596,(R (R Z7473 u40 40) u85 85),Z3596,Z3596⟩⟩,⟨⟨(R u15 Z726 15),(R Z4920 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u100 Z1857 100),(R Z6063 u70 70),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u127 Z2849 127),Z6882,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3826,(R Z7800 u40 40),Z3826,Z3826⟩⟩,⟨⟨(R u20 Z990 20),Z5112,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2027,Z6242,Z2027,Z2027⟩,⟨(R Z3096 u44 44),(R Z7050 u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩,(R Z4092 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4158,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z5183 u112 112),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u106 Z2116 106),Z6292,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3194,(R Z7111 u40 40),Z3194,Z3194⟩⟩,⟨⟨(R Z270 u22 22),Z4536,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1395,(R Z5676 u112 112),Z1395,Z1395⟩,⟨Z2384,Z6608,Z2384,Z2384⟩,⟨Z3417,(R (R Z7288 u82 82) u118 118),Z3417,Z3417⟩⟩,⟨⟨(R Z506 u76 76),Z4801,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R (R Z1628 u24 24) u30 30),Z5918,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u113 Z2633 113),(R Z6763 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3666,Z7644,Z3666,Z3666⟩⟩,⟨⟨(R u79 Z753 79),(R Z4990 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1901,Z6121,Z1901,Z1901⟩,⟨(R u49 Z2921 49),(R Z6920 u70 70),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4326,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1259,Z5456,Z1259,Z1259⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z6444 u118 118),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u63 Z3243 63),(R (R Z7156 u40 40) u118 118),(R u63 Z3243 63),(R u63 Z3243 63)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4616 u124 124),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u20 Z1412 20),(R Z5745 u124 124),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6667 u118 118),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3467,Z7354,Z3467,Z3467⟩⟩,⟨⟨(R Z589 u44 44),Z4851,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1712,Z5994,Z1712,Z1712⟩,⟨(R u49 Z2719 49),Z6808,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3722,Z7677,Z3722,Z3722⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5027 u76 76) u124 124),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1934,(R (R Z6174 u82 82) u85 85),Z1934,Z1934⟩,⟨Z2976,(R Z6997 u70 70),Z2976,Z2976⟩,Z3990⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4380,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1302,Z5509,Z1302,Z1302⟩,⟨Z2318,Z6540,Z2318,Z2318⟩,⟨(R u63 Z3266 63),(R (R (R Z7195 u40 40) u82 82) u85 85),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4696 u112 112),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R Z1499 u85 85),(R Z5807 u112 112),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u113 Z2531 113),(R Z6713 u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3553,(R Z7426 u85 85),Z3553,Z3553⟩⟩,⟨⟨Z676,(R Z4898 u112 112),Z676,Z676⟩,⟨(R u100 Z1797 100),(R Z6030 u70 70),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u63 Z2811 63),(R Z6849 u40 40),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3765,(R (R Z7752 u40 40) u118 118),Z3765,Z3765⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z5053 u76 76) u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1977,(R Z6212 u82 82),Z1977,Z1977⟩,⟨(R u63 Z3035 63),(R (R Z7032 u70 70) u118 118),(R u63 Z3035 63),(R u63 Z3035 63)⟩,(R Z4061 u76 76)⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4470,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1343,(R Z5579 u124 124),Z1343,Z1343⟩,⟨Z2352,Z6568,Z2352,Z2352⟩,⟨Z3321,(R (R Z7236 u82 82) u118 118),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z450 65),(R Z4740 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u94 (R u86 Z1543 86) 94),(R (R Z5857 u107 107) u112 112),(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨(R u49 Z2549 49),Z6736,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3616,Z7575,Z3616,Z3616⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4962 u76 76) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z6078 u70 70),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨Z2859,(R Z6888 u70 70),Z2859,Z2859⟩,⟨Z3831,(R Z7813 u118 118),Z3831,Z3831⟩⟩,⟨⟨(R (R u20 Z996 20) u24 24),(R Z5136 u124 124),(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨Z2059,Z6254,Z2059,Z2059⟩,⟨(R u63 Z3126 63),Z7056,(R u63 Z3126 63),(R u63 Z3126 63)⟩,(R (R Z4108 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4172,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5187 u112 112),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R (R Z6323 u40 40) u85 85),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R Z3201 u30 30),Z7129,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z300,Z4544,Z300,Z300⟩,⟨Z1400,(R Z5721 u112 112),Z1400,Z1400⟩,⟨(R Z2398 u112 112),(R Z6631 u40 40),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨Z3434,(R (R Z7292 u82 82) u118 118),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z518 15),(R Z4807 u107 107),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u94 Z1645 94),(R Z5956 u70 70),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨Z2647,Z6775,Z2647,Z2647⟩,⟨Z3680,Z7649,Z3680,Z3680⟩⟩,⟨⟨(R u15 Z760 15),(R Z5003 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1912,Z6136,Z1912,Z1912⟩,⟨(R u49 Z2930 49),(R Z6961 u70 70),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4346 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1282,Z5463,Z1282,Z1282⟩,⟨(R u106 Z2187 106),Z6460,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u127 Z3251 127),(R (R Z7173 u82 82) u85 85),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4636 u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5749 u112 112),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u49 Z2515 49),Z6692,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3495,Z7361,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z621 15),(R Z4857 u124 124),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1737 u42 42),(R Z6004 u40 40),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2755,Z6819,Z2755,Z2755⟩,⟨Z3739,(R Z7685 u118 118),Z3739,Z3739⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5034 u76 76) u124 124),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1944,(R Z6186 u82 82),Z1944,Z1944⟩,⟨(R Z2990 u42 42),(R (R Z7009 u40 40) u70 70),(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z4008⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4405 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1311 u30 30),(R Z5530 u124 124),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2330,Z6546,Z2330,Z2330⟩,⟨(R u63 Z3270 63),(R Z7217 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z406,(R Z4712 u112 112),Z406,Z406⟩,⟨(R u94 (R u86 Z1531 86) 94),(R Z5811 u112 112),(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨(R u113 Z2535 113),(R Z6719 u70 70),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3572,(R Z7433 u85 85),Z3572,Z3572⟩⟩,⟨⟨Z686,(R Z4907 u76 76),Z686,Z686⟩,⟨(R u108 (R u100 Z1846 100) 108),(R (R Z6035 u70 70) u82 82),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u63 Z2824 63),(R Z6863 u40 40),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3774,(R Z7766 u118 118),Z3774,Z3774⟩⟩,⟨⟨(R u20 Z973 20),Z5088,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z2001 u40 40),(R Z6224 u82 82),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3062 127),(R Z7037 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4068 u76 76)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4508 u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1369,(R Z5584 u124 124),Z1369,Z1369⟩,⟨Z2362,Z6579,Z2362,Z2362⟩,⟨Z3327,(R Z7253 u82 82),Z3327,Z3327⟩⟩,⟨⟨Z470,(R Z4750 u76 76),Z470,Z470⟩,⟨(R u94 Z1549 94),(R (R Z5864 u112 112) u124 124),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u113 Z2575 113),(R Z6746 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3620,(R Z7590 u40 40),Z3620,Z3620⟩⟩,⟨⟨(R u15 Z736 15),(R Z4966 u76 76),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1871,(R Z6090 u70 70),Z1871,Z1871⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6894 u40 40) u70 70),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3848,(R (R Z7821 u40 40) u118 118),Z3848,Z3848⟩⟩,⟨⟨(R Z1048 u22 22),(R Z5144 u112 112),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2066,Z6264,Z2066,Z2066⟩,⟨(R u63 Z3137 63),(R Z7069 u85 85),(R u63 Z3137 63),(R u63 Z3137 63)⟩,(R Z4117 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23162 ok23162)
