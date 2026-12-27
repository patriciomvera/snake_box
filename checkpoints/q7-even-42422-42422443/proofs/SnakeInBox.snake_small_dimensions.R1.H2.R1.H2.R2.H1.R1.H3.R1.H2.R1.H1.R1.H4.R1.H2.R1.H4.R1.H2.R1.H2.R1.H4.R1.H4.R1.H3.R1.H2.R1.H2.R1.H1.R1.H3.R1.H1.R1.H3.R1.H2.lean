import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s33248 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326245) (lf 14764703780) (lf 57349)) (node (lf 88255274414894044227608610) (lf 14362894422) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 99740291233317385788735498) (lf 131953073193006) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742795) (lf 14966816828) (lf 7315742795) (lf 7315742795))) (node (node (lf 11342585993) (lf 3244369) (lf 9002956955159259398182) (lf 11342585993)) (node (lf 8633913991695749628042) (lf 1008885487811067920) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102158438020456222141603906) (lf 8265069188806141919290) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 132507192107217) (lf 111063492804664) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12013756563) (lf 3416479) (lf 114362765934666) (lf 12013756563)) (node (lf 65424767508519) (lf 105563585773596) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510733439179) (lf 105013293342740) (lf 121510733439179) (lf 121510733439179)) (node (lf 135256306680024) (lf 936859785985917002) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 103914386186389) (lf 11544059948) (lf 1062970465587003448) (lf 103914386186389)) (node (lf 139100906021037) (lf 8265123222106065813544) (lf 139100906021037) (lf 139100906021037)) (node (lf 1990885) (lf 122606686879780) (lf 1990885) (lf 1990885)) (node (lf 2056431) (lf 882786895388770324) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1335431) (lf 3309875) (lf 127550328602660) (lf 1335431)) (node (lf 127004935774343) (lf 117658683621460) (lf 127004935774343) (lf 127004935774343)) (node (lf 15906513093) (lf 105558753935412) (lf 15906513093) (lf 15906513093)) (node (lf 68726792478765) (lf 14966997074) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1286283) (lf 3359067) (lf 846770192461004842) (lf 1286283)) (node (lf 11142328850567594819598) (lf 119856431841296) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48933972369429) (lf 9298140903429819285568) (lf 48933972369429) (lf 48933972369429)) (node (lf 7718199347) (lf 129749620613176) (lf 7718199347) (lf 7718199347))) (node (node (lf 85771907383428) (lf 774708755769425936) (lf 127557845188696) (lf 85771907383428)) (node (lf 35737953558569) (lf 981870486714220572) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332555767837) (lf 891817738707189768) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846119099) (lf 990906273606893648) (lf 16846119099) (lf 16846119099))) (node (node (lf 221207) (lf 105564055535668) (lf 8117540273311982485564) (lf 221207)) (node (lf 1581247) (lf 1008900880973856812) (lf 1581247) (lf 1581247)) (node (lf 7852597349) (lf 122609103093796) (lf 7852597349) (lf 7852597349)) (node (lf 2105597) (lf 120956211920916) (lf 2105597) (lf 2105597)))) (node (node (node (lf 10000343173) (lf 3375425) (lf 990907372917112868) (lf 10000343173)) (node (lf 57728185999397) (lf 1080987066810892384) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912858267791) (lf 123151745450036) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104396091565) (lf 105015306289202) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5301985295) (lf 3228003) (lf 13288128568) (lf 5301985295)) (node (lf 102816619585683) (lf 756690502795198492) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327135043605) (lf 138552827412566) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724936101522781798484) (lf 1062952873400983612) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14563860617) (lf 774708756574732316) (lf 7674692309255023198258) (lf 14563860617)) (node (lf 138001260109979) (lf 8855211866882985787432) (lf 138001260109979) (lf 138001260109979)) (node (lf 1135030266232520860) (lf 81370236092436) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 139105067245805) (lf 1062968266563772504) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1564823) (lf 927841589735833654) (lf 9003002014245277368400) (lf 1564823)) (node (lf 680003) (lf 113261241024556) (lf 680003) (lf 680003)) (node (lf 7449944167) (lf 122606687027238) (lf 7449944167) (lf 7449944167)) (node (lf 3293443) (lf 7969840197942238478356) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208351879) (lf 3260743) (lf 120957419880486) (lf 11208351879)) (node (lf 58827831877675) (lf 8855193839290336739344) (lf 58827831877675) (lf 58827831877675)) (node (lf 1513271053890756686) (lf 123157516910646) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16175194287) (lf 990896933328093234) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731956873) (lf 3285391) (lf 127555966140476) (lf 9731956873)) (node (lf 29140480991253) (lf 864776894657495068) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798001593970114710) (lf 9298239990318203011150) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023607) (lf 1044942872669577284) (lf 2023607) (lf 2023607))) (node (node (lf 12550643867) (lf 1134996726765027356) (lf 945863679390810168) (lf 12550643867)) (node (lf 68723570860077) (lf 8265006128515753967656) (lf 68723570860077) (lf 68723570860077)) (node (lf 123709890961617) (lf 891794096455729172) (lf 123709890961617) (lf 123709890961617)) (node (lf 9335178535360133824700) (lf 107761266884616) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1319057) (lf 1080966176089964602) (lf 1319057) (lf 1319057)) (node (lf 12027736550504384708614) (lf 8855446056262632734764) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9076870068535266164902) (lf 909820589593149482) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3277077) (lf 91263223513124) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 90119) (lf 3424553) (lf 97860293378084) (lf 90119)) (node (lf 1368103) (lf 15033983072) (lf 1368103) (lf 1368103)) (node (lf 15772377291) (lf 837769590141796404) (lf 15772377291) (lf 15772377291)) (node (lf 16846266603) (lf 13289119814) (lf 16846266603) (lf 16846266603))) (node (node (lf 9814001136677396004875) (lf 3162451) (lf 103365502009386) (lf 9814001136677396004875)) (node (lf 59927477723179) (lf 8264961079325340647440) (lf 59927477723179) (lf 59927477723179)) (node (lf 102158438020456222074355730) (lf 12885590080) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 141303419347153) (lf 114355585286200) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1220629) (lf 3383707) (lf 134153975529546) (lf 1220629)) (node (lf 65424633159703) (lf 8265006121918684200988) (lf 65424633159703) (lf 65424633159703)) (node (lf 8191345281055680184474) (lf 122604673597448) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615723) (lf 1004418179181199434) (lf 8389615723) (lf 8389615723))) (node (node (lf 10805813397) (lf 107213927120940) (lf 7305793462074738245692) (lf 10805813397)) (node (lf 139101174472861) (lf 9298239969427482083368) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990887) (lf 1826852) (lf 1990887) (lf 1990887)) (node (lf 2023647) (lf 1098959680723779604) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1597579) (lf 3506487) (lf 936852081955274788) (lf 1597579)) (node (lf 8486322024707362447522) (lf 123156241842260) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1941713) (lf 1080969471201902644) (lf 1941713) (lf 1941713)) (node (lf 13429788193594314408036) (lf 14765514844) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1187973) (lf 3178845) (lf 8117414162626811232298) (lf 1187973)) (node (lf 131403384938639) (lf 927820693713305616) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135158341) (lf 119860592590926) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443662515) (lf 882808887433527356) (lf 16443662515) (lf 16443662515))) (node (node (lf 5838921751) (lf 864780748316999696) (lf 129757136912476) (lf 5838921751)) (node (lf 33539064487979) (lf 8265123215508996046876) (lf 33539064487979) (lf 33539064487979)) (node (lf 12839492374438441861148) (lf 1004413776705437704) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 68727732019293) (lf 1098992671106433104) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 778255) (lf 13086916660) (lf 9003002003250161090620) (lf 778255)) (node (lf 1581121) (lf 7084369473998944649260) (lf 1581121) (lf 1581121)) (node (lf 7315693637) (lf 122609640030244) (lf 7315693637) (lf 7315693637)) (node (lf 2105585) (lf 7231925398996240449556) (lf 2105585) (lf 2105585)))) (node (node (node (lf 13221666949) (lf 3506497) (lf 1098997064119549988) (lf 13221666949)) (node (lf 128104447402121) (lf 6420169578360718196752) (lf 128104447402121) (lf 128104447402121)) (node (lf 131405532717199) (lf 1008923970718318644) (lf 131405532717199) (lf 131405532717199)) (node (lf 15906676909) (lf 846774592856358962) (lf 15906676909) (lf 15906676909))) (node (node (lf 13892722831) (lf 3424615) (lf 14496235576) (lf 13892722831)) (node (lf 837769598262853778) (lf 756690504942682140) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 48934106488855) (lf 131956428636256) (lf 48934106488855) (lf 48934106488855)) (node (lf 112434676543674628493180980) (lf 891820484734795844) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 14563942537) (lf 837759151358033948) (lf 7969903264829696196658) (lf 14563942537)) (node (lf 9224227824150620029082) (lf 864783491727261736) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778327) (lf 12819005460) (lf 778327) (lf 778327)) (node (lf 141304224719085) (lf 1062977062656868447) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8191210140627507527822) (lf 1008906383028650038) (lf 9003002018643323879512) (lf 8191210140627507527822)) (node (lf 1728707) (lf 123156845821996) (lf 1728707) (lf 1728707)) (node (lf 7986798663) (lf 972868785353195558) (lf 7986798663) (lf 7986798663)) (node (lf 3211529) (lf 8117450179329202356244) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13356032135) (lf 3195211) (lf 846767993437749286) (lf 13356032135)) (node (lf 90068884532266470469812234) (lf 783705503489703952) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16174948559) (lf 1008906378532257846) (lf 16174948559) (lf 16174948559)) (node (lf 16040911023) (lf 1062954527366152242) (lf 16040911023) (lf 16040911023))) (node (node (lf 936836693155233928) (lf 3482023) (lf 111063828348996) (lf 936836693155233928)) (node (lf 33538930286613) (lf 1008892084880834588) (lf 33538930286613) (lf 33538930286613)) (node (lf 189121973370964) (lf 1080983764853276756) (lf 189121973370964) (lf 189121973370964)) (node (lf 16577781943) (lf 1099000917779185732) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550627467) (lf 864783498371137576) (lf 990900775847247928) (lf 12550627467)) (node (lf 68723839311925) (lf 117659019165736) (lf 68723839311925) (lf 68723839311925)) (node (lf 9445746397716005191840) (lf 936830092729516052) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 1056863) (lf 120955406614536) (lf 1056863) (lf 1056863))) (node (node (lf 15100813457) (lf 927847087293972544) (lf 15100813457) (lf 15100813457)) (node (lf 127007486173319) (lf 95663149187118) (lf 127007486173319) (lf 127007486173319)) (node (lf 1621353597059760168) (lf 990896932791222314) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3391773) (lf 93462246801444) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391789) (lf 945853783786012708) (lf 77978150488493595035746308)) (node (lf 30239724199943) (lf 16913031292) (lf 30239724199943) (lf 30239724199943)) (node (lf 1712331) (lf 864793387331960884) (lf 1712331) (lf 1712331)) (node (lf 16040943787) (lf 13556768842) (lf 16040943787) (lf 16040943787))) (node (node (lf 1663115) (lf 3293523) (lf 114360618450986) (lf 1663115)) (node (lf 130304812884139) (lf 105562780467216) (lf 130304812884139) (lf 130304812884139)) (node (lf 1089990970954113218) (lf 131954281152576) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1153054011731837136) (lf 118760074313784) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 46732801187861) (lf 3539327) (lf 127557308317776) (lf 46732801187861)) (node (lf 135801968418983) (lf 119857237147676) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810525) (lf 860285394489851912) (lf 1810525) (lf 1810525)) (node (lf 16980599027) (lf 1062960575552520266) (lf 16980599027) (lf 16980599027))) (node (node (lf 12684861589) (lf 1008900885470511148) (lf 8117450201319434911804) (lf 12684861589)) (node (lf 1135012671898730652) (lf 8264925065921484406828) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1925315) (lf 14965735460) (lf 1925315) (lf 1925315)) (node (lf 1827007) (lf 93468420816916) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1089541) (lf 3326265) (lf 1098981670956531748) (lf 1089541)) (node (lf 1384489) (lf 1008923975214694486) (lf 1384489) (lf 1384489)) (node (lf 1941725) (lf 14630469684) (lf 1941725) (lf 1941725)) (node (lf 139104396091627) (lf 15570108511) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11611119749) (lf 3375457) (lf 107764085456946) (lf 11611119749)) (node (lf 1071961176664227982) (lf 1008885487811330064) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327672078421) (lf 14362001492) (lf 64327672078421) (lf 64327672078421)) (node (lf 16846315699) (lf 1004413780195098684) (lf 16846315699) (lf 16846315699))) (node (node (lf 1761431) (lf 89619862028304) (lf 134156257230956) (lf 1761431)) (node (lf 94905178124558541550665754) (lf 774711498374479912) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103322218715) (lf 1004418174752014344) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727329235005) (lf 990907373118521426) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1319055) (lf 123158389325876) (lf 9002956971651933814852) (lf 1319055)) (node (lf 11806492703664705601568) (lf 102266124582956) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 6778560549) (lf 122610311200804) (lf 6778560549) (lf 6778560549)) (node (lf 17248952513) (lf 882786895388934164) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 4764803079) (lf 3195205) (lf 8707628905994274553894) (lf 4764803079)) (node (lf 127554691580040) (lf 85771570872336) (lf 127554691580040) (lf 127554691580040)) (node (lf 8781650092566125297806) (lf 1135030259721961524) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584211051) (lf 891817741525762098) (lf 7584211051) (lf 7584211051))) (node (node (lf 13892706439) (lf 3211625) (lf 16375513144) (lf 13892706439)) (node (lf 8929061901273685835922) (lf 774704901304713244) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 119311441748119) (lf 1008919572671791182) (lf 119311441748119) (lf 119311441748119)) (node (lf 138554908754148) (lf 936856487451033668) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 118757994446984) (lf 927831143905607708) (lf 882808885621522488) (lf 118757994446984)) (node (lf 35738222026805) (lf 1134999473396023336) (lf 35738222026805) (lf 35738222026805)) (node (lf 1827031) (lf 801722103908155412) (lf 1827031) (lf 1827031)) (node (lf 139104664527069) (lf 846751500763168776) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 6509830173) (lf 12483584058) (lf 6509830173) (lf 6509830173)) (node (lf 1459221259480481796) (lf 963864884029325356) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16577798375) (lf 12819185706) (lf 16577798375) (lf 16577798375)) (node (lf 3375377) (lf 9002947938064399990804) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1188959098322862084) (lf 3342667) (lf 7453331373773036159014) (lf 1188959098322862084)) (node (lf 102816082649227) (lf 8264925050528321617936) (lf 102816082649227) (lf 102816082649227)) (node (lf 15101206673) (lf 864793388674187322) (lf 15101206673) (lf 15101206673)) (node (lf 62129722695761) (lf 1099000916571226162) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5570453523) (lf 3309941) (lf 120959433146436) (lf 5570453523)) (node (lf 64325255864341) (lf 819740899725983772) (lf 64325255864341) (lf 64325255864341)) (node (lf 1777879) (lf 1135039055815114836) (lf 1777879) (lf 1777879)) (node (lf 16577798361) (lf 936857580520210502) (lf 16577798361) (lf 16577798361))) (node (node (lf 1286173) (lf 1008898686447255592) (lf 972892974139195448) (lf 1286173)) (node (lf 33538661785629) (lf 138549740404776) (lf 33538661785629) (lf 33538661785629)) (node (lf 876645) (lf 972858889748545556) (lf 876645) (lf 876645)) (node (lf 909407) (lf 846751500763332616) (lf 909407) (lf 909407))) (node (node (lf 319523) (lf 981890282822516800) (lf 319523) (lf 319523)) (node (lf 1035945575395639430) (lf 819750795330633774) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132506789404841) (lf 1099000916034355242) (lf 132506789404841) (lf 132506789404841)) (node (lf 3359007) (lf 458788) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335429) (lf 3457327) (lf 103358120001572) (lf 1335429)) (node (lf 96218610196615) (lf 981897979403911246) (lf 96218610196615) (lf 96218610196615)) (node (lf 15906611403) (lf 1008908577555300404) (lf 15906611403) (lf 15906611403)) (node (lf 9224444023324234301610) (lf 13959422032) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624500363) (lf 3490135) (lf 127554758180906) (lf 13624500363)) (node (lf 1433647) (lf 8855301925681393827856) (lf 1433647) (lf 1433647)) (node (lf 8929206034056095482002) (lf 1008911876090396736) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986913395) (lf 122610311200824) (lf 7986913395) (lf 7986913395))) (node (node (lf 83418980840616371454885892) (lf 119857706909763) (lf 120960372670546) (lf 83418980840616371454885892)) (node (lf 1107989974220062870) (lf 927827290783072284) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 68725718605909) (lf 846751503112175624) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846315739) (lf 945870277333106768) (lf 16846315739) (lf 16846315739))) (node (node (lf 8117414157133615939732) (lf 11678277678) (lf 7748569363040101335100) (lf 8117414157133615939732)) (node (lf 532543) (lf 11543150636) (lf 532543) (lf 532543)) (node (lf 1597603) (lf 122608700391460) (lf 1597603) (lf 1597603)) (node (lf 8658067521) (lf 107762072190996) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 2483200005) (lf 3473723) (lf 972888576092618788) (lf 2483200005)) (node (lf 31338833174537) (lf 1135024766928781398) (lf 31338833174537) (lf 31338833174537)) (node (lf 100949364644900102929465358) (lf 113255335444532) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906726061) (lf 15839518828) (lf 15906726061) (lf 15906726061))) (node (node (lf 774704907479498884) (lf 3490145) (lf 129754318340146) (lf 774704907479498884)) (node (lf 63225878470707) (lf 9298140877041540218896) (lf 63225878470707) (lf 63225878470707)) (node (lf 64327403610133) (lf 16912449620) (lf 64327403610133) (lf 64327403610133)) (node (lf 68727329415253) (lf 972880879981101116) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14429642887) (lf 1008895936393117712) (lf 945853783786061874) (lf 14429642887)) (node (lf 138001394393267) (lf 94569274638376) (lf 138001394393267) (lf 138001394393267)) (node (lf 16980386013) (lf 1062954524547579912) (lf 16980386013) (lf 16980386013)) (node (lf 114852675792889672658288700) (lf 1062972121699680338) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1269903) (lf 837769597188259894) (lf 9002983996548232970314) (lf 1269903)) (node (lf 140750441922720) (lf 864785692092792876) (lf 140750441922720) (lf 140750441922720)) (node (lf 16443613413) (lf 129757338239012) (lf 16443613413) (lf 16443613413)) (node (lf 3195139) (lf 990873288056438804) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9597689991) (lf 3342661) (lf 107763280150566) (lf 9597689991)) (node (lf 32438747504683) (lf 92368640737296) (lf 32438747504683) (lf 32438747504683)) (node (lf 62128917192783) (lf 864791189650931766) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449731119) (lf 936846585403932722) (lf 7449731119) (lf 7449731119))) (node (node (lf 1224996691971784712) (lf 3195245) (lf 114361826410556) (lf 1224996691971784712)) (node (lf 64325255864371) (lf 95667980976156) (lf 64325255864371) (lf 64325255864371)) (node (lf 9076798002144061571270) (lf 8265105228598277226574) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986667575) (lf 1004418178778546244) (lf 7986667575) (lf 7986667575))) (node (node (lf 6107144219) (lf 981874339434151964) (lf 990895278289027128) (lf 6107144219)) (node (lf 33539064504365) (lf 7084387486198430908456) (lf 33539064504365) (lf 33539064504365)) (node (lf 106389051217826615441096736) (lf 846758100181942292) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 9445872513900345131228) (lf 8560036922513145774088) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1319069) (lf 107214866645050) (lf 1319069) (lf 1319069)) (node (lf 1630279) (lf 8043744281021662281772) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 846770194809847850) (lf 16040911015) (lf 16040911015)) (node (lf 3522833) (lf 9002983966861419020308) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9731907719) (lf 3490127) (lf 7748515307749944885286) (lf 9731907719)) (node (lf 6862972516324592599178) (lf 9664102416) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1728595) (lf 123157785346106) (lf 1728595) (lf 1728595)) (node (lf 13577380161132323242064) (lf 107758515421240) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 12013707411) (lf 3187075) (lf 114362497499206) (lf 12013707411)) (node (lf 64324987297813) (lf 7896044218846057807900) (lf 64324987297813) (lf 64324987297813)) (node (lf 67626206978123) (lf 9298167937122211463254) (lf 67626206978123) (lf 67626206978123)) (node (lf 17248887001) (lf 1062958376529264710) (lf 17248887001) (lf 17248887001))) (node (node (lf 10478164998020239958042) (lf 107213926858796) (lf 990910671452045368) (lf 10478164998020239958042)) (node (lf 106115557187757) (lf 981877083783987240) (lf 106115557187757) (lf 106115557187757)) (node (lf 942187) (lf 1062954525352886292) (lf 942187) (lf 942187)) (node (lf 2105583) (lf 8560136001704948105224) (lf 2105583) (lf 2105583))) (node (node (lf 1400995) (lf 13825761358) (lf 1400995) (lf 1400995)) (node (lf 12175328519692063694914) (lf 11677630510) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 15638241449) (lf 778296) (lf 15638241449) (lf 15638241449)) (node (lf 3195173) (lf 13556596772) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 90117) (lf 3162407) (lf 15570108452) (lf 90117)) (node (lf 88255274378863047984037892) (lf 14631067738) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14698537163) (lf 138550143057966) (lf 14698537163) (lf 14698537163)) (node (lf 7315742763) (lf 13154902084) (lf 7315742763) (lf 7315742763))) (node (node (lf 756683911430455428) (lf 3260753) (lf 8707854085975643488294) (lf 756683911430455428)) (node (lf 1417261) (lf 1080943082922737680) (lf 1417261) (lf 1417261)) (node (lf 102157552558725185994768402) (lf 1008908577555513402) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 132507192074449) (lf 111057050353720) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14161240211) (lf 3506557) (lf 120959835799626) (lf 14161240211)) (node (lf 30239992635415) (lf 864776895999770652) (lf 30239992635415) (lf 30239992635415)) (node (lf 138003542139091) (lf 666607518017028104) (lf 138003542139091) (lf 138003542139091)) (node (lf 140753999036632) (lf 936859779543466058) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 121506572230805) (lf 13087637548) (lf 1098999263142838328) (lf 121506572230805)) (node (lf 139100906021021) (lf 9298140890235679752232) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876163) (lf 122606955348004) (lf 1876163) (lf 1876163)) (node (lf 2056415) (lf 936830091722522644) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1597575) (lf 3326259) (lf 129749620293668) (lf 1597575)) (node (lf 100617059360903) (lf 117660831105108) (lf 100617059360903) (lf 100617059360903)) (node (lf 1712325) (lf 963875879145439284) (lf 1712325) (lf 1712325)) (node (lf 68727060930661) (lf 14497079384) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1417355) (lf 3391835) (lf 972870983906426922) (lf 1417355)) (node (lf 96218744414351) (lf 123154966773776) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132995625029) (lf 9298239982621621616704) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577896691) (lf 129757338239032) (lf 16577896691) (lf 16577896691))) (node (node (lf 1237015) (lf 89619861766160) (lf 129756868477016) (lf 1237015)) (node (lf 35737953542185) (lf 1008892084881096732) (lf 35737953542185) (lf 35737953542185)) (node (lf 68725987057693) (lf 891787499385962504) (lf 68725987057693) (lf 68725987057693)) (node (lf 9298289549712696230074) (lf 1044949469739343952) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 221199) (lf 1335348) (lf 8707836083671761879100) (lf 221199)) (node (lf 1564859) (lf 1080958476085526572) (lf 1564859) (lf 1564859)) (node (lf 7047258181) (lf 114355585286180) (lf 7047258181) (lf 7047258181)) (node (lf 17249050865) (lf 127553281785876) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13221568645) (lf 3408193) (lf 1098993765584617508) (lf 13221568645)) (node (lf 57727112224777) (lf 1135030262339436640) (lf 57727112224777) (lf 57727112224777)) (node (lf 131405666967695) (lf 131948912214068) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175177901) (lf 97862910672946) (lf 16175177901) (lf 16175177901))) (node (node (lf 9731956875) (lf 3260771) (lf 13556596792) (lf 9731956875)) (node (lf 133603213631667) (lf 6862945485923151052828) (lf 133603213631667) (lf 133603213631667)) (node (lf 1761367) (lf 123159932829786) (lf 1761367) (lf 1761367)) (node (lf 13724936101522781798452) (lf 1062972120223285308) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10805747849) (lf 878296495806578716) (lf 8117414167024857743410) (lf 10805747849)) (node (lf 138001260044443) (lf 9297933724652820332584) (lf 138001260044443) (lf 138001260044443)) (node (lf 1826911) (lf 122605478903828) (lf 1826911) (lf 1826911)) (node (lf 139105067245789) (lf 1044956066809110620) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1826967) (lf 100066497560630) (lf 8117540285406610391122) (lf 1826967)) (node (lf 1614019) (lf 11543412780) (lf 1614019) (lf 1614019)) (node (lf 7986815079) (lf 882796792805621798) (lf 7986815079) (lf 7986815079)) (node (lf 3318163) (lf 9002857866071852417044) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355835527) (lf 3293511) (lf 127554489745446) (lf 13355835527)) (node (lf 32438747488267) (lf 7084324422609508073488) (lf 32438747488267) (lf 32438747488267)) (node (lf 1513262256791076880) (lf 131953610063926) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16040943823) (lf 1004423675128807474) (lf 16040943823) (lf 16040943823))) (node (node (lf 14026940559) (lf 3375473) (lf 129754989428796) (lf 14026940559)) (node (lf 64324987412517) (lf 10469408796) (lf 64324987412517) (lf 64324987412517)) (node (lf 1777753) (lf 981902372551442516) (lf 1777753) (lf 1777753)) (node (lf 16577880279) (lf 1062957271447494724) (lf 16577880279) (lf 16577880279))) (node (node (lf 14698127515) (lf 774711505823563816) (lf 972885277557686328) (lf 14698127515)) (node (lf 68723570860061) (lf 9298023796645367906344) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709622460577) (lf 909832138022010900) (lf 123709622460577) (lf 123709622460577)) (node (lf 9445872510601273245884) (lf 114358336749576) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1581217) (lf 1135009371618508858) (lf 1581217) (lf 1581217)) (node (lf 98531217821735768159698950) (lf 9298167914032467279916) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1908841) (lf 1004413778987139114) (lf 1908841) (lf 1908841)) (node (lf 3293461) (lf 846767993437601828) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 155655) (lf 3162411) (lf 846774590507466788) (lf 155655)) (node (lf 30239724216359) (lf 16107462768) (lf 30239724216359) (lf 30239724216359)) (node (lf 129207314800843) (lf 864791188308672564) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726091) (lf 13288333382) (lf 15906726091) (lf 15906726091))) (node (node (lf 1171595) (lf 3195219) (lf 107763548586026) (lf 1171595)) (node (lf 59927477723173) (lf 7084387473004291375120) (lf 59927477723173) (lf 59927477723173)) (node (lf 133605361377491) (lf 117660629778496) (lf 133605361377491) (lf 133605361377491)) (node (lf 9445818464107210014928) (lf 115461539381304) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 29139004465171) (lf 3408255) (lf 115462680232016) (lf 29139004465171)) (node (lf 93696104730989123407855638) (lf 9298023790048298139676) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675162) (lf 860280996443275272) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615707) (lf 972888576562495562) (lf 8389615707) (lf 8389615707))) (node (node (lf 103914654638229) (lf 963864889196724268) (lf 7674728343549600366652) (lf 103914654638229)) (node (lf 139100905906333) (lf 783720896652492844) (lf 139100905906333) (lf 139100905906333)) (node (lf 1892547) (lf 122607492284452) (lf 1892547) (lf 1892547)) (node (lf 2023615) (lf 7231871355800711905300) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1335443) (lf 3522871) (lf 972880879511109668) (lf 1335443)) (node (lf 8486285992611741450374) (lf 123158389325908) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15906611397) (lf 13825065012) (lf 15906611397) (lf 15906611397)) (node (lf 110016824881924623630630956) (lf 14764728412) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 11611119761) (lf 3244381) (lf 9002983978956046925866) (lf 11611119761)) (node (lf 855780147877691534) (lf 8265069165716397735952) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 46734814781461) (lf 123159127523406) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880275) (lf 1004410481660166204) (lf 16577880275) (lf 16577880275))) (node (node (lf 1237139) (lf 10939924496) (lf 134155183489116) (lf 1237139)) (node (lf 32439015923739) (lf 9298140883638609985564) (lf 32439015923739) (lf 32439015923739)) (node (lf 12839492372788973043740) (lf 936853734980976648) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 70926889558109) (lf 1099000918584492112) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 86441664369572614215221262) (lf 119852807651363) (lf 7969903274725300846660) (lf 86441664369572614215221262)) (node (lf 11806208975238779568160) (lf 100067101294636) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315693605) (lf 118753631862820) (lf 7315693605) (lf 7315693605)) (node (lf 2105569) (lf 7674647256766074994708) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1105927) (lf 3522881) (lf 1098999263142838308) (lf 1105927)) (node (lf 11342758024) (lf 702640710196887568) (lf 11342758024) (lf 11342758024)) (node (lf 131405532684431) (lf 1008926169741606964) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980484269) (lf 1004406082942500914) (lf 16980484269) (lf 16980484269))) (node (node (lf 11745222795) (lf 3506535) (lf 14764703800) (lf 11745222795)) (node (lf 1089973376620322978) (lf 8043537106642709839900) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 103367511432038939215151126) (lf 138553498501216) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13724936101521842143284) (lf 1004411581708681284) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 87970997764232) (lf 864780749122306076) (lf 7969939293626715226162) (lf 87970997764232)) (node (lf 9224227824150619963546) (lf 11274715176) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778319) (lf 9932890132) (lf 778319) (lf 778319)) (node (lf 141304224719069) (lf 1099008066416705644) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1318945) (lf 1080963977066709046) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 131952938975276) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 1044926379995160614) (lf 6912794663) (lf 6912794663)) (node (lf 3293449) (lf 9002893894868871446548) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1122313) (lf 3244363) (lf 990883183661088806) (lf 1122313)) (node (lf 102816082665643) (lf 7084333429808762830864) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027448465) (lf 8265105215404137693238) (lf 14027448465) (lf 14027448465)) (node (lf 16040714415) (lf 1062947375842844722) (lf 16040714415) (lf 16040714415))) (node (node (lf 1204243) (lf 3506545) (lf 114362363281476) (lf 1204243)) (node (lf 64325524332597) (lf 1080949679992504348) (lf 64325524332597) (lf 64325524332597)) (node (lf 189122443157590) (lf 1135026961187029076) (lf 189122443157590) (lf 189122443157590)) (node (lf 16577650871) (lf 909835989198389318) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698111115) (lf 11275624488) (lf 972888576092618808) (lf 14698111115)) (node (lf 35738221912093) (lf 119858042454056) (lf 35738221912093) (lf 35738221912093)) (node (lf 9445746397716005126304) (lf 1004417076045676564) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 1007727) (lf 127552476479496) (lf 1007727) (lf 1007727))) (node (node (lf 15101075617) (lf 105564055699520) (lf 15101075617) (lf 15101075617)) (node (lf 1035945575865442498) (lf 1008901980485484590) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1621357445551800360) (lf 990885382885965866) (lf 1621357445551800360) (lf 1621357445551800360)) (node (lf 3473693) (lf 936842186350477348) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1106053) (lf 3359023) (lf 972875381952888868) (lf 1106053)) (node (lf 56628540203047) (lf 113260637093966) (lf 56628540203047) (lf 56628540203047)) (node (lf 14832722117) (lf 12482723892) (lf 14832722117) (lf 14832722117)) (node (lf 16846250187) (lf 14966931530) (lf 16846250187) (lf 16846250187))) (node (node (lf 11476787339) (lf 3342675) (lf 115460130095146) (lf 11476787339)) (node (lf 15906218155) (lf 864770298930003984) (lf 15906218155) (lf 15906218155)) (node (lf 981902380672499858) (lf 138551351017536) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1153054011731804368) (lf 118753631862840) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10182981046450943836164) (lf 89619861889040) (lf 129756331606096) (lf 10182981046450943836164)) (node (lf 855784546461073558) (lf 123155772080156) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332555817045) (lf 801715506838388744) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980599019) (lf 1062960569982378058) (lf 16980599019) (lf 16980599019))) (node (node (lf 14832345237) (lf 1008913530458210348) (lf 9002893916859104002108) (lf 14832345237)) (node (lf 9298023808194401632412) (lf 819749693805723692) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1925283) (lf 122608163455012) (lf 1925283) (lf 1925283)) (node (lf 9445859000902036996286) (lf 97866467393556) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1409359877) (lf 3359035) (lf 945863679390810148) (lf 1409359877)) (node (lf 31338833174565) (lf 1008923977362178134) (lf 31338833174565) (lf 31338833174565)) (node (lf 1062970472298791108) (lf 15033172020) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 16175177963) (lf 15571083368) (lf 16175177963) (lf 16175177963))) (node (node (lf 1286277) (lf 3408225) (lf 114361155321906) (lf 1286277)) (node (lf 8781505959233624260750) (lf 1080943082922999824) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51133264076821) (lf 14630469716) (lf 51133264076821) (lf 51133264076821)) (node (lf 16309182643) (lf 936852082962071612) (lf 16309182643) (lf 16309182643))) (node (node (lf 12282159251) (lf 107212048072720) (lf 846774590507515954) (lf 12282159251)) (node (lf 94905178124558541550600218) (lf 6715389554328785485864) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980353243) (lf 972852292678778888) (lf 16980353243) (lf 16980353243)) (node (lf 68726792364093) (lf 1004423677276291154) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1564833) (lf 131952334995508) (lf 8117540277710028996676) (lf 1564833)) (node (lf 11806492703664705568800) (lf 837764094328520748) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15906709733) (lf 127556167467044) (lf 15906709733) (lf 15906709733)) (node (lf 17248821441) (lf 936830091722686484) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 2617434119) (lf 3227973) (lf 97867675353126) (lf 2617434119)) (node (lf 127554691580040) (lf 702640712344371216) (lf 127554691580040) (lf 127554691580040)) (node (lf 8781650092566125265038) (lf 1135039055815114804) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584211047) (lf 909832140035276850) (lf 7584211047) (lf 7584211047))) (node (node (lf 13892968591) (lf 3260777) (lf 107764756545596) (lf 13892968591)) (node (lf 33538930286643) (lf 94568469331996) (lf 33538930286643) (lf 33538930286643)) (node (lf 135804250415303) (lf 1080977167783460942) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023543) (lf 936856481008582724) (lf 2023543) (lf 2023543))) (node (node (lf 118757994430600) (lf 89620667334684) (lf 891816085010481208) (lf 118757994430600)) (node (lf 35738222026797) (lf 100066832859176) (lf 35738222026797) (lf 35738222026797)) (node (lf 1827023) (lf 105013293023252) (lf 1827023) (lf 1827023)) (node (lf 139104664527037) (lf 972852292208590856) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 4362346513) (lf 13087752250) (lf 4362346513) (lf 4362346513)) (node (lf 11953940565910645915652) (lf 981879282807242796) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638257863) (lf 11409285162) (lf 15638257863) (lf 15638257863)) (node (lf 3408145) (lf 7969939277134040809492) (lf 3408145) (lf 3408145)))) (node (node (node (lf 9740061023700435124228) (lf 3359055) (lf 7674692302657953431590) (lf 9740061023700435124228)) (node (lf 129205167055019) (lf 9297942718657935556624) (lf 129205167055019) (lf 129205167055019)) (node (lf 16174948497) (lf 7896071256936496496698) (lf 16174948497) (lf 16174948497)) (node (lf 111225898279995991999184976) (lf 105015977410616) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 82814444134824463330082835) (lf 3342709) (lf 127556503011396) (lf 82814444134824463330082835)) (node (lf 33538661720085) (lf 7084387479601361141788) (lf 33538661720085) (lf 33538661720085)) (node (lf 1843417) (lf 8265123247394833252438) (lf 1843417) (lf 1843417)) (node (lf 17248985321) (lf 1004417079401119814) (lf 17248985321) (lf 17248985321))) (node (node (lf 10478020867438799962132) (lf 1080956280485314600) (lf 990907372917112888) (lf 10478020867438799962132)) (node (lf 68723570810925) (lf 927833887852838952) (lf 68723570810925) (lf 68723570810925)) (node (lf 942181) (lf 1004421474092253204) (lf 942181) (lf 942181)) (node (lf 115457138689183988937637950) (lf 972852292208754696) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 352291) (lf 1008911880586788928) (lf 352291) (lf 352291)) (node (lf 8486466157489704943750) (lf 837765193840148526) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257833) (lf 12819251250) (lf 15638257833) (lf 15638257833)) (node (lf 3473695) (lf 12616957988) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1597573) (lf 3506479) (lf 114354578456612) (lf 1597573)) (node (lf 127005338443943) (lf 1008919577168183374) (lf 127005338443943) (lf 127005338443943)) (node (lf 1810635) (lf 1080966172666970164) (lf 1810635) (lf 1810635)) (node (lf 1941613) (lf 14966980688) (lf 1941613) (lf 1941613))) (node (node (lf 11611021451) (lf 3178841) (lf 129753781469226) (lf 11611021451)) (node (lf 25841409253391) (lf 9298023783451228373008) (lf 25841409253391) (lf 25841409253391)) (node (lf 51133264076883) (lf 1135012667535818816) (lf 51133264076883) (lf 51133264076883)) (node (lf 7852679251) (lf 127556167467064) (lf 7852679251) (lf 7852679251))) (node (node (lf 10182981059645553156100) (lf 138549404860483) (lf 129756465823826) (lf 10182981059645553156100)) (node (lf 9076653868811560468630) (lf 8043708243428550230044) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398294557) (lf 882810539452432392) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846315707) (lf 1004418179583852624) (lf 16846315707) (lf 16846315707))) (node (node (lf 270363) (lf 13087653934) (lf 7969939299124273365052) (lf 270363)) (node (lf 516155) (lf 94563637559340) (lf 516155) (lf 516155)) (node (lf 8929278100447367282850) (lf 108858027065380) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8657969249) (lf 114359142055956) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4630683653) (lf 3506491) (lf 990906273405468708) (lf 4630683653)) (node (lf 57728185999399) (lf 1008926174237950042) (lf 57728185999399) (lf 57728185999399)) (node (lf 100949364644900102929432590) (lf 1008919572671742004) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104396091621) (lf 16376127604) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1171471) (lf 3514795) (lf 134152364916786) (lf 1171471)) (node (lf 92487031319406406334308386) (lf 9298167898639304491024) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 64327672045637) (lf 119861129461846) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727329415221) (lf 1004421476776607804) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 14429905047) (lf 1080953530431176720) (lf 972875381952938034) (lf 14429905047)) (node (lf 138001394393259) (lf 7600833269868454576168) (lf 138001394393259) (lf 138001394393259)) (node (lf 15101304989) (lf 1062924286098661384) (lf 15101304989) (lf 15101304989)) (node (lf 114852675792889672121417788) (lf 1099000918718709842) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1564827) (lf 864791194952532022) (lf 8117513262709334491216) (lf 1564827)) (node (lf 565315) (lf 8043645201829859950636) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 134155384815652) (lf 15906676933) (lf 15906676933)) (node (lf 3219847) (lf 7231970434992514236436) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134560903) (lf 3162439) (lf 111061815083046) (lf 10134560903)) (node (lf 25841543503883) (lf 7600815242275805528080) (lf 25841543503883) (lf 25841543503883)) (node (lf 53331750412305) (lf 8265006136212335362102) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175194347) (lf 945860937054306354) (lf 16175194347) (lf 16175194347))) (node (node (lf 1225023081257508878) (lf 3244397) (lf 115461338054716) (lf 1225023081257508878)) (node (lf 33538661834789) (lf 9297942725255005323292) (lf 33538661834789) (lf 33538661834789)) (node (lf 8191327264458147414166) (lf 8265123242996786741326) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023667) (lf 972885278027612228) (lf 2023667) (lf 2023667))) (node (node (lf 6107389979) (lf 1008895937198424092) (lf 1044938474622779448) (lf 6107389979)) (node (lf 33539064504349) (lf 102265856147496) (lf 33539064504349) (lf 33539064504349)) (node (lf 106390194929471084095537184) (lf 1004406080929234964) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 9445872513900345131196) (lf 93467615510536) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10805813393) (lf 963872585778118714) (lf 10805813393) (lf 10805813393)) (node (lf 12027736550504854511682) (lf 8265105209906579554348) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16577781959) (lf 882798991828877354) (lf 16577781959) (lf 16577781959)) (node (lf 3424531) (lf 9003001981259928535060) (lf 3424531) (lf 3424531)))) (node (node (node (lf 11342520455) (lf 3539279) (lf 8707745999584586399782) (lf 11342520455)) (node (lf 8633913991695816810658) (lf 927820693310439440) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 50033618231379) (lf 131953878499386) (lf 50033618231379) (lf 50033618231379)) (node (lf 13577380161132323209296) (lf 122608700391480) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 14161191059) (lf 3219847) (lf 118760544075846) (lf 14161191059)) (node (lf 93091568025196665124454420) (lf 8264979100320919928860) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 51133398212635) (lf 8855446081551400173658) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153056760913527000) (lf 1062958370959122502) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 10478164998020038606868) (lf 819749701120606252) (lf 1044953867785797688) (lf 10478164998020038606868)) (node (lf 106115557187741) (lf 1008898681950863400) (lf 106115557187741) (lf 106115557187741)) (node (lf 106994141370981130044981282) (lf 1062930883168428052) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105567) (lf 8117504215927661133832) (lf 2105567) (lf 2105567))) (node (node (lf 1466531) (lf 13826023502) (lf 1466531) (lf 1466531)) (node (lf 12175256455500754599946) (lf 117659421818926) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175145129) (lf 1826872) (lf 16175145129) (lf 16175145129)) (node (lf 3227941) (lf 13959299108) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 155653) (lf 3211559) (lf 15838576676) (lf 155653)) (node (lf 88255274414891845003001860) (lf 14631329882) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15772278987) (lf 1135002771931168814) (lf 15772278987) (lf 15772278987)) (node (lf 7181262891) (lf 13154115652) (lf 7181262891) (lf 7181262891))) (node (node (lf 1138699) (lf 3293521) (lf 97867943788586) (lf 1138699)) (node (lf 33538124898341) (lf 1134986279256490000) (lf 33538124898341) (lf 33538124898341)) (node (lf 102158438002440724053245970) (lf 8265105217603160948794) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 141303419347177) (lf 122609103093816) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14161436819) (lf 3539325) (lf 127556905664586) (lf 14161436819)) (node (lf 65424633258023) (lf 7896071240443822080028) (lf 65424633258023) (lf 65424633258023)) (node (lf 120410684874907) (lf 105012487553032) (lf 120410684874907) (lf 120410684874907)) (node (lf 140753864818904) (lf 1004417079669555274) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 12684861595) (lf 927836092177694764) (lf 1062977062656868408) (lf 12684861595)) (node (lf 106115557073053) (lf 8855446054063609479208) (lf 106115557073053) (lf 106115557073053)) (node (lf 1876131) (lf 1564708) (lf 1876131) (lf 1876131)) (node (lf 2056383) (lf 945837291111481364) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1204363) (lf 3424565) (lf 134148203675684) (lf 1204363)) (node (lf 127005875364007) (lf 119857706909780) (lf 127005875364007) (lf 127005875364007)) (node (lf 15906611409) (lf 981890277923356724) (lf 15906611409) (lf 15906611409)) (node (lf 68727060930605) (lf 14496292952) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10537279621) (lf 3490139) (lf 1062942977796014122) (lf 10537279621)) (node (lf 131403384971431) (lf 131951059927056) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327672045651) (lf 13825114190) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846332147) (lf 134153237332024) (lf 16846332147) (lf 16846332147))) (node (node (lf 5838659603) (lf 819744752043212816) (lf 134154915053656) (lf 5838659603)) (node (lf 1405154423445291048) (lf 1134992876326518812) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 68725718556701) (lf 909832137216704520) (lf 68725718556701) (lf 68725718556701)) (node (lf 2072701) (lf 1062963868517261392) (lf 2072701) (lf 2072701))) (node (node (lf 778267) (lf 1597492) (lf 9002983988851651575868) (lf 778267)) (node (lf 1564855) (lf 1135001672419278892) (lf 1564855) (lf 1564855)) (node (lf 7047258149) (lf 122609505796132) (lf 7047258149) (lf 7047258149)) (node (lf 17249050849) (lf 129752305074196) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1220741) (lf 3440961) (lf 990910671452045348) (lf 1220741)) (node (lf 57728185999369) (lf 1135030264486920288) (lf 57728185999369) (lf 57728185999369)) (node (lf 131405532717255) (lf 138546787287092) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980484325) (lf 122607492333618) (lf 16980484325) (lf 16980484325))) (node (node (lf 9731956871) (lf 3309923) (lf 13959299128) (lf 9731956871)) (node (lf 133602945163411) (lf 7084306414808068325404) (lf 133602945163411) (lf 133602945163411)) (node (lf 48934106587207) (lf 131956025983066) (lf 48934106587207) (lf 48934106587207)) (node (lf 13724936101522781667380) (lf 1099000917242314812) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 14563942549) (lf 89620667072540) (lf 9002857882564526833714) (lf 14563942549)) (node (lf 7010609527555859234970) (lf 95668786282536) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 794719) (lf 860280997248581652) (lf 794719) (lf 794719)) (node (lf 139105067245757) (lf 1062970465587028060) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1564815) (lf 107214598209590) (lf 9002984000946279481426) (lf 1564815)) (node (lf 1630403) (lf 117659287601196) (lf 1630403) (lf 1630403)) (node (lf 7047274567) (lf 909818390569893926) (lf 7047274567) (lf 7047274567)) (node (lf 3326211) (lf 7748515297854340235284) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208417415) (lf 3342663) (lf 129753513033766) (lf 11208417415)) (node (lf 58827831894059) (lf 94567664025616) (lf 58827831894059) (lf 58827831894059)) (node (lf 1513271052884099088) (lf 138550679928886) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16040943791) (lf 1044940128856637490) (lf 16040943791) (lf 16040943791))) (node (node (lf 10805715081) (lf 3408241) (lf 134153036005436) (lf 10805715081)) (node (lf 64324987412501) (lf 85767544537116) (lf 64324987412501) (lf 64324987412501)) (node (lf 53332287348821) (lf 1008923970718318676) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577880247) (lf 1062972120760156228) (lf 16577880247) (lf 16577880247))) (node (node (lf 12550627475) (lf 819747502097350696) (lf 990899676335603768) (lf 12550627475)) (node (lf 35738221977645) (lf 113260972589096) (lf 35738221977645) (lf 35738221977645)) (node (lf 9445746397716005191888) (lf 909808494965243924) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 1056891) (lf 115457848393736) (lf 1056891) (lf 1056891))) (node (node (lf 1843361) (lf 12886237248) (lf 1843361) (lf 1843361)) (node (lf 127008023109831) (lf 864786790262145070) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282160193960349040680) (lf 945860936517435434) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3326229) (lf 1062940778772611108) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 286727) (lf 3309867) (lf 882803388063301668) (lf 286727)) (node (lf 30239321546759) (lf 16107724912) (lf 30239321546759) (lf 30239321546759)) (node (lf 8634058124478159274122) (lf 12214255668) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726059) (lf 14966898758) (lf 15906726059) (lf 15906726059))) (node (node (lf 1269899) (lf 3227987) (lf 108863060230186) (lf 1269899)) (node (lf 1351139265865949226) (lf 837748701165731856) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 120410953375891) (lf 119859653066816) (lf 120410953375891) (lf 120410953375891)) (node (lf 1153054011731837160) (lf 115455096930360) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 46732801122323) (lf 3473791) (lf 118761215164496) (lf 46732801122323)) (node (lf 93696104730989123407757334) (lf 113260167282716) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029609626) (lf 12818907144) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615675) (lf 990902975072010314) (lf 8389615675) (lf 8389615675))) (node (node (lf 12684894365) (lf 981879287706239020) (lf 7748515319844572790844) (lf 12684894365)) (node (lf 864795044787617948) (lf 95669054717996) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1892515) (lf 12818251812) (lf 1892515) (lf 1892515)) (node (lf 1958111) (lf 7748380189865518874644) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1597587) (lf 3211577) (lf 990895278289027108) (lf 1597587)) (node (lf 8486322021408760414342) (lf 131952334995540) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1810629) (lf 688180) (lf 1810629) (lf 1810629)) (node (lf 13429734148749317144620) (lf 14967079004) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1286289) (lf 3277149) (lf 11945836594) (lf 1286289)) (node (lf 1071961176664260774) (lf 9298086833846011674640) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135158293) (lf 131955220676686) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880243) (lf 891816086688284732) (lf 16577880243) (lf 16577880243))) (node (node (lf 1237127) (lf 13087408144) (lf 129757942218856) (lf 1237127)) (node (lf 67623924949035) (lf 8855446047466539712540) (lf 67623924949035) (lf 67623924949035)) (node (lf 12839492374438441811996) (lf 936823495659749384) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 68727329366109) (lf 972892974609006674) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1319067) (lf 119857706909748) (lf 7969939303522319876164) (lf 1319067)) (node (lf 11806492703664705601592) (lf 819749695819005996) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7852564549) (lf 122610042732580) (lf 7852564549) (lf 7852564549)) (node (lf 2105537) (lf 7748434233061047418900) (lf 2105537) (lf 2105537)))) (node (node (node (lf 1543577607) (lf 3547567) (lf 93469628776486) (lf 1543577607)) (node (lf 15570641062) (lf 6862891436130552741904) (lf 15570641062) (lf 15570641062)) (node (lf 8781650092566125297862) (lf 1135026961187029044) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9298240007368016167084) (lf 882810542271004722) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 13892706443) (lf 3539303) (lf 15570108472) (lf 13892706443)) (node (lf 1089971177395601554) (lf 8264898035527627112476) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 119311441748167) (lf 138554572243056) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980549875) (lf 909834889686761540) (lf 16980549875) (lf 16980549875))) (node (node (lf 118757994446996) (lf 10940022812) (lf 8117540267814424346674) (lf 118757994446996)) (node (lf 9224227823600260169882) (lf 92364614303784) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843423) (lf 14966489108) (lf 1843423) (lf 1843423)) (node (lf 141304224719037) (lf 9127100424) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 2214830097) (lf 1135007172595253302) (lf 2214830097) (lf 2214830097)) (node (lf 1459221260487139394) (lf 138550008840236) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 108203214782563847118569510) (lf 1062940778773078054) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3326217) (lf 7748569341049868779540) (lf 3326217) (lf 3326217)))) (node (node (node (lf 22541129293831) (lf 3260747) (lf 1044926379994841126) (lf 22541129293831)) (node (lf 129204361732267) (lf 95667175669776) (lf 129204361732267) (lf 129204361732267)) (node (lf 132505178595473) (lf 9298140897932261146678) (lf 132505178595473) (lf 132505178595473)) (node (lf 8855513644349823500462) (lf 1062972119552196658) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3422724115) (lf 3539313) (lf 115461874925636) (lf 3422724115)) (node (lf 31339638464533) (lf 1134992876326256668) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101272279) (lf 1080987063388209236) (lf 15101272279) (lf 15101272279)) (node (lf 16577896681) (lf 909835982755938374) (lf 16577896681) (lf 16577896681))) (node (node (lf 14698373275) (lf 13087604776) (lf 990906273405468728) (lf 14698373275)) (node (lf 68723839311917) (lf 123156577386536) (lf 68723839311917) (lf 68723839311917)) (node (lf 9445746397715736690848) (lf 945837291984273428) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 1007711) (lf 129751499767816) (lf 1007711) (lf 1007711))) (node (node (lf 1335331) (lf 107215269298240) (lf 1335331) (lf 1335331)) (node (lf 963883583311200390) (lf 1135002771930906670) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1621357445551783976) (lf 1044928579018416170) (lf 1621357445551783976) (lf 1621357445551783976)) (node (lf 3490077) (lf 972870983906312228) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138821) (lf 3408175) (lf 990889780730806308) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 113262784577614) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15906463941) (lf 102260219002932) (lf 15906463941) (lf 15906463941)) (node (lf 16846250155) (lf 13959299135) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476885643) (lf 3408215) (lf 118758665027626) (lf 11476885643)) (node (lf 15906349229) (lf 8043645186436697161744) (lf 15906349229) (lf 15906349229)) (node (lf 1089988771729391762) (lf 927847081992372288) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1153054011597586640) (lf 122610042732600) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 10182981059645553156114) (lf 105564055560256) (lf 134154378182736) (lf 10182981059645553156114)) (node (lf 1107989974220161190) (lf 131951865233436) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 68725987057755) (lf 74773166489608) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599003) (lf 1062972121162809418) (lf 16980599003) (lf 16980599003))) (node (node (lf 121508719730837) (lf 1080958479508570156) (lf 8117459208518689669180) (lf 121508719730837)) (node (lf 1135011022429847708) (lf 837764092583641132) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1990851) (lf 107764957872164) (lf 1990851) (lf 1990851)) (node (lf 8658067569) (lf 9932570644) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 2483101701) (lf 3391803) (lf 972885277557686308) (lf 2483101701)) (node (lf 22542605918217) (lf 1080981569252753494) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695823) (lf 16107044916) (lf 1695823) (lf 1695823)) (node (lf 16980484331) (lf 15839256684) (lf 16980484331) (lf 16980484331))) (node (node (lf 1417349) (lf 3440993) (lf 118759201898546) (lf 1417349)) (node (lf 1466419) (lf 1134986279256752144) (lf 1466419) (lf 1466419)) (node (lf 64327403610181) (lf 15033172052) (lf 64327403610181) (lf 64327403610181)) (node (lf 9224480056519836713138) (lf 1004417078730031164) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14429642899) (lf 963859940119330832) (lf 891810587452309554) (lf 14429642899)) (node (lf 103916399648939) (lf 6862963506918730334248) (lf 103916399648939) (lf 103916399648939)) (node (lf 14832853149) (lf 990866691188293640) (lf 14832853149) (lf 14832853149)) (node (lf 114852675792889672658419804) (lf 1044950569250971730) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1826977) (lf 138549404860468) (lf 9002983993249698086980) (lf 1826977)) (node (lf 106115624304800) (lf 9297996777246626889772) (lf 106115624304800) (lf 106115624304800)) (node (lf 16443580645) (lf 127550328922148) (lf 16443580645) (lf 16443580645)) (node (lf 3162371) (lf 945837291111645204) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764917767) (lf 3260741) (lf 11140530214) (lf 4764917767)) (node (lf 15570641032) (lf 9297861653864642740240) (lf 15570641032) (lf 15570641032)) (node (lf 8781650092016033906830) (lf 837769591886659638) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211023) (lf 1004413779524010034) (lf 7584211023) (lf 7584211023))) (node (node (lf 7600842263877932630150) (lf 3309929) (lf 108864268189756) (lf 7600842263877932630150)) (node (lf 31339638579237) (lf 783712100559470620) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804116164807) (lf 1135020364117213262) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986896983) (lf 1004417079266902084) (lf 7986896983) (lf 7986896983))) (node (node (lf 1269787) (lf 107212853379100) (lf 945859281344233528) (lf 1269787)) (node (lf 35738222026781) (lf 819747496795750440) (lf 35738222026781) (lf 35738222026781)) (node (lf 1843297) (lf 81370236256276) (lf 1843297) (lf 1843297)) (node (lf 139104664395965) (lf 91268592222216) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 6509830161) (lf 927843788759089210) (lf 6509830161) (lf 6509830161)) (node (lf 11953940565910645915652) (lf 1008900880974118956) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638257831) (lf 860285396771553322) (lf 15638257831) (lf 15638257831)) (node (lf 3457297) (lf 8117513229723985657876) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1188972292462395396) (lf 3408207) (lf 8117414160427787976742) (lf 1188972292462395396)) (node (lf 129204361715851) (lf 837748699420852240) (lf 129204361715851) (lf 129204361715851)) (node (lf 132506252353681) (lf 8265006138411358617658) (lf 132506252353681) (lf 132506252353681)) (node (lf 13577380161132323242088) (lf 122608163455032) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10134659219) (lf 3252619) (lf 129755526299716) (lf 10134659219)) (node (lf 64325524299813) (lf 102265050841116) (lf 64325524299813) (lf 64325524299813)) (node (lf 1794139) (lf 9298140915524447191126) (lf 1794139) (lf 1794139)) (node (lf 17248985305) (lf 990900776048754758) (lf 17248985305) (lf 17248985305))) (node (node (lf 10478164982626875818004) (lf 1134999476013858856) (lf 1044950569250865208) (lf 10478164982626875818004)) (node (lf 68723570810909) (lf 8265069178910537269288) (lf 68723570810909) (lf 68723570810909)) (node (lf 876647) (lf 990873288258060308) (lf 876647) (lf 876647)) (node (lf 2105595) (lf 990866690986672136) (lf 2105595) (lf 2105595))) (node (node (lf 417827) (lf 1080969474624847936) (lf 417827) (lf 417827)) (node (lf 1663051) (lf 105564793733166) (lf 1663051) (lf 1663051)) (node (lf 16175145189) (lf 14966734898) (lf 16175145189) (lf 16175145189)) (node (lf 3490079) (lf 13153894436) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138823) (lf 3162419) (lf 118753161838628) (lf 1138823)) (node (lf 100616656707719) (lf 1080977171206242382) (lf 100616656707719) (lf 100616656707719)) (node (lf 1941707) (lf 1135009369000722484) (lf 1941707) (lf 1941707)) (node (lf 68727060930667) (lf 14094426194) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1187979) (lf 3211609) (lf 134151828045866) (lf 1187979)) (node (lf 61026049810471) (lf 113259361976336) (lf 61026049810471) (lf 61026049810471)) (node (lf 48933972369477) (lf 8265105220901695832128) (lf 48933972369477) (lf 48933972369477)) (node (lf 7852679219) (lf 127550328922168) (lf 7852679219) (lf 7852679219))) (node (node (lf 10537312403) (lf 734172510832263184) (lf 134154512400466) (lf 10537312403)) (node (lf 35737953558581) (lf 8265069172313467502620) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725718605853) (lf 882780300131205128) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846250203) (lf 972891875097378896) (lf 16846250203) (lf 16846250203))) (node (node (lf 270351) (lf 107214061338670) (lf 8117513251714218213436) (lf 270351)) (node (lf 516151) (lf 963864884029063212) (lf 516151) (lf 516151)) (node (lf 1876069) (lf 122608834625572) (lf 1876069) (lf 1876069)) (node (lf 8657969217) (lf 115458653700116) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4630814725) (lf 3522875) (lf 1098992666072973348) (lf 4630814725)) (node (lf 57727112241161) (lf 1080983768276009050) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912858300615) (lf 1080977167783411764) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175177957) (lf 16375513183) (lf 16175177957) (lf 16175177957))) (node (node (lf 3154255887) (lf 3539297) (lf 12616958008) (lf 3154255887)) (node (lf 92487031301390908245950482) (lf 9298239956233342550032) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 51132995510293) (lf 123159664394326) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727329300533) (lf 1004423675799896124) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10134659209) (lf 1134996725959720976) (lf 990889780730855474) (lf 10134659209)) (node (lf 102816351084699) (lf 774711500521963560) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103322218653) (lf 1062972116733624328) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852565098911132447113276) (lf 990910671653404760) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1826971) (lf 12215148598) (lf 9002956978249003581520) (lf 1826971)) (node (lf 581699) (lf 8265006130714777223212) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 12819152934) (lf 16443547845) (lf 16443547845)) (node (lf 3227907) (lf 7674692292762348781588) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208302727) (lf 3211591) (lf 114360350015526) (lf 11208302727)) (node (lf 58827026571307) (lf 756683907872915472) (lf 58827026571307) (lf 58827026571307)) (node (lf 62127843434513) (lf 12214501430) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194343) (lf 972882534818578482) (lf 16175194343) (lf 16175194343))) (node (node (lf 10035389081661512728584) (lf 3260781) (lf 118759872987196) (lf 10035389081661512728584)) (node (lf 33538661834773) (lf 819740897712701468) (lf 33538661834773) (lf 33538661834773)) (node (lf 9076798002144061571222) (lf 9298140911126400680014) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023655) (lf 1004421477313478724) (lf 2023655) (lf 2023655))) (node (node (lf 10537361555) (lf 1008913529384468508) (lf 1062952873400696888) (lf 10537361555)) (node (lf 68723570860085) (lf 105564391079976) (lf 68723570860085) (lf 68723570860085)) (node (lf 106390194929471084095471648) (lf 882786897200971796) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 9445872513900345000124) (lf 9127264264) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12953329821) (lf 981886984287633466) (lf 12953329821) (lf 12953329821)) (node (lf 12027664488512300269574) (lf 8265123224305089069100) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577781927) (lf 891817740988891178) (lf 16577781927) (lf 16577781927)) (node (lf 3490067) (lf 11140382756) (lf 3490067) (lf 3490067)))) (node (node (node (lf 9731907717) (lf 3178833) (lf 9002893904764476096550) (lf 9731907717)) (node (lf 8633859947400709554314) (lf 79170474770448) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 63227757764691) (lf 138550948364346) (lf 63227757764691) (lf 63227757764691)) (node (lf 13577380161132188991568) (lf 108858027065400) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 12013723795) (lf 3375485) (lf 120959567364166) (lf 12013723795)) (node (lf 1499191) (lf 8855274910680699322396) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961242) (lf 9298167939321234718810) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140753999134952) (lf 1098987173548294214) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 10478164998020239958036) (lf 837764099630121004) (lf 1098997064119550008) (lf 10478164998020239958036)) (node (lf 139101174472891) (lf 1080956277062533160) (lf 139101174472891) (lf 139101174472891)) (node (lf 1892581) (lf 1098983322371915796) (lf 1892581) (lf 1892581)) (node (lf 2105535) (lf 8560262102494514708488) (lf 2105535) (lf 2105535))) (node (node (lf 29140078370853) (lf 1335380) (lf 29140078370853) (lf 29140078370853)) (node (lf 12175328513094792527882) (lf 119858445107246) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1080992019110461608) (lf 12819333180) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3260709) (lf 14093533220) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 548869) (lf 3309863) (lf 16375513124) (lf 548869)) (node (lf 88255274414894044026257412) (lf 15033720928) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13893197963) (lf 9298140893534214635566) (lf 13893197963) (lf 13893197963)) (node (lf 16040960235) (lf 14966882372) (lf 16040960235) (lf 16040960235))) (node (node (lf 5033517067) (lf 3342673) (lf 11408965674) (lf 5033517067)) (node (lf 59926403964965) (lf 100065222246416) (lf 59926403964965) (lf 59926403964965)) (node (lf 102158438020455122562727954) (lf 113262583201856) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 132507057856721) (lf 114362027737144) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7748434236364146507923) (lf 3359103) (lf 129755928952906) (lf 7748434236364146507923)) (node (lf 65424633258007) (lf 8043645193033766928412) (lf 65424633258007) (lf 65424633258007)) (node (lf 9224371956933029675210) (lf 74773166325768) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056315) (lf 945866978798223434) (lf 2056315) (lf 2056315))) (node (node (lf 14832345243) (lf 94568939421740) (lf 1099005860212703288) (lf 14832345243)) (node (lf 139101174472877) (lf 9298167911833444024360) (lf 139101174472877) (lf 139101174472877)) (node (lf 1925351) (lf 778276) (lf 1925351) (lf 1925351)) (node (lf 2023663) (lf 972858889278357524) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1335435) (lf 3424567) (lf 882808885621522468) (lf 1335435)) (node (lf 6715398561535624495238) (lf 119859854393428) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1810641) (lf 1008911876090232884) (lf 1810641) (lf 1810641)) (node (lf 68726792429613) (lf 14967046232) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 11611021445) (lf 3539291) (lf 7674692304856976687146) (lf 11611021445)) (node (lf 131403384971407) (lf 138548129792016) (lf 131403384971407) (lf 131403384971407)) (node (lf 51132995624981) (lf 117661569302606) (lf 51132995624981) (lf 51132995624981)) (node (lf 16443662547) (lf 134155384815672) (lf 16443662547) (lf 16443662547))) (node (node (lf 5838659591) (lf 837759150552727568) (lf 127558113624156) (lf 5838659591)) (node (lf 1531963) (lf 8265105201110486532124) (lf 1531963) (lf 1531963)) (node (lf 12839492374438441861204) (lf 909801897895477256) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 68727732084829) (lf 1062972121565462608) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 778263) (lf 113260637044788) (lf 8560280145480326545468) (lf 778263)) (node (lf 1564847) (lf 6863008545114027376684) (lf 1564847) (lf 1564847)) (node (lf 7852630117) (lf 115455096930340) (lf 7852630117) (lf 7852630117)) (node (lf 17249050817) (lf 134150351650836) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1613957) (lf 3473729) (lf 1044953867785797668) (lf 1613957)) (node (lf 10920940896786378440712) (lf 1135039058432458864) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 113813078204559) (lf 981902372551442484) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104127590573) (lf 860290894866645042) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11745239183) (lf 3342691) (lf 14093533240) (lf 11745239183)) (node (lf 133603213598867) (lf 92369446043676) (lf 133603213598867) (lf 133603213598867)) (node (lf 65426915254343) (lf 138553095848026) (lf 65426915254343) (lf 65426915254343)) (node (lf 13724904574675183108148) (lf 891820491177246788) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 14563844233) (lf 819744752848519196) (lf 7969876243231931924530) (lf 14563844233)) (node (lf 9224227824150620029098) (lf 837761893560385576) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778331) (lf 765693306889125908) (lf 778331) (lf 778331)) (node (lf 139105067180221) (lf 1099000919389798492) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1826959) (lf 981884785264377910) (lf 9003002015344788996178) (lf 1826959)) (node (lf 1663171) (lf 119858310889516) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 1004413778718703654) (lf 7047274535) (lf 7047274535)) (node (lf 3350935) (lf 7969876226739257507860) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355901063) (lf 3162443) (lf 134151559610406) (lf 13355901063)) (node (lf 90068884478223274941366282) (lf 8264916043329066860560) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15101206735) (lf 981884780365381686) (lf 15101206735) (lf 15101206735)) (node (lf 16040911055) (lf 1044932977064927282) (lf 16040911055) (lf 16040911055))) (node (node (lf 14026940553) (lf 3457393) (lf 108864805060676) (lf 14026940553)) (node (lf 33538930286629) (lf 963856087936040988) (lf 33538930286629) (lf 33538930286629)) (node (lf 1549291054346977364) (lf 1008926169741606996) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 16577781975) (lf 1098986074036666436) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698111123) (lf 837761900606865448) (lf 1098986069003108408) (lf 14698111123)) (node (lf 35738221977629) (lf 11274977320) (lf 35738221977629) (lf 35738221977629)) (node (lf 8302034753247350751392) (lf 1004413777510744084) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 1056879) (lf 118756383326216) (lf 1056879) (lf 1056879))) (node (node (lf 12953329809) (lf 13087801408) (lf 12953329809) (lf 12953329809)) (node (lf 118211393151111) (lf 11677368366) (lf 118211393151111) (lf 118211393151111)) (node (lf 13282160193960349040680) (lf 1004418177033715754) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3375389) (lf 11408850980) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 155659) (lf 3326251) (lf 936846584397053988) (lf 155659)) (node (lf 56628540153895) (lf 16912769148) (lf 56628540153895) (lf 56628540153895)) (node (lf 15906513099) (lf 100061195714612) (lf 15906513099) (lf 15906513099)) (node (lf 16040943819) (lf 13557555274) (lf 16040943819) (lf 16040943819))) (node (node (lf 1400971) (lf 3277139) (lf 111062083518506) (lf 1400971)) (node (lf 12684992683) (lf 8264979093723850162192) (lf 12684992683) (lf 12684992683)) (node (lf 133605361344659) (lf 123158187999296) (lf 133605361344659) (lf 133605361344659)) (node (lf 1085498367919587536) (lf 122609640030264) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 29139004465157) (lf 3506559) (lf 120960238452816) (lf 29139004465157)) (node (lf 100617327796375) (lf 10469670940) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956382669815962) (lf 14966390792) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255135803) (lf 1044946171204460618) (lf 8255135803) (lf 8255135803))) (node (node (lf 14832378013) (lf 981891932693938220) (lf 7969876248729490063420) (lf 14832378013)) (node (lf 1135012671898730668) (lf 783720898799976492) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1990891) (lf 6375800868) (lf 1990891) (lf 1990891)) (node (lf 1958079) (lf 9002758786880050085908) (lf 1958079) (lf 1958079)))) (node (node (node (lf 7158066364012550996100) (lf 3277113) (lf 1044938474622779428) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 138551552344148) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1941701) (lf 14362001460) (lf 1941701) (lf 1941701)) (node (lf 13429788191944845590572) (lf 15570821224) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1417361) (lf 3318163) (lf 103366038880306) (lf 1417361)) (node (lf 1071961176664260750) (lf 981863889644453904) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51133264076869) (lf 138552290541646) (lf 51133264076869) (lf 51133264076869)) (node (lf 16846315731) (lf 1004411581171810364) (lf 16846315731) (lf 16846315731))) (node (node (lf 1499287) (lf 927831143100301328) (lf 134155988795496) (lf 1499287)) (node (lf 94905178124558541550665770) (lf 9298167905236374257692) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101305051) (lf 945830694914506760) (lf 15101305051) (lf 15101305051)) (node (lf 68727329366077) (lf 1004421478253002834) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1319063) (lf 123156241842228) (lf 8117513256112264724548) (lf 1319063)) (node (lf 96718788228421268288241696) (lf 7084387488397454164012) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852564517) (lf 120952655151140) (lf 7852564517) (lf 7852564517)) (node (lf 17248952545) (lf 7969795161945964691476) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 2617319431) (lf 3178821) (lf 6936741474914936373286) (lf 2617319431)) (node (lf 127554691580040) (lf 7084252365015470014480) (lf 127554691580040) (lf 127554691580040)) (node (lf 8191291231262545068174) (lf 1080987063388209204) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1957999) (lf 882803389875388466) (lf 1957999) (lf 1957999))) (node (node (lf 11745222791) (lf 3178857) (lf 15838576696) (lf 11745222791)) (node (lf 1089973376418857106) (lf 8855193845887406506012) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 135804250415315) (lf 981897974504915022) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980549861) (lf 909834883244310596) (lf 16980549861) (lf 16980549861))) (node (node (lf 118757323341960) (lf 13087506460) (lf 9002983983354093436978) (lf 118757323341960)) (node (lf 1548349) (lf 1008898681950601256) (lf 1548349) (lf 1548349)) (node (lf 1827035) (lf 860285395295158292) (lf 1827035) (lf 1827035)) (node (lf 141304224653501) (lf 74770549080072) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 4362346525) (lf 864793393975787578) (lf 4362346525) (lf 4362346525)) (node (lf 1459212463387459588) (lf 8265069181109560524844) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16040927463) (lf 1099000915765919782) (lf 16040927463) (lf 16040927463)) (node (lf 3440907) (lf 8117504222524730900500) (lf 3440907) (lf 3440907)))) (node (node (node (lf 9740061023700435124228) (lf 3293515) (lf 7231970444888118886438) (lf 9740061023700435124228)) (node (lf 129205167038635) (lf 8043564121643404345360) (lf 129205167038635) (lf 129205167038635)) (node (lf 16175079633) (lf 105565599039546) (lf 16175079633) (lf 16175079633)) (node (lf 1974385) (lf 1098983324385181746) (lf 1974385) (lf 1974385))) (node (node (lf 5570207763) (lf 3277173) (lf 118760409858116) (lf 5570207763)) (node (lf 64325255864357) (lf 6863008536317934354460) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101272279) (lf 1135030259721961556) (lf 15101272279) (lf 15101272279)) (node (lf 16577896665) (lf 936857586962661446) (lf 16577896665) (lf 16577896665))) (node (node (lf 8043618171440365453450) (lf 981877088682983464) (lf 1098992666072973368) (lf 8043618171440365453450)) (node (lf 68723839311901) (lf 131952670539816) (lf 68723839311901) (lf 68723839311901)) (node (lf 843877) (lf 1004418175557320724) (lf 843877) (lf 843877)) (node (lf 974943) (lf 134149546344456) (lf 974943) (lf 974943))) (node (node (lf 303139) (lf 963875884313002048) (lf 303139) (lf 303139)) (node (lf 1035941177349128326) (lf 100067235512366) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175145191) (lf 1098983323848310826) (lf 16175145191) (lf 16175145191)) (node (lf 3522845) (lf 11945787428) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204357) (lf 3440943) (lf 1098976173398310948) (lf 1204357)) (node (lf 100617059377319) (lf 963883580894396494) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663173) (lf 963872580610506804) (lf 1663173) (lf 1663173)) (node (lf 15772246187) (lf 13960208464) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624369291) (lf 3424599) (lf 120957688315946) (lf 13624369291)) (node (lf 129754989961386) (lf 8265006115321614434320) (lf 129754989961386) (lf 129754989961386)) (node (lf 1089990970752647314) (lf 981890277923520576) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1990771) (lf 120952655151160) (lf 1990771) (lf 1990771))) (node (node (lf 10182981059645083369476) (lf 117658683621443) (lf 118761349382226) (lf 10182981059645083369476)) (node (lf 1107989974220161174) (lf 138548935098396) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332555816989) (lf 122604673761288) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980598971) (lf 1099000918181838922) (lf 16980598971) (lf 16980598971))) (node (node (lf 14832607389) (lf 1135001675037114412) (lf 7969903270327254335548) (lf 14832607389)) (node (lf 1135012671898615964) (lf 864785690750517292) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 1990819) (lf 107758515421220) (lf 1990819) (lf 1990819)) (node (lf 8658067553) (lf 103364025614356) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 4630585349) (lf 3440955) (lf 1098986069003108388) (lf 4630585349)) (node (lf 57727112241189) (lf 1135024764781297750) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535523139655) (lf 16912449588) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104127639725) (lf 15838576735) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1417373) (lf 3473761) (lf 120958225186866) (lf 1417373)) (node (lf 32439284441139) (lf 8265105194513416765456) (lf 32439284441139) (lf 32439284441139)) (node (lf 48933972254741) (lf 16107044948) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007157) (lf 1004418178241675324) (lf 2007157) (lf 2007157))) (node (node (lf 12282159239) (lf 981874338628845584) (lf 936846584397103154) (lf 12282159239)) (node (lf 103916399648923) (lf 7084324435803647606824) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103053766813) (lf 1044909887320743944) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792889672658419772) (lf 1062964968028889170) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1269911) (lf 138551552344116) (lf 9003002007648207601732) (lf 1269911)) (node (lf 1153027620231151776) (lf 105564659515436) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15638241477) (lf 129749620613156) (lf 15638241477) (lf 15638241477)) (node (lf 3187075) (lf 972858889278521364) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4765048839) (lf 3293509) (lf 103365233573926) (lf 4765048839)) (node (lf 1400875) (lf 6346436645261274316816) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 105565330604086) (lf 1712209) (lf 1712209)) (node (lf 7584210991) (lf 936853737799548978) (lf 7584210991) (lf 7584210991))) (node (node (lf 1187857) (lf 3178861) (lf 111063291478076) (lf 1187857)) (node (lf 31339638579221) (lf 6862972507520915324956) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804116164759) (lf 8043744299713359953998) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986896951) (lf 945863680263340100) (lf 7986896951) (lf 7986896951))) (node (node (lf 3959660571) (lf 963859940924637212) (lf 972880879511109688) (lf 3959660571)) (node (lf 68723839311931) (lf 7896026211044618059816) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332555800657) (lf 122605479067668) (lf 53332555800657) (lf 53332555800657)) (node (lf 139104127525053) (lf 747672308692598792) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 6510092321) (lf 102265520816186) (lf 6510092321) (lf 6510092321)) (node (lf 125357547602052) (lf 1135001672419541036) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040911047) (lf 105014769418282) (lf 16040911047) (lf 16040911047)) (node (lf 3490065) (lf 9002956945263654748180) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1188972292932182020) (lf 3457359) (lf 8707709970787567370278) (lf 1188972292932182020)) (node (lf 129205167022219) (lf 864770297587728400) (lf 129205167022219) (lf 129205167022219)) (node (lf 1080987069898670224) (lf 9298023806540972556346) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 13577312605488510992464) (lf 107764957872184) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10403094675) (lf 3449251) (lf 134153572876356) (lf 10403094675)) (node (lf 64325524299797) (lf 837755298235498524) (lf 64325524299797) (lf 64325524299797)) (node (lf 51133398278219) (lf 8855446079352376918102) (lf 51133398278219) (lf 51133398278219)) (node (lf 16443580633) (lf 1044943972181205062) (lf 16443580633) (lf 16443580633))) (node (node (lf 85837127663781805736280084) (lf 94568939159596) (lf 1098993765584617528) (lf 85837127663781805736280084)) (node (lf 68723570745373) (lf 8855364989270316662824) (lf 68723570745373) (lf 68723570745373)) (node (lf 942183) (lf 1044916484390510612) (lf 942183) (lf 942183)) (node (lf 2105591) (lf 1044909887320424456) (lf 2105591) (lf 2105591))) (node (node (lf 1368227) (lf 1135012670153392192) (lf 1368227) (lf 1368227)) (node (lf 50033081278475) (lf 113261375242286) (lf 50033081278475) (lf 50033081278475)) (node (lf 132506789388457) (lf 1564728) (lf 132506789388457) (lf 132506789388457)) (node (lf 3178789) (lf 13288128548) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204359) (lf 3195187) (lf 120952453529636) (lf 1204359)) (node (lf 127005875314855) (lf 1135020366734786638) (lf 127005875314855) (lf 127005875314855)) (node (lf 14832771269) (lf 12885426228) (lf 14832771269) (lf 14832771269)) (node (lf 62129722712109) (lf 14093639762) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 11611119755) (lf 3277145) (lf 6936777505910978658346) (lf 11611119755)) (node (lf 11142328850567594852366) (lf 9664364560) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327403610195) (lf 8265123235300205346880) (lf 64327403610195) (lf 64327403610195)) (node (lf 7986896979) (lf 129755190755384) (lf 7986896979) (lf 7986896979))) (node (node (lf 10537312389) (lf 756694357259911184) (lf 120960775323736) (lf 10537312389)) (node (lf 31339772813353) (lf 963856087936303132) (lf 31339772813353) (lf 31339772813353)) (node (lf 68725987057749) (lf 1004410478170505224) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846250171) (lf 990906280049344592) (lf 16846250171) (lf 16846250171))) (node (node (lf 778273) (lf 102265520603188) (lf 9002956967253887303740) (lf 778273)) (node (lf 516143) (lf 981879282806980652) (lf 516143) (lf 516143)) (node (lf 7315726437) (lf 111057050353700) (lf 7315726437) (lf 7315726437)) (node (lf 8657838145) (lf 118757188632596) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1122437) (lf 3350935) (lf 972892974139195428) (lf 1122437)) (node (lf 31338833158153) (lf 1135026963804553306) (lf 31338833158153) (lf 31338833158153)) (node (lf 131405666967751) (lf 119852807913524) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980517101) (lf 16376389748) (lf 16980517101) (lf 16980517101))) (node (node (lf 5301739535) (lf 3162467) (lf 13153894456) (lf 5301739535)) (node (lf 92487031319406406267060242) (lf 6346436651858344083484) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 64327672045589) (lf 131955757547606) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727329169461) (lf 1062954528037240892) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14563860629) (lf 756694358065217564) (lf 1098976173398360114) (lf 14563860629)) (node (lf 138001260109995) (lf 8264916056523206393896) (lf 138001260109995) (lf 138001260109995)) (node (lf 16980353181) (lf 1098983321566609416) (lf 16980353181) (lf 16980353181)) (node (lf 114852675792886373586534460) (lf 1044953867785855064) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1237135) (lf 13087719478) (lf 8560280156475442823248) (lf 1237135)) (node (lf 614467) (lf 9298023798844391161900) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 14966636582) (lf 1892455) (lf 1892455)) (node (lf 3285391) (lf 7748479269057321205780) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355786375) (lf 3227975) (lf 118758396592166) (lf 13355786375)) (node (lf 32438613270539) (lf 8264898028930557345808) (lf 32438613270539) (lf 32438613270539)) (node (lf 62128917192721) (lf 117659958689846) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194319) (lf 972875382422962226) (lf 16175194319) (lf 16175194319))) (node (node (lf 1225023081257508872) (lf 3342701) (lf 120958896275516) (lf 1225023081257508872)) (node (lf 64325524299827) (lf 837755296490618908) (lf 64325524299827) (lf 64325524299827)) (node (lf 9076798002144061472918) (lf 9298167932724164952142) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023639) (lf 990899676537126980) (lf 2023639) (lf 2023639))) (node (node (lf 10537361547) (lf 1080953531236483100) (lf 1098981670956531768) (lf 10537361547)) (node (lf 33539064438813) (lf 864783493069537320) (lf 33539064438813) (lf 33539064438813)) (node (lf 106390194929471083827036192) (lf 1004410478975811604) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 9445872513899808129212) (lf 103363220307976) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 15100813469) (lf 1008908582051905594) (lf 15100813469) (lf 15100813469)) (node (lf 12027736546106338197510) (lf 9298140892434703007788) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15503777959) (lf 909832139498405930) (lf 15503777959) (lf 15503777959)) (node (lf 3178773) (lf 801731996492808228) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11342520453) (lf 3211601) (lf 8707773021182350671910) (lf 11342520453)) (node (lf 8633913990596238000266) (lf 981863889644191760) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 63228026200147) (lf 927843783457488954) (lf 63228026200147) (lf 63228026200147)) (node (lf 132507192107241) (lf 122608834625592) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14161207443) (lf 3391869) (lf 129755660517446) (lf 14161207443)) (node (lf 31339772796967) (lf 9297996768450533867548) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357895706) (lf 9298240000213807661152) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140753999134936) (lf 1099000917913403462) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 10537361557) (lf 864785697394393132) (lf 1044956066809086008) (lf 10537361557)) (node (lf 103916399599773) (lf 1134999473396285480) (lf 103916399599773) (lf 103916399599773)) (node (lf 1925349) (lf 1099000914557960212) (lf 1925349) (lf 1925349)) (node (lf 2056439) (lf 9932406804) (lf 2056439) (lf 2056439))) (node (node (lf 88253503491431971867082756) (lf 1597524) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12175328519691862294538) (lf 123156980039726) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1925227) (lf 12617244732) (lf 1925227) (lf 1925227)) (node (lf 3309861) (lf 14496235556) (lf 3309861) (lf 3309861)))))))
set_option maxRecDepth 524288 in
private def p33248 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cb4800532b83020722994c03b07a54c9e94883d2913303bc840480991ee2022414c82911762262413c8f7104d4c9698e86c6a6471984346532183c203a298fc6c707a64c7642b88f09f1f03b48404f8b9f163e3a98dc1dd076d4c660f183b6a62f1f8c478531580c24c2c11553138bba175437e53118c6218ec2cd530f8f260aa40e443f380d2177c1f9530d83f61c5c38882d0a617033c065802e87a70eec1e953098b16008c1155307874a1b840978316a0f315143cf855a9f1b3e3424f84b9096a3f127e9c35526053e367c684ad09523f1a7c6cfd3098246b224ac3c909293e2e7c58f8d098241e27c5c4ad09523e2a982c36b260714849705301874e031c90052ff82ae05da97ec4ad235d4bee0b580c303914be60e888bd02ee1fbe42687eea5c3075c97052f782b61c3c23d84fca5eb07840a552f38e2e0d1a978d25f02e9157e2a2855e87af010c1eb52ef8cba196c2cd52ed874a04bc18952eb9f9646d425091b0a5d33f6c8db84ab238d4b9e3bb877f0eb142061dd803b022e4a441e944958d66125283ec7a30c821d6a7c7cf8f210212ac83e52e59afe3cec2558ee8a5c743dc7d384ab223912560828494a5c315143cf855b24aa0ec296fc58b004608b21a4c3a306914b760d681b70295203e41f880ea5b706d40e1814aa5b34b1c96bc1d9036e066296ac0fb092d4b4e96592cea5a34b44251849b20694b4681f84af20654b3e02e822ca59b153c2a88490a59717742ec8792a59309ac1a342bd83ea0af2963c1d902954b161e480fb09294b0e38b8348a58312f42559040a4931e8c92452bf8792125295ec5c500a217a495dc075257323543e5c8af0f954ade0f08150a56b04bc18c52b3878a174c1f752b183ee175411452af817a0a821a5c3a306954ab61d1871706954aae30b809904fd0ac61d382b0a5530e840ee83b4a54f168c2f452a5855a4a8e33486650b354a8626284e8879f0eec1e743b98f660ee294fc5a307a54a763bf87750e054a6e3ca8738a53304c426e529787461a94354834c901b0efc302880d04d307cc043826887ab16a41ea4857915e215a94ac1ad036e0542949d209022d1f8e45787e2a52321643f2c83f0fc94a3e0888176a51b1e9c3af528b88be0754944c0bd250f22dc3eac8e90faa036a942c657073e02f414f48e591fe2404472528387121e9c1db52818cae189433c527f8a8a1e6c22f855ca4fb079c1db527b877616a41e852358b4e00d491a51f58b4e47d293cc80b0fed207693487a10f25099e043826682a723e440e414f829e06bc0a95277820a1262185c39d061501c601b83d100e249d63e48850a4a30e649285273806e0f42162c02f23be0b1418b52719082204e4848812a4df22cc936c9010fd149ae0988150a4d31c4c388859aa4cf031c07452658c1e19b2115c1f70455498e1d087ad077149861d083b8a4bf068c06d525d8e2a14dc3af525b82b213fa92cc6570cf511462a980d308a1495e2a281d724a2157492ac849117322ec45c5253873a0c84928c1d70765493e02280f5005d4936387815b0661492e1d1871f2493196c3c952478a9e0e8c3908792a48b1acc08282cca4871a8c36e859aa44f15ec913862ea4830b9426080ed023148fe2d28204a47b172c02b83e0a4771fe43e4c8fb0f9148e60738082a46f1984348523583de48ce17a828b040d48c602880748f77214402887bb0f9201d2382c7170f251c0638287770e0148be3d18758a45b236c3fd522b8486080a914c7b7109d489e46b88f9117d48960ec814ca44702e40bf8189039148861e8862f243f214c46dc8f511b548760c680e501711efe3df88ef0d91486e375813b062d4866046921890cf219c47c884ea433022c90bc143027a072290ac5ad007613041ea52138d0a19fc3c95211895a03bc08c520f8b5e0be4103520d8dd604ec26e520b823248263fe87e191c21f82903c6ed0de61e4a902c4692407197c34852018cc20ac28ffc7150a1547f604780b88adb15342b646958de21be43c9468f8d1e1de434a51fb8c0218ba2bac5750bcd03d607b80f5039111463358450a3df0e9c15747638aa619ac22a47618ec21dd43b1501783f6405a003c007000647ba8fcc55308a1218e457886290b723e443347b78f6e216a405c8f9101547de42e8868a3d7180c8f551f58e5e18ba418c13103911f1e3e38830911f1efc44751f3800e00042e283dea3e317a4468c7bb11a11b062f485770d8121763dd885ca3df18041fe51ed90d623d444651eb91ae18ba406c3fd0f862032437c86711f2235a402c8fb10090aae1d382aa8f871f0c437480391f2200a8f4c3c307ad479e07d812081bf037c8f2c8b723c723a43ea51e1826a04e401751df826e04cc01751dd825a04ac01743b787420eda8edc71502c6142a8ecc0bd01b945de34885b30d25457e2a78469080611428a2c37b03ba0eda1d8c399076144fe07c82cca0630d64638501781f21aa4166500b83b204bc0a850098976128c8bb420383de080a16fc2df2012402c81882d522890b7e16f82eb05a60b9c80b5025a3b20bac1739006a0170b64177900aa013457c16fd02505be0bd48045025a04a0b6c89f51d99fe20bd4868515fa03244cc171915ea3af438c33890e0a3ab456c338915ca3a71df43bd91d180c201940e451cf808a04828e6c28905163f9a8e5c1d7075d) (ReplayFast.packedGroup 6 0x10ea9c7c1cf0a464e329aac7b125911f56390850e814f074422f927f26aa22dc0d187d48137029c04d802ea6a7055c29181d126a54e3622f934ca71704bc18b53498caa4d229c4c0bd270f0ec49add35b01b54e1638d8165058e0d329c1c26b23dd4e0639d89058fde24129bfc15b0e1e0cca9bec1790fd6036a9bdc05d04554de697b855ca4bf497c0bc53778cc21a2a9bac5d504554dce0f2856aa6e314e42b5480f83be203a9b7c1630a194db632a8438a6d7056428e93698e1613fa9b3c4030a194d96916862ea6ab07449aa53418e1a243c32b825911c6204c4199341053d4d8e475867a8ecf100c33ec16d0e42143233bc67d0ece19da9b0c1d10ab94d7e0e7935d8f3a0ec29adc7d710914d6606391eea6af1e7c1d85355a4fe4d4e9378178a6a318fc902534f818e4ce29a6c79f07624d2e92a855ca69302fc21c515f8192457a9a3c8e10cf54c7698e86ca91db212c476534583d211c42b55343a676157a9a0c1a306654cfe02d8082a67b0564385847b09f94cee45c88eaa67319848f753378cd647ba99ac65905414cce952867a8fd7478c3f5531f911e215298ac70b09f94c3e472873aa5f706fc0a852f78e764bce46688b2a5d749fc8f2d1e501b94b4e11e900287730e841dc480f8a7615aa3f8c80f0fe1016e02c805b03911f063e087dca593078c93040df88be037c93f52b583562312957c0db0cf24a963ec88eca53f197c22952818b5a4c7a939c0bf01b9496e7fa85ad200d495e2548f98a4a7238433c52498cc20ab241ec83d1179490608286b3059d48fe009801f024148e61d3930ea447011491142c5874a0b12910c3bb24411b062d086c0855f07dc157521d874a4ad2907c3a7254947660fb92d280e30eec03851cb83ee4c52488cf8d25d5243e3ca9280921b0e6492b490b8a9e4bea484c54725ed241e01b929e92031c4c924480d810e203247fc39f255d23ee1d392c887ab0eec1ea48f9877649ca133c60504cd23de2a3925a91eb00e490748ef83de48fa474c79f24a5239e01f921c917700ec92048af807e48e20ffc1ef03fd0ece1cc83b2853f0e7c14f4401877e1002452c1d323b115762a2855c87b70ef41ed43e1877a0f82186c39d061908560f8821485430e7c15043fd877e0ff2197c39b065d08160f78204840307bc100420783de081a15fc1f5057d0aee0fa82ba909b0e648e543af87320eba1d6c39907590eae1cc83aa87a30eec1e843cd87760f32242c3c109090f761de83dc87bf0ef41ef43e3877a0f8a240c3c1090112261e0848889070f0424144ff8a8e13fa21cc54b0871212e426884a907b213441e482b909a20aa3ecc84d0fb106ae45d81aa81e722ec07947ed91761fb243cc8bb10f120fe45d88a48faf22ec3eb4011907e0042400c83f10011f3641f87cc904720fc41147c1915e1f02442c8af11092246457889091c323a4473487791d221da40cc8e91031230647b88c08f8b23dc3e2482591ee209244bc8f7112d233648088fe914724044514835920220d2408c9011021230e48488c28f9f24243e748a192122282439c90910e520ce48488329197238447748ad91c222b244fc8e1113d20be470882e915723d4455488191ea2202435c8f510d5227647d889c90ff23ec43f482d91f620b23f9c8f90fe51ed647c87b4911323e44444773921a1dca464c9110ee5231e4858772918b243c3b948c3920e1dca2e6c8cd0b99230646485cc917f232c2e6457b918615ea3fac8c10af51fce45f857a8fe3231c2bd47dd918a15ea0d5c7f503551f6e3f981aa8f9f1fc40d540f38fba03ca3e2c7db01e502263e7808880231f1400847c18f8200423dec7bd00211ee63dc80108f6b1ed400847e983a215142ae88b312021fa40ab817711fe1c3439c88b1121220cc1728330a46707bc2d3923286630e6c198433387360cca27ec54709f9132e2a484ca8877152c21d43fb877e0fea1ffc3bf07fd0fe61df83f8890f0f04243455b8a8a156a2acc5450ab141e60eb9078a5bf0e8c97943d787860f5a8ffc54f23fd0ee60f583b8a59f07dc96752998aa24a62961c3a325854b561e492d4a4ff075493f52518f3e4942134c60504d149de3599276a42b0eec90a524d8736493291ec3bd247948061d39200a59b16dc8f451db8a6e476a156c3a705590ace1d382b288ab154c22a427983f209e213ec1f904f909ee0fc827a8a0f153c283440d878e103289fc1fb227d113e2a9844e889b154c22644538aa6114a18ac3a506290c661d2831886370e9418d4491879212421a6c3a306990d1e1d18346868b0e8c1a2422d83ee08b2114c1f7045108be0fb822e84ff07e413f42c983f60b22166c1fb059912661e4849889270f24249422783ee089a1f8c3c507e113862a884e089bf154426f44dd8aa21372189c3a506250c5e1d28316a28b0e8c8a242d183f60b42165c1fb05950b3e0fd82ce850307e414043ef878a0fba1f5c3c507d50fb61e283ec892f0f2424b44d98aa2136226dc55109b50ed61d083b48ad315342b4515f8cbe457a287c54f0a1d142e2a7850a8a13153c284450d8a9e14322b3c54d0acd15962a685648ad715342b543f3878a0fca955c3c925994a0e0fc92aa8b33166496f41dd83ba4a0a906c551241949160fd9244a4370e9490d53318b6a4c8a997c0e900c208aa157c227045a1764157532da00e)) (q (ReplayFast.packedGroup 6 0x52bc72355199dfa0b8c6f95517a7961792a8ac7f911a2532277ec3a3074a0e9c16582c90b12007c1174ee787460e9477394d71c9939461d183a51ca2535c77e5513811e0a02a88d4f9074a0e9c2df85c5045e0174690550f8f0a0e8c3c783a5074e0a0ca8685870c3208bc00e8278aa1b0e8c1d38283050e09ec6e854db8ffe215c47c47bb806a1eea75fc3a3074223bc10182e105b60a0c6bc94db1d7d542e1d183a70c2e0264140550990b21f3403a5507806a0b8c47755058c0a0ff2a81c7b50fee0812a80c485111e2182a7fc5a5279a23ba91dd23b00e953f691d8202a9f7152c06081aa912322443ff54f9874a0e9ca7bc5df00d208ba904c03905da4822a7ac587003a08baa79c5ab040e48b48fd54f18b8a0f6aa77c4cd29db017c1f854eb810e18141ff46c38ffa232c36154e987460e9408286b305a1539e02492cc8c57236c31554e58d2610a434654e387460e9ca6754e187460e9c9d954df8d3a03b4a6ec117262e1b1aa6dc191071953660e081b30295535e35482ca983b0d5460e54d58e4a1b42a69c049276153460c991ce95db1a9c3a886d095bf2b8456f835715d9533e0478278a413045c90488eea99b1714a65c05107c152f607794bca97700e4a5d54c98b8a4a9aa63c4cd2589531626694c38ba60fc2a60c6a101e21212a5fc041276152f601c85af29774a4c10254b98d8e52de46587fca96b01248f454b38b7a0f5aa58c69d0d8d52be3a9838ea95b2d341908c20a95716dc1eb54a98d4e4b52a53c77d0f161bf2a52c3a5074e528e02e8226a943195c33c549f88da4a7aa4ec39b0e1a230aa4dd49b183e0d5c609549b86ba0da463754998f3a525e0e99386953b525c54e8cab08ba2a8a54ec45f08b22a72a4bcaa5195a116c6645495807a0f34a49d39d040552460fc81f70559523e3d485fb0d191ab635886ac8e771c3439d516f9f6645bc17c901aa91b07340bc44758f5e07a423a856aa91707a423a87af0ad952260db850ea7a703049e954878eee1e1c34654278a2a1c2c3cb81d1277e0dd4a1343b583c60ed2a42c035047e16bc177948380ea520691d8204a8ff013c01b807524ea0f3aa3ec16d0e42142aa14c797285151ee3d586fea8f3030c062802ea7bf01f49ef547783ca4dc63d29370a8eb14e43d2864b07021d7aa39c1df0ad1474e3bc91d3056151c60ea845b27d951be36c8129061951b60f39262a76f0ddc12c93b6a8d7148c0bc5469904e20da5bfc52316fd519e11f9002a8cb16c41e952f786c64bdaa31d005048244b2a30cf5d219a090c7f8524f811e07e4927545f827613829bcc70b26f1517608180ff0391516e1d18161039151660b0834aa8af1dd438d871f22ee166aa2ac66b01a6114aa10c1292841514e1a9937f84b24dfaa28d2f305bd513e199944da8960ec29abc25906a61c3c0ad93570666512e41a8842a893023ca235401a8020f42a23c60d04f94f6e1c193daa88b075c9ab53a58a664e92a21c161258551060a38250a87f056428d928ea7031c3c9c053dd91864f7292fc1cd0fae1fb492f543d817e073422d9287277d4fa63cd81d527d11f6e3ed80daa87700fc05c54238cd6508aa1cc2ab037e0c6aa1bc61504fd50d6385873aa537147c94d543382660c4a43bc877116d50c618986e5059d50be15b924ca85b0adc19852f381f20b2294dd29b25e649faa15c13109bd50a62ad9427a5e61ce29bcc79726f150961e483c70a11508e06982b0a703096494293810665508636c830aa83f100ca0b541d8d7e04447ed52af8f2a073431292aea83704a436c92b4a833059c0e454178eea1de42869415837247e2a09c7770ef2502aa08c90502f14e0641a8814a5ef055c386938102f1494e312845f0f2e49fc97b88b70ed6494aa07c04523f9503602280b88fd3148c3f45409837214323e1c217055a0aac3c39408887310ec21c85c50f860ffaa05c217056250260df8318a80f177c03483f0a80b082c18f9054a80709ac99bc0d3266d50062f493ff91a221429fec5b523d14f461d193d0a7f7010402d802ea7f306e407453f786d64fba9b3c71526cd4fd63208690a7e704bc0a6534d83ae4d329f8c8a311654fbe1d881790fda21229f6c0bf01b54fae9ce83d2a7d3195405f92aea7cf444c1458ffaa7cb1e8c3209236a7071e049c1527d8f6249f29dac15727694f8e0ae815f005d4f860b281c8a76b0d8c9da53df80f200ba3edd1e30fb521d64518874a7bb238c33c53db82c24ab243dc0bd0fb321ec3ec80daa7b31ddc3bf875ea7af096484453d58dc61e4a9e9c65908714f4638d83490d5b1ab43c953cf8cb20a7a9e6c5e9279723443fc47dd909222e42af47c38f861f729e4c61505014f1e38f834aa78b02f432b92aea7870dbc3cc83b0a6a707349df836326a54f0605e80daa77f148c3cb855ca77b1e9c98c5259916e23848f188b1102602f432b925911fe08f406e538f86de4e3a9ddc25725094ee63c0834aa76f055c9dac70d06654ece306827aa76316f48f448318aa220c2407c7af101d4ebe3cc93ad87621cec4668842a757047c08e802ea6a31e8c9a853a984b20cca9d3c4ef24d54e9638a93a382c64d9a9a1d3430cf14bde3cd92f724fd4e862d8939f807a0f34102939d900221629cdc0bd04b2036c942939990261f429cbc1bf02954e560f28568a72709b430c53918182) (ReplayFast.packedGroup 6 0x4d1c4234e5d8aa2153c72e4e618d4e4aaa72ec0fb0925396e1e492768eaf1d5c0ca85409ca70be41024e4185ae045a6f7c05f07d914f63d2853d28e537a628a8b209bcb1c840b6834a9bbf1e6438593ac901f11bc4074dd783ee09326bec7a90e051c163d187049af34ffc2f34d63847617a26a9d45d257d353e3d593449a931e1c3454d3f866a0b3a100c5c5040131562e285e897e71baca2f4bf1807a081a2f2d31f07a5099628092d484c300f4a32420d841a380a12fc5af0d3a081415e81530fed08362f28d851a420832107c7cf108108361068d49097a13041074211839e4fba107ce3b1bae38a2106c20d1ba20a3ca71420d9be608446a48265041a084471d420d81da16c401e83bb000e07c41d183a70d3a4fac47a820505062fc4106820f04162fcc12f82610f81099617182e11af908462d8803d07460e846b182111a9e0f4c42c88011aa60a0c143838f0ea635e2108c087000e0e9c6ef8d3f05c203b41328bf117d216c401e83bb03e2082c108950297e30e8c1d283a718aa2fc412c8bac9a7f0e8c1d08d3f1cd1358e6f285b1007a394c6b182e11bd23c441438adc9bd30e8c1d08d3e9bcb379420e8e3484cb16c401e83bb050609926f2c5b1007a0a1c6ef8d4f27d6354a6eac0f11ba9354e2d8803d040e0b546a94ddf850e16c401e83bb1bbe0b84132c20704ca1fda6efc5b1007a0f4c42c8801040e0bb47204dd787460e840cb87550721375635084868bcb17946fe4d458ea20ae62dc86d084cb001c0f883a3074a0e9c6078c1517d20ae413245e59b0a34842f28e029a370bfc1924adda7d6081a2f2c3a30bca2b746a782db182a0ca46a24add87460e841798c1518420d4c1aa8b9b11bf02dc57245e595ba39046a784c11cde12ac72d86a7096e397425e8e6105e616c401e8007046608143fd87f911b6234446f82850bca1c943a88e690c5f180c31745e5800e1b4437b85b91cca39a42e385e50ce2109c72b48df9cde396c3538dd511be538c68d8e69050617fc2bf8e770da12b7600383a3074a0e8416d8ebf1a8a12ac26084bd1bae0bfc6048c0b15ba0d4c05b8b929baf237c2d8803d1bbe3a7c14582070ff6236c6eb4aed86ae2e5a46fc8df1bde37946f485b915d9375e3008dd69bbf377ca858e809bbf37a420d8dde9baf375c31787251a3615fc2c786d11c7535162d8803d1a8a538c46f8d1b050635e42ff857f0b1e081c3fd88db23ea18bca6a8d7c9d7f0b6c19483a3074a302400382ff1bed3a9630d82969cef1c943174ddd8fca045a6dec0fb239d2b761d183a507423024605835515b934fe3a9951a9a57174ca774d219a4236123efc7b50fbd348615a8d210b6216bc7734d219c0634846a494e91a56130417c921510aa232c363869b1c3934e6301862c9a5738ec1d183a529ad349625680ef252534861d183a525e5099610982650fe5346e1d183a72a25342e00382090495237e1d183a70c1a544a003c0071be63bf46de47bba45a18b2100c0512a71001e6c295330b4a001c3dd8201008e108c20b842d11be342c10187fb0ff2236c4688d211a363c0478f91fb0e5a4ec47944d21aa561eea46fc7bb082e108c2178201000e3614a9985a51b7a53e477c8eef1dd619c4300862d11be20041018231048652946904d0baa6636146de82310486342a68dc5c51a2319c42f3420184021eea682c0732572179a100c3cb040236123ddce030f76001c6c295330b4a341412194932a6934163dd80071b0a54cc2d28dbd1a0a080c1188d0ba94a3432682cd852a661694a8c47bb800e36146de83a5074e380c3dd94a500ba08c411785872a1a3614a9985a51a0a36f471a8d1107a24e7447747bb800e380c6de8283295e3614a9985a529f20f44427885b0f76348468582871a7210742148d251a56021c302843707f91eee42c88011b7a0a0ca5780071b0a54cc2d28d0529f2090c3dd88ef1bba34441438ebe800f361401e80071c06361401e82019b7a10bc20b950f2a59001e69f8d85006a00f4a9985a51b7a001c73b88651002080411894a5085e346a73bcdbd2a66361401a9511007a0004a7c842f1d8e10742148ecd2a723b42003cdbd1b0a00f401883a5074e001c02e822f0afa47a470140079b0a00d401e95331b7a53e468d8d211a72108c20b8d2b000e349269fcd85006a00f401882d505c639dc68d93b11a7d39de6c28dbd1cee5484a5f8ea4aa7310dc1ef553789e611daa9acd85006a0f42a99cd051c5d001e21b800723ee47caa98c5c50bcd54be8fb83fcaa5b380ca95c42f1c69548677e95211aa60b84720552185da5482a94c6a7257d549e1248150aa4b07040d981509a0b0e946de83a70baa08bc00992cd1c0636f41d283a7256209246868d850b620e946de83a72562092468285d5045e012c1188e50aa4754641024d05807a00dc682552185aa3bf46a7551f85de0812a8ec2032a331ffca8ac85707a1542630287f104d153d612280372a1152be1d183a5074e09eca7a82789f1f13047c74e4d807a54541024d95807208fca414d119dfa34446ca8e4d05aa39da688cd111b0939ce35392c49a230e8c1d095191a220b6c16a94a7295e39cca8dc295071d52be3a98e729ca354241e84e478ea61b42688cefd29f239bc7288e651c8e08c412194a51a21391e723803d2a2a080a723c3a307420a0ca708dd5050a))) (q (q (ReplayFast.packedGroup 6 0x168c9cf4d118b3e344212fc2e304bd4de628a9378a92b16c4a4a5209848a4822726c5a31c9936561768d94a7d311749f4546b83a251aa9a0c36126814e260e99388a83b1494a0e47e986ba1fa28ecd4a523b1536e2e794da9e5307547944add8b622b72731c5171cc5554e2d2955288fb00e423e53298b464ca2382c3a30e0955ce2d491faa9f70e7ca7d51d3819e474aab8c1d327814e360ea938ca67b146c99e55458b625512a33c13728cd48ae01a922aa8eb1c5ca3a53c3839e4f0a9dfc1d1277d4d9e2999366a74f07949d353a38a6a4e8a483c3bb120d099e0f9826691eb07bc47a484d8f3e21327a3c4671e8d51261499448a93f0324a4f51db8a9e476aab7d56f2ae2278c1aa8960aae30d5c1b78948aadf273c4fb8363129555b60fd81f9071e55ae1cb8161069955a62d188f89c7312b471c55678b5a0f4aab2c1950241557e07a8120aa57173c2e887929a3708cc16a8d1aaa4709ac6f24877811e022c8f7443b8aba21dc21d551599862a8422d8ca88d6b1e1c3c086b525dd542e307840ca9b7181c2d9859aa983175c1f741398f1e1e1c2a8813909be52b603181c8a8cf087418c5419848a519a559c0ed15653a6e003823704663a6a686c007046a34329fbc6ad059d4b962a980c9039120a609486d9063a0adc265882928414a1e455888ca4ef0d441aa8ae895cf0d441aa8ae6a417198c2cd4f478a5e100ca0f856b035a06c42868f338f0247e2794c0bd08be4a1c93f4f1783a21e7c9fb490d8f3e2432766c0bf08ba195421d4ec383d61ecc2b44add807a2b7275ec08f04fd3a8e3bc87810eb1242e0f0890b27be153ca0c4e998f5a4b22731c1591cc539b6272890927e21562731c1d102f1392e45e884b24a138e601c82f91d9936c678b8efd1be1362617c82e51b1534f63a983969a531314a604cd38322023c147940c801b00343c485e30ef61c0a623c551185d2ace01c920b0409003600689ab9c0e20862de8f2888ff52d46a6447d85da0812006d4bf2ac6003423f8d4d1c9636e4751824108fa0b541738e6d2a9a3b0a23fc00d1c7200ecab185a310420f4c427888910b603bc23f89ab086236c24d5c41d1b4213dc243857907f210dc2148da488ff54ac01d85a310420f4c42888d11cfe17a223ec5a31a9a392c6dc803d040a1ffc3e58147246234f2006c00d1bf609046c443bd99a633b422d8ab2801b558c2d1800d077a353401d83d310b220046c4820505da37ea1dec5a3077a0f3442c87cd028e342401b9230877b168c01e83d310b21f340a392311a1d0036ab188210946353402283bd001a11f423f8e9905aa0b9c731955f1d7911fe0228ef903265574722447d808a36446d88ef90326364c09082d301f2362a1dec037007a051c684400d8b460ef473f854f1a523ccc3db847d0fe600341f0847b135511f62a8854f08fa11fc6234f33909e0f42694c5a30bfe1804aa18da1040a536c0a38d28981f52b46074dcf80020f4a410cf331e8e20846e782ed1cf639842558e8e9b9f20847308f47007216946e784ab1d1e0904a914dcf9e66381a410cf331c0e3d1c01c85a51e660424ab185510a9e13049728dcf079249dc24992ab1ce203ac00f85890d2e0b8441082bd05fa08b41188e4c904354544104f479e663d1c6cc84c11b753d1e7a3945f9cc236a27a3cf3309563662799cf470b024aac2de842d1e653d1e216950b0212517c799d5651e8e12b47995565897e129c79d550b8aa2153ca858492aa1f15442a9950eaac715442a98e0d07e636faab0c3830eb9557e0c8955d81f20482aadc2430b4a0bb4904800b1b2955660c8940caaaf03bc2508116aaab12b43634e7f8b8a16fc73f555384860812a5bd4b70409554601c8116aa9f04240a64e7f9c1a15442a983ea9b8315442a98e7f07e63702a83c2432a0d540e047827c9c97392c2188e2c9c973534a818e4b083a384aaa6c0f92a9706448e74e4b885213dcaa5854d0a9e154c6598cc31952128c28f8ed5198e116431f8cc49c8b391416a82e71c95391673a82db1c89552e6a685b9296921963e68864aa93333c28f8cdca907013ca415547807a548aaa2c03d07a1550e2a785530122103206fc1d501bd55060c88396aa7f3b9c710553d9e2a13dc79c553b8a3a148c67348c98fde2322a9cd3ff254d54d634d86c6aa6718fc1cb552b848237ea3abc54d0a9e1d5aa90c437279d546e7888d9caa331c942a0522b8b4a48aa77cc1950a9a153c77c55118c1a09faa87cd8107e636726a2c6a91a8954360eb879f0766495483c52938aa2153c949550b802e47a2a81ce5d1c4153a62dd91e8a9ab128c70354bf9cc23882a49c60d0c9951fe2a68cb4a8bf16f41eb92da9bab13dc6ea53ef8d524fae07c82ce97e316c45f84d3f8d5234fa9e7c0570b960f7a766c69b1d9a48429d6c86707a94e1e300888d111e21ac42a83ff00060f529a3c1970eb54c5e30084f707f14a4e24992ab002e16048f44f2987ae534c96d4f1fa90248c2788c5510aa637ba3dfc7bf10a93c062c784989bbb377442c4b258a9a153c5928ceb0a2e33ba77ec54f0aa6026430b840c9df31d542a04eef8d520b3a775c01d01713b9e2a8854f1cb53b4611a947e9d9b4c5c3644ec788b6075405f93869d7f03049e74e9f88521d62740c1d11cd2157273bc4e7113a2142737c4730d2539a699d867a9ccb) (ReplayFast.packedGroup 6 0x3db41219004acaf2d945b6845916dd54165ae8b3906d62b1a476d35d11da595a98ec0872a092b2e2898aca8f834c741e8405780ae1f02b48c1f9052d5a3e8ee92f4913316b444c4f55847e3d52842c2872109420607784ab21014e765f8939d2a8941b625492809eef10b43ac4f598b5e44c27abcf57048208cc7ac4f579eae3dda7f0d06d1fc208f4810506d848608d4836568d8bb208aa7abc2371ead5a2e01b9280a4b7496c2d785b121ed01c60288070a08712ac82156898ce23db27c8c2871f2159fe84a828722454b4e9698f6b2cfe3d32969d68725a63f72b43c243046a418ab42cf6b04823d32b41c84f10b60ffab40d2e3095a1304876567f848608dc7aa46c98d361b22b3ec86707f959ee8198f81095a40dab3ccf6d1e9a59de1438f5a80df08d40375675996e329422c8cb4ace7444c14390908b9f173cb38c5b30bf959be84c90e1050a400a972d5b327f203a497296149fab0d547ea566d96ce2db42908ac680df013c037566b854a584a037c5ab006a01bab34d1dd02a101de03b88f8ac6707ecb19566780761304940563d8d6658f2a5ec4ad297959962d58204acb74734b2d5663a0064264143912cacc3422c1438ff4acbf3fdc143908cacbb2ec45808bb706be31ba8e6d1cd21360a14802565ba112438c1438ff29ccb1e74732935e9763596c1b583551761596e569835315e93f560ab82109f933f542548fc8acb313dc50243b38f3a0ecab2bc79d0cf1495e92b8f9c8cef4cec33b53438f364d0ab2ac1d72ca71e7c2af9255288959463ce86752c9f23b49ae44fd8e16056428e84fc907b4efc41e93b4ac9b01fc12a41a183420cc2643c45b190d2a6e54d837514ed592e9208bf2ac93015c10a564786b60d745854a4d86ce0d44526564589de0532b21c1d70abd59061a593eaa51b0e1c94646478c8e166ab19d633005d58fe12a824d00f608ba946c64b251958f60828496ac770e4414b56398b625472adcc0572b7110ee3cb843a94ab29541b4836f1495295652a8367150958de0f2856ca9fb53f403a563586b631bab19c78f0f1a03f4add56318b1a164c336562f8d520b32b16c0c9089d58ae3c0828f0692589ab14cc371866145461856278c220a02b12c5170a4232cab11c51b193d07a60f4856cac43175c1f542c5a8ce0b12af7c35106ce0da457f55b3835e57ba629c1d12b652bae629836f15d549d62d49274ac3f0d9c1a88aee95ab2b541b78bec95af0d9c1a88ad698372bf4575835518352bf61b3835115f92b6e1b3836915b5583e3c787810f1a1de4b07561d869a0e42b0dc9e7129e0d9c4d25619811a022c0e456178026005406a561580c60fbab09c61104f9123e247850aac2302540e4560fa59608ba9fcc1ad27f158360dc834cac1707e40fd89f12b42273aac9c63f2b255826091831aac0f184413d56058f021de43ad960388621d72a1cc1f903ee07eca1c548b89e6522ab00c9831302166aaffc5cf0bf957f607c94d0abf711bc2b655f983ee092aafbc1d508b6157aae7c51f2b9d57d6218868eabe716242c7866cabe353042704137862e0c5409b822aabdf06fc07455ed86ce2eda0bbc52502ed4a3e0ab835b251d57ae303864cabd307dc0fd8314abcf1844a8148c78a924cf438588a3118d482e333920aabcb1b343ac55e387920f1426c55e183f60f24359859aabbf2f2422c8bc0932726444c9859aabbb1c3c0ad84fcabb707e40fb8bbeabb313c426f55d788e64cbaaeac0d50391574e0e88a4eab8b137cae284d8aba3024c13e49058e1605640bbc739120a05da197c70d065d573e1b49078a65f4dec997536f8a6e4dbaae6c7d71075572e237868e827704ec18d44cb8252132a97cd2f90ab9572602f844eab8f14bc2b255c5826a125a3e4c1b706351ee63e487b8ab8714342838167257d57061b287dca6971e7c9a5884cab7f1e6c2af548188524c82037d48100dd56f62e294feaa6300f41e952b980a24ae4a9846738f3619cc2af55bb82020722adcc5cb07c556de0b68165092d56d609d8318ab3300f4102551d807a5472315c62b0ff53a8e0cb8ea2a8d70404acc417d82b25044a1a417b82f6066c0be48c98a8a2324a3555b185f256c2ad9c523277e49bc0be55b189822b723f4c7970fd130f61f780cf05552a0e00083d094c330f4541845b189d296e5308a5b14bf116452f55af80ca08b2431c08d10c556b62138568ab57065c21955a9889210caad3cebd06f647f2ad2c15f02d20e52ad1c5330eb156860b6834cab3f01a4115559d809e49d2acdc7792591566619b82ceab271e043bc95929dd7004c7755597869a0e3291ec3351d793f7e1728fde90c7061405c4807900e218c91e5595806e48823eec1d70fb950ae277942aab1f0784ac755938a721d6283cd07924aa21323eec79f0fba213295cd2b900e556460f39260ab1f11ac074558d804a02e2ac5d45d0931562610b921ca4eb00dc93a558780be4aca93ac07324ea23e2ac2c3d5243e55ca5dfc0c7055519ce45b88e10ce52ed6152866c975f2ebc1b4835117692ebe5d7835d177d560e06381db01d1560607e82cc80ef00dc42c87cd00ed55fe02f83ee9af335e41e8557d8c024882abdc2a504f555e60ae81069aa739846a95509877e5422a6fc2f129bd515e3c09456858b165416252218b524882abbc5a10d8d39b62898e6caaeb)) (q (ReplayFast.packedGroup 6 0x106c6cf401181ae213c42d97370b3a0044036951d20860a0c14382f901e6022620d8d6480232164400801105f223d431287c08023213c06b885b2e6e167401b88590f9a0044a428075046a02242bb92211aaa5d4414180f3aeaa02440478de0811320dc2a487b70a960f74400923303de054c1dd859d0ee21dbc3b681a5034e02241718bf1050e187c19987f305761734415830c811315243db854b07ba216cb9b859d2e9e0eecba881ef0ee21dbc0d281a703520a1c30f80890fe61ed407988be8023035c2a487b70a960f740f7859d006e5d3c3e683bb0ee21dbc0d281a7290a01d411a88c12ea20a0c30f87f30d3a1f1400880851aaa5d560c9940caea31674ba79751008a064c8f38e8ca44307bc42c8801109e0eec30182870fe62fc435d922085771a7417182baaea7167447c8d3b1a0e00f493d4e2b90aa22b47158d3b1a6a12ecba04e2b909e1edc2c0859d0a96152401b974f1c5612d425d84c11e7a3cc46ba94c72e563bd2715c855115a38dcba08e2a9e5b3cb471e5749828e35da796c59d1e5a213caa283cd242a12d4b85cd41028e36aa796c8891e5a12a4ba54f2dae92216cb9b85810b3a5c2c0a38265079a3cb442a4265896a12ec1324f2d915a227c2a4854509ce5d04132cf3d1e5a0994785570bae16361aba0c5470a8a5d02b85d7492e165c3c01e954510b220049198855115a1f940358547034a067c0d4854501b21f4c93697510c4a5d4c6a584c10a4e05e408a575385f2352aba8d54510b2200447a8d4aae935d24b85970f00d61dc40cf81a90ed219d447587d701b15d3e254974eae935d246da574f87a64c7cba5574d9e8a106c789574b8a8e152434d8480ae9316cc6db574789e253b2ba2c1471ab94a1e2a385490d361294ba2928709015d162a385450e5a12942935743812200baba0c72d0a4d5cfe0a38d60ae7b222444d573b81165ce604891f8ae6f152c2a3860107f101ce03987cd110d53c62a5854929e15cd6120847cae67227c2735731a63e5cbe2a3854901de120a454c85b11515cb607d802eae5701441ee570b8a961514aa2970b08c55c3e2a585452e1d5ca635082bcad7714fcb5d572789462b72b92c60107fd53d602794f499471954290845919455bb627896ecae471e6c2ae572188be117461d426783e6099a9a5c1d726955c7e36686cf24155c761d286e10f255c6e33096acae2f01a4b8b57198bea17bc2cd51d1a3a208bab8bc5df07dd50de37384de86770ceca1b57118cc24804b8882acae2b1ab41655713803a032c11692008d571abc3558792a08312ec2549040ae23032c13f570faa8a5c2c230570d8baa08b2b85c88110a55c262378692ae0f1a943518792ae0b07341bb8178ae071c5c1a6570183a60db41d856ff8f5248da99ac349020e1c8438d84909d2b030499a4e919d2a3a440e456fd8cb2082c47f56fb8dba1b6c2cd56f98cae23fa323c641291d18de31b8646a6231ea498886db0d9a1bf2b7bc12f03ca1b84983814d27de51eab7ac6e12b115bc63cd96f0ade71e843ac56f183aa117c2af56ef8f0a08340c981910ebd5bb636f84dead4b011c9665125a24a44ac25790f6a0c75a94831824104763f72b75c5db0f255b76a4d96dcadd3195432b8bf6adcf432c867872d21a15b96a0382b10cd658820afc11f023a0e9c98581c902be4eaab71d491005e4c2c02e82b0856707dc15956e18032008404156df83a60ec2b6ecc9306a231f2b6dc12f02955b662be96d7975e1132b6ac6a709215b4e875910f097a3e6a818d0312da62e6c1a88bb2ada70d941a98c14a0632ee48188c20ada35b3c5cc8bb706d22f32b67c983183e0db461b498386ca0dcc64949819302260c01741df8a76077cb66c4f30f5615a2b65c5892c295a6eb4d90f1225613047d056c9897a43b2b63c57d0b0e1932b62c08300b2017c22956c388ba5262b52d0cd2d4a3fc2b60c3eb175f0fc403191f895db2ebc5ca8aed17495afe02f8082ad7b43c488c84ab1f415aee1c5830b8c961d820d0c8451082209c41981a106155ae61c393bcad6f1e043ba868cad6b475c86c544f8f021dd4348429f8bea17bc934419d86a609643ce86572d6a0a7c0ce81a3289d5ad640a8813106a2104199819b26b95ace75f93d310f2206ab58c5f10bee49a2006c00d1c655abe0f284f30f5615b2b56c5fb2d571ea4349411b8b6212ac07794ba822b046c00281149d03174c2fe4ca38f363a025b1cac516c60d8c5ac4b878f361e5c6514b078a42144c5834b8197022e1c28e8acc9597148456556a99996323c1b78b12ad4f47744854e398b5e38e29abc1d726ad2ed63088bb4a72319649c8557b8c2255eaaa9c0352aa54dbe38a936eab6b1bacada559f8bbe567aa21c3832885418e83182332005173e33f85cead4b08dc82a56a3a43e0f3246cc62910fe2362b50c0e70d1d20264048844ad3f017ca60569d9ff62b74875491192223e3425b849d1fad5a0664c8b030a2e325aaa3c5d7088a55fa971c05d2d1913863c0878709c206dc28548ab9156214a821c5b12a8d3e2697190431f114b8e25484c11f091f062d6803b09821f0292bd68124ae4b8ab4dd69b1f4e12ec7cc569b897e12f487b56999ff6444411b905c8fe3176411442678c0a1fc41334bb58bb22ed27f0cfe11eb95a5e9708b6cabbf577c5e5569596ba24345b65693a25a) (q (ReplayFast.packedGroup 6 0x19c4b87426590b6213c434887f04ca55146da448b800616e471b44458f0e21f426e844511a90aee2a28f47140d000e00187ab08ae0aec00195c70e3100460b3802e8007152c2a28cab0e320aec00880030ee2150c0cf87690a8a115c44383c9117e122c503920b197a13541f285cd0b36102c22891f917fe06e40e280c90a1a1e4c55187a9199214a49b387ad191e5aa4b2896df0c36210430c8813277532f6905844d08a6102c0df94370b3522fe2a485451979221e38c84030a92151444387191c7a22fc67286bf189123560db81bf1e66143a443c7190576115c43e88870f0e1e04222948909b9221e22b8719110e06fc442488788ae0aec43e871909ba1dfc4418885880647e2441c1b9088e143a43ec4db09b206fc3c384528acb1e9429c856483d31eac0f44719834e0aec22b96370f56069a15dc5470a8a149c15d854909e233ca15dc8830a4e0aec00185490a8a21f444283c911aa221c67c8a430e31221e44182bb08ae374c29988869ba7149c44285490a8a133465e4d4783c24b9246ac5490a8a115c8fc844d037213349b38cf8910b220c15d852710fa115c44285450a66332a45fc457110a15242a2853319f121f643e85271c7a15242a286bf09e23122443c44d089e1e04a0448858a0e14243c094148fab05b43ea48838a4e15142a5854909e23362440c5330a0d21f629387c58a8a32d238cc48b2415173638c871d0b3511862d784a50e620bd436442bb88c20aec20185490a8a152c66c852788ae5aba230c4ed0a96151415d840319550eee0648452857713c42e641a78a8e1514661408989de339a008c0111c7a069c0448e04802310b400882bb034e38f42d0800307ae0eec69a42bb834e19c471e85a10006152c2a282bb0f8a118444188ad2e8212fc8f480491a810aee71e85a1034e19c4396888500060f5c20b8d26802338f40d380891dbe38f40d38089250e3b5c29382bb0ce2152c2a2801108c21624359888729de393c4008d1d2a0e365a293ce3d034e0224338854b0a8a21f42938ec890fb069c3388e3d0b42000c2a5854507ae118443e87b729e2348c3e28d9a8a4f53c442f888108c10eee3e28dae8577069c3388e250a9615142308883113e15242a284ea811319c42d082650c3e022443f8851242a23e445f841b0775069e71e85a11a8e149c77180891e82069c25d84c109523d146bd8f370576133477d94f101e65d3215dc0fb0a921514249852f1979069e2d08ee301123d042a4854508ae0f3442787b7111253c4ba58efb1e6e13342e681a70575149e6a38dd91c0a10742188e110a96151471e85a11bda0f34428887f08c219bc42a88ad109e216c001854708ae23541fc88c10bfe374c3268deb0e4a149a6f6c5a108ae12ec26084a91e1a35d479888d501e653c477a94c70b12163ca778dd31a6a37ac47c8867118103ce2a5854701e5378625d8f3c9bb338946a38e3d0b4202247024dd38a96151c75e95030cfa11446544d65808e47a26a3c42f1c6d32ee305859a994f220442f48d58b420a4c46a83d1109e216c4608dd291ab00f46c348bf9a4e22fc78548c18a96151c0438605080122fe0a38d6491535c2c68348858c025cdc437862890575cdc45497408f8b090c338854b0a8a118444288d50bd9187e2a585452e6e1184231c87f10d1000e001861f08c51ed62a585490a8a336432f876f8f521a2a30fc5b70b761dbc22b868f0ce2187a3b7c5bb1c6d187e2a585470a8a32b46648f47198914a62a385450a6a14ec6614463800616dc6da85bb1e92167471e854b0a8e1514023842d082e3d0c787872d2e6e21b4434885b115a21fc46b852908c647ec0b880d705060a1c8fe8dec810b0904a8f406d851647d2001c0031c0900462a585450ce24a1c2308ed710fa220c3db88ad29e25d0476484bf09623574a638eda800738f42ce801100da000c042803b0ede12ec04483cd109e187c444974a8edf16042ce8f451aea0994044887d10fe3cf43db885129e20f3477a84a9298e3cc2042c0030b3a5d3c04283d10c3f115c42788510f6e21fca7882651e6e3bec7a084cd0b9a0aee2198403057509962a585450ce21182042c5490a8a12d473b83d2800716742a585470776213c42c87b710b62004a78826507ea0fec1fc8003010a021c2bc8d870ede187c705476f85062fc417a82950526376230fc59d2e9e022470f8e250b0215fca6384cd0b9a19f413f8deb1a8e12ec17c92808b9b151c2a48cba877755141e684bb1b5d0996705859d0112384471283bb0b9a41041328da68b9b00f4ba78e1e8777151c2a484cd0576100c65d42bb8a961524653406d9c7a167403684a904cb5d2c44781a990aa0f32036c43100d903ce42f87b710d6213c1fd800307a101b671e80110a2216042ce854b0a92151407994f1011201b4260921510a221fc23086711e6e3d0477d84cd0922069e2978ce4811315242a284b51cee0f32036c5810b3a152c2a2806d079a214443f808881e716742a585470a8a217c3db888110d6213c23083d10ce2000c1fd974c80db16042a5854500da022623086711e6e35ec7a094c71df501b62c0859d0a96151c43e887f10b621441e8800307f60224132841b1e0e531c77640119c7a3cb471885b32ea6213c715885b002234ecb9b841b1a4d0046428887f109e216c2a585451c6e5cdc23184610022) (ReplayFast.packedGroup 6 0x4aa605b89889c0338040ef8a2a9c0327145179425144e145486f49c5a84a289c2ca802d1c022714166944313b21c3c9545729a8964932954c2b707920ed40ec942113da5b34511831d06a228ac36c81a1109938063d08595005a1b8495489ed260e0b3c38b94590ebe0a4ca24898906ca0764097935f1c0248e28ffceef248204048ff570f8dc20c5c0d79262ae1715f42c485ef12055bc63708315262604dab77c6af092157be0ec945a95bf0dbc56f4c1d95be57bc60e5037a06e459c1768fca97035084920930695972b2c5c056c38d56125ab53c2ed023559f622c8b64ac97074428b92f8ac8f01f4b5345db8bb61b7ca7656118c0e18243c955d5ac325752aecc5b90d4e1b42ae3c2ef05ce46929f0c2a327c25442addd2a30b3618348f753598f421c0a13ac2750cca4d625bbcb7708b62e1281ad035207e12ac7c355af85da12dc9d0551f8d4e125aa8ec7870ef21c0a8c9c6cd0d9e166a7e1d1931f7612d47e15193896e12e48c955078dbe137215dc7a9057550de3069436a9bb00ec1e854b78f461a4a835c5c720d552263bb87870d2551a63208296a86f544413d8093056150a688a910d096a43aa236c0c90cbe11b48fc542182621b7c27884dca82f18341498ebc91cb239433a5327825e56ba375d327022904ee375813aa82b42ec1708fa6a82354e4ab4540986ba0adca17946928414fc62e38d62a7db10f4b8b53d58bea5bea9e5d73310c121964329230a77708b4958806123dd4e6e2de86d0a6b7073c9ad83b2a6bf1b8490e535b90921f5c0e993eca6571484486531b86aa4d7a98cc15706c605e20bec51d02f94b96b25921aa51315fc2c786d095bf2b7caf7964715e5140628094a8a50f00ec6ee5281817e11749ad52338fae036a910c2b7226547d60069706a08315449ea4fb788de1a427aac45d11d93d1e34d80ef29b93cce07a8121027e4caa796d087215a0ca485e4ec180825cb2735c79902b214741084e69817e5b0a724c55d27e213fa71bc65f1c6311a434944098812570a715c2e5200d1ec63d895909b13350c6c48dba9c231fc495886929bdb15f42c486d08cef117c33b927e9bd709e404996109bb308cc11a8f5c9ba73d5482a4d598dc21c0a69cc6570f365bc422f8e689a035bc422f928899ef07349cd45038a06124265ec5870b1e0b3c09b4cbb81e25ca2642c78725c60c62635c5fb0d1d31262f985f90b3530268b1917109563eda159c1f905652c9e2fd8d7c94670e9409995bb14631b8418b4903a5de1a3246ac2d3181122fe21e958691471ea434848958082557c0c19216910f18dc3ad48838642082c82a405783e2015a43fc5510aa605aa43ec85311b634e23e2d67d2a891b262d794b70d911ed607784ad090f1a6c243477182ce041a3a5c5a5048648ac9e58c548e6b148c0e894288e335bc492a83b28cd3146448444d98dbe136229bc8a3112914a61d386690f250aee97786928007115cb57800282d7174c1f5401182d60042132c03f2e85069e3db83da82eb504439c40038006152c2a28caa8007000c22b85290b7216d434781a7080614dc294871908ae0aec2a28cc9000616e42de81a70eea1adc3b681a5033e1da4a0b85110e9632d41328ccb27463d0439a8ee31626240c25b87ed02e914a622b82bb034e14a4001941f0e961b4238ccf47034f115cb5781a68a530aec3d5852900061a9c15d87770a8e15242a28cf3253214de15d86f5000514a600186a705761de43ba84570806113444191f8857714a415d87c4881717342cd840b0a1914a615d85471e8e32ca15dc2bb00061adc3b685470a8606940cf87690a9215142938cf3146628c42948b271892044429b834f02ee33e438a971f0d9a1b3c3aa87712b8639cc2058d010e311dc638a971f0d9a1b3c3aa91ff2b8606ec2058719a4861e4a29bc5270a920aec2a28529164e312408880030a6e356438c93070e3b03e48e747198a8e15142a48cf318d6405c72482b7190a187e0b68721069114de1b39319193914a629382bb0a9215142a180030a8e33cc5198a3103b214dc67c8163189214a438c871d0da2187c1b4931b19391c762a485450d521a94983834918d632141ae82b71c911c6615d85270a8a15242a180030a8e33cc5198a3103b214dc294834f0c3e1b4435285450a92149c15d8547274633ca30fc0030a92151422b85bd0b7216d438c87b519ee187c79b84ab1dc514a60ec85470a8a152467981630006150c22b86a7092a4afc368930701fe15fc2dc85b50f6a33dc294872106920d34a2d837f01a6574229bc1630e2a5c7c367936f23b614dc2058e73248606643c98753082e5bba38cc0030a92151422b85bd0b7216d43da8cf70c3e3b8c6bd8ec11ce6065479b84a31e89187e3388e308a5315242a28c85189231ac16582b71cce19c4735448b9aca10ca225c5d329d90aee22b82bb0362112c0d384ed0ad9112e15d81c50a86000c2259707037e151422b84031e8e11341e283e509e21b7c3c984dd0e3a140c24584330b72281c2cd4265800616d42de867104ca3b82225c2bb037e1e1c22595d8891716f48f480190b350aee27882bb0a8e151422b9637198511161e385b919750aee22b88850576100c24542bb8006115c22286a70f0e578c33186670576166a245c0030b7a16d424582651d9e3b84338861e84cb0994b9b8f0f1b3e))))) (q (q (q (ReplayFast.packedGroup 6 0x28041e1802d004600a400d83a92ca60d3c5138981147228443d088810c96281473689d30e2e1d7c29f961a94730da44d24a27878624b40ea89c52ca60d944d2494fa3920f0c78f806b07925084500892d03a6229450481e52d5e5b3451387d11142077c297853913fe253c502933d1421289e22b83c31e3e01ac06e80bf1471229649681d3078627143cf855f1bb222dc4fd91e3144e22944cd4e4b92da472419189a49bb302fc22d91e52bed37567fd8e4d21d5374e6ec8dd2905b20b43fc4d018f021d7260ec6e106312b7e3cb855a948b00dc7284a3988ce27ea3eaca0108f61f52517c717070241f2334c4cb0a6e19a23dcc7b900e9132e23d84ca9457392cb2149c5925a116c22f89fb138a2832511d0871fe20a1c8674a1583aa34024dbc7972e024954afb491181024bd23f3c36325fd0f0e27187e71222138c1e190b5141124464888a00936319547aa43c7878a0f1c22b84592c5a27ea4d4d6391fe1264e7f89639217d263e0db814c92bb269418e89be92ab4a8426280f10d425cf4242491189ca27fa2c1c79d0cf50f0e4c78a01078624444d485950b060f244aa89b1132626dc4ff84b5093a1b448cf495592ba139429f895492bb14fc4ae49b1948a13945174993876a279c1b489b109ca264a4d4c53b129d264e1da89e706d226a21e1c98f122228ac60e8a2302e20f0c51c8992878700b41e1801b142a2b7c0908fba94730dbc29c8a38983b28ac4888c1d076a279c1b78539142130764888171136e27fc56fc02d00360f2456f4a2b82e2263c488802d00360f245008a2b136e27fc56fca15093a04847df4a2b94560ed44f38367135128ae27283b513ce0d9c4d84a1587860f2425084b7231926de1e183c507924634262918893270ed44f3498f89c61f9a488c91113fd250e11f93a0922300b41e1801b0792250cab28910928716542c19682904759fc7ff45e5837a1e4a2ccc03d0b62166215fc2bf219116662f28dd4857f14f414180290b220f1c1e4859905a60b5c16a902b1f0e40e481f92d101e21a84b9990452c923754449888d104621aca758fed04fe4724193831d057d16662cc89431ffe08cc82f49438b3208c415a80230b164c1c116481f8b6256622ccc9431e3e0f141e48fff222e43ec2d88e4d2b3244843fb815319760bf417f905f04921662402c2ff1976207c402936c931305841a244898a92151c244497986462b724a1c3c321dd24ce56f8c1c8a7b24cc1a78fff0b2a00b42c185910b160f1c51589430a7a0e0c1c5838926de14fc16789791326263c4f3914905aa41e42898988928716542c186d103be250c4db89a913623e3428f9733142928ae2ca802d0b06006c0908a2b0da23f1a515c01b005a04847e38fff12663c7c2ca802d004600a41e1801b078e1d4c3aa843301ce50ec1c082cf260e020c7b382312c71267674c83909287165401683c3078e250c17782d5229e46e48da82cf2a8a0c9c19a884f228e42aa4a1c595005a0f0c1e3899d22c60b3caa28327066a213c4058942933b44ec171917c928745ac13490a292673ffc1e18943231e551442c88531002236c4ce89330792466c1e391970786463c2ca802d0b06006c09086d11f821c9425595731312192c8d149338792466c1e1918f0b2a160c0b886d10a7e46842518932933b46941e1918f17e20bbc8ab4943934a2674515894306ce4722515cfff05ce452cb1c80af1455452e1e19162945728ac78f5149878e0f248a6914b09ee45224cecfff07860f1c8b8899d2356551442c880117e20b9c8b5517187860f248d6954510b220045f882e722e126767ff899d134a0b9c17a85950b0614fc368917c933b2674b2c83c32366551442c880117e20b9c8bc52d1805a0f0c00d83c925a240d4090819520895cce016801b2ac95cb601a85ab0f76080ab24c3c7079240e427b903ea28f202c1344fc79f1a27fa7b3c3c3134a165401689bf059a451c17182e1056e46d47e38f6713a52c9e3708b26a16b1eac9ca4f678b2a00b42c1801b0da2510c0904f1f9ffe3d9c1e183c52c9208c4877803721f60f242d890c91e3e2fcc50083c9222e165401689a505aa42d416783270faa11ec4ff4f1f937e472418e8f1ead071d54368564992da3ffc11f90c891f316a447c55e38b62080aa12d22907a54ed63bf87750dfd4db62e596489fb3021c30296829f1b0f0c1e48f8d236a3f6425591c4a5ef1bf43bf875aa55314fc9ec491189c624424e2c469078a0f1c4e247d5878e0f244e987d514091cee312873aa3933a644f3504b8cc2190ca475015a096405416c901e91ef06c499c4875a6da21d447b47e78dbe578a35cc46f2d5d099e08886bf02ed05d61b181570e1a0e6c3ca865508ba02fc2a5852526324bdc0ba87e70c4620cc43988c30d724ed49b68ecd0b92099a8e1c1e50a725b32700c1e52d9913b636f84ed2bc528ae11880230036020a440c3c707921c544404a278cd60f141e380d308a928561e183c913b127b60a3870093b3470c8d984a92391271632f844c933b058ca12493392aa27140b18a2702c227640dc81df14560ed44f689330f3e38044ce8a1508b602dc4c48353292d26761e283c708aa19ac4ce935725514e66a3893991d7d38061e283c7017a02fc7004933815a24ca3b1c0d30ec527164e289a89c0328543b1899c938b27145178e0106e6) (ReplayFast.packedGroup 6 0x26640fb81f9177e02ea4d8c9b1138225f41b8894893830d641ad8940936325dc4cf835f128924d609896ec898f1e6c32a933328e10e76141839b804e0ace00c80b882eb131c49a40bb93320e6c0ba80bb140611da05dc999142602ecaed89b1142e116c501893a8177284c4cc82b303f607dc0fc95db2922492415587870c9e1de43c0893b017606e4a1c834d2592249c3cd81f91252075c1ce892106a642447fd828711d90e7649481d7124e24942a289c1073a283449e8923063a4d2c508c51f126128361c58923123a0c749a589db8a4224c21cec39d03f607dc0fc9141214e283483949c1816e276a159c99905662794acd94908567284c0ea854513320e6c0fb81f90566286451294452502524415587870c9e02eca1c8a111381289615981fb03f228868598329212128665018a0a8567266450982b303f607dc0fc949124920aac3c0960d13c1285e1cd81f703f2492450e42b383aa0e6c0fd82b3269a511494089d5067a286428b851512a2510c50f42b3873607e41a782b313aa285c4be82970c364fa250bc1f927d20a241458fea942705d44cc839b1436280c52086550a9607ec0fb81f92bb65244155893913621e1c3bc8781017606e4a1c834d1392277c50892c913e528461ce81fb03ee07e43ce81d32166424482e8a0d865628261968303060a4ad2501c1f703f24922500d703071927fe369831a93f71e64b8049b182ea26641cd89fb136224e24fdc17513320e6c22f845d143527be807901b05ae3e0a4edc929124e0d5448e49c3a71a4d344d8c459125d255e3af80ad0719246648c8a3b12b6146c51449199232256428989529233145c2908a24922f0d5c4be48c7918e25041aa897c918f0d4c1b58948914f25fc4fb8361139d0ace0fd81f9068a0d1c0dc878105651fbe4d089b506ae267a334c1d31361132e1ab96de8737034c33582b282eb077c4cc949103f207dc15581b103721e043bc94230b2e00ac013859302ea1034297850b0ad213bc95f41759332576c495899929221de40fc81f7055606c41cd8781037215a4271850d0f0e50e40fd834d02ea25344de86d9140627f44e884cb0a3614de29b890882eb2664a4881f7284607e415581b10ef20e6c2b58781037200840df85970056143424b89ff1442255c0e6899903ee07e49248a35122e07ec15581b929221e041a689db2846285c22b80bb2bb6009c00c80b908520a0c14b8175069e28dca4c928d13dd0e6e4cc95db292207dca1181f924920aac0d88787287207ec0dc8781069a06fc3bc85970056008401380190a2227ec271856126e214bc24b89ff1402282405c843105060a5c1a7839b144228dc4ed891712ae1fbc51a439b933252440fb81f924920aac3c3943903f606e43c0834d0c9e0e6c4ee88c712910e6e141854b133252440fb81f924920aac05d878728720e6c3348961148e27340e6815708ba04a43ed46698736152c4cc94910f0e50e40fc81f7055602ec32792490e1a19a45128a2d12a6270c0ad8795039a506a334c99929221e1ca1c81f703f24924334891912b228f43f7c1cd02e919a6484866902b6229c4a387ef2919282649e8925124e24dc49886691269280650f89c11426285c4ea86691431231e4dc89d713c2278c1ce86d90f2a231a334c6d90cd127fe3c395f093f7109c2b6417d83f20a5c30d817c93cf07ec8d4902d05c6450a4e2c1fb03f20e0496f49bf83f607e41bf8988934b0e1c0fc94688e7f07e432582968e771e5439d433d82da0cf239ec73f0eca1cf24cdc5d504924b3a4c0c4cd280d25b61a48345129f1854a81492d8dde1bd43c946898d021a24b83491199962c4c28e8cc291d3198464248a58b62168c80148818f0e1de437d48178dba17823eac01b0e361c7cb8c47058c0656522cac4b5093e46ba2c8c4b1095e126c8d8458b8a3614942908cfc878f197cb5543c58f5238c21e1c1d1039e073454b433d83f607e4390834c857f073c0e68928805b006c0df80cd01a20544760814c8037006c3ea82be8037472400d802d0e090afe1e1894f219100b61e389c48053117c9e240238bf6093200dc2bf078a0cf4011858b141a17ec00d822f09e64d5450489e704a601ac04088a480370f1450689a5129e0f0c01680230052006c8e4971b08ae16444c095c108de28222c8ca0d20960f12276c7a926450afe19e8595005a0b341e182bf129e44ea1e2ca0d0b2225b4011833d0b1608b4440894f078a26fc496949f260227ec4cd80c10cb2082c15088171026209c420946f11d228042768a089103279c3d8892c8b2316448e483c30036008c06b80831e3e22943eac4f3141116462c883c300d63c7c2798a09138a4724382c94f078614f22c8c33d141a1ea4ac889e70046162c116930112da26fc441899a8a7b1e7c51543c9851e0cea19ec94f0786008c014859100364c1c9af812f141a0f2478f853d164e020c141930903c24d3c063827f067a3a421e4c6e1260e4d7c8e483c507922fcc4a783c30b2a00b427988812612198450489ff059e269419395cf0faa28447478704910317ec440814704a9220609791c91222220251cc643052d289e12485fc940b1b64265447188e25aba4e9c45508ed2576290928e929f392c4a7946d13ce00b400d81e101022574b6d80ad0241253e8e48881925a253c2798a0903aa27144ff83c92842)) (q (ReplayFast.packedGroup 6 0x6740be864b2d2206760ce81fb03f205f496f80bb03ee096c4be89411322055c0e8828d101a415c196829d05360c144bd825d277a25fa182c2b712ed0a360fd81f902fa4b7c4d8425d8a8a02ec1cf81fb03ee1e7ca228849108206ac47288c284b706740fd81f902fa4b7c05d825913be07ec0fc817d25be02ec12c825b04ba26c40fc965b03f605f496f8ff3083a10bc31f842921ae434c4f090d908b21f120cec17d277a0a340fd81f902fa4b7c182819d12fd0c1639f817c851b0a0c0fd81f902fa4b7c4d884fe833b231c844417d804e00640be8283051a02e40ce85111a9e0a340ce8305101605f405d839d1292148c4ef44ff83f24222146c0bb02fa0a341cec25903f2229c844428d82fa0c14405819d050616142c987c90c9a203c4ef851f13ad06760be81f912ca0ed4182828d139e0674453880b21be14ec29a89df13ba075c6ef428d914e05f405d81f90fdd067618288a702fa02ec0fc819d27ae25220cec19d060a229c405817d076a02ec14689cf04b2055c9db883b107220cc3f6881911fa5c1439d892913ea457c75f89e8851b067418288a7101605f405d93c31092210442187ed102620cc40893b7051a0e74143817b205a14bc21689df13ae409c25b92e0873b05f405d880b278621044218833276e233427f88a710161cf435b830513ce267a146c305114e05f405d81f921523afc4ea828d060a202c0be8283004e006431289e10172106c236419d860a229c405817d076a067446483b502fa202c4538305033a02ec0fc839d139e1fbe12c90a909ff10c43e4419d8176252c4ac89490e160964a29815b033a20ec41c883312be20fc40c884109fe3afc3f783f508da2542464c9f113ba1e647ea439d82b2229c405879904210c161ce81fb03f20d1c3ba834502c20cf440583050a224d14238c9530a462322182c1fb03f20d140b0817d073a0c14405879902aa0d1c38388a7042211c44b2c61b2cb511c69d781d708e2256a1cec17d03f607e41a281610739254e4ac851512b5232628e8a3a860b0c143e4ca1302f90c160fd81f9068a05841da894b10160cf44f8851d0f9226ec0d68155068e1dd438388a701760e7c0fb8431085215ac8a190a920ea27cc182829d0f2e2322453c80b02fa0a0c1da81fb03f20db41bb88a71312252a405c17d076a07ec0fc89f710160d4c1b589e313122582405c17d01760ed44fb81fb03f2254c12c89e3067a0d143e48161147e05544e689610a8e073c4da831d101621241d5495383f607dc0fc904f213e428417f92ed1399251e50189b8927f21243eb95710175245e383870b0e1a582a183c351060d202e05d839f03f607dc0fc831d226641a48508303053606aa3f7c7992dbe4f0c48e4307863a48820bec17d04d3165c2c285930b1a58020bec17d076a07ec0fb81f9052e092c6eb8917060e09a404085fb016e55bc20e8429068e0d14b578781037247e454e90c4860f0ed43e4880a84d3245c134830706d20c744e64307876a09a448b89b50fde26fc183491782fa07e414b81f7085e08c40fd80210b1a203485e8ff305aa415c86982ff17e21fdc401936d21aa0fc409d89bc860f0da41b7894484d305f41da897f060e0ed44fb8917139e0cf44f8893f03f20a5c30d8dd70bc617ec134493f8a3a02dc4a54917876a07ec0fb891725da26ea48bc3b5101a0adc4d0480d83f642ba265c0031d650c1e1da897f10160ed44bf89f7137e252c1ba89a082fb0ed40be830713ee25fc4e784cb06ba2682265c3b512d202bc2654307901a02bc05d830702fa0ed40fb8997122e415c105935f12f52036183817d076a20344cb897d1242245c3cc81d32dbe37fc49f480d876a202c265c02103ee006482b8ff3046a020c7af430782fa02ec1cf81fb03ee07e44ba896312ce20343cc80af123e415c6ff9089215e02f40e984cb053a0cac42488410356527409183070da60c6c4b24269817627d44f8865704d1245e48b897e927f212442080bb073e07ec0fb81f920ae4224857820b053a0a6c195897b293a06ac472c6d32c1120364ba835712cd202e05b956e875b02dc4a442698f2a23920bec17d12ea1f244e681fb03f20d140b089610176082c1da89f703ee415c1b389b482fb07ec0fc834502c20ed40be826912960da44a2426981760ed40fd81f9068a05840be83ad0f922034105833d06de0dd44f8851d127e07dc134843120c109a619381f703f23f948289083083641fc134880b0fee10b45f8907a927f0ed41b7897f03f23a92406c9bb06de251a1d6c96906de24fa0bec3b5017620341d6820b02fa258a406c1fb03f20d140b087c9067a26ec4e38e6b128d0eb60fb81fb03f20d140b0833d076a285c0be83ad063e41a20bec1fb03f20d140b0833d12d225bc49f8799039e05f21d6c3b5064e0cf40fd81f9068a05840fb904f02aa02ec50c894b12b21e6419083ad1092210441f88131d2a254c406936892a714644a94a1983ee3f8c0fc904f064e286483b8a2520ea1064215907120de09a493c8bf0944b07dc7f181fb03f20d140d683470eea0cf428885230a4a147451d8add0ad610848374a19876a0cf40fd81f9068a05847528a1792fe263473589408f9307ec0fb81f9068e0d143bf87c8942707e4b2d4a0d8c3600a2472c8e52869280e0fd81f725d927062c2858d0bf926660fc8a388177) (q (ReplayFast.packedGroup 6 0x27a44d080db0fb64e643e887d304c6204c439926d1d2a4f4c0b98e6300a6043c08587bc8b270d74503439ba6aa252a197d3531369066e4d289230fd224f20bac39b027705f42c98389141e05f42c9837b070a282c1ae80bb069e05d409d8a1b1322277c4d782591d7e205441a832f056e280c4e4413b82fa0dec1c289d113f21c343cb854501760e7c0fd81f70cb2066c40d88c51d7e09643b9898b027625ecb7e802312c51dce36c8a0312f5066e3eb947082eb05f41a780bb073e07ec0fb892f1272248449389230a9619643cb870d04b23afc40d8815103222e443c88350ee64e4419793a9056e066c492855f027605d22c9c35d02fa0d3c05d8593125e24e44949445269a212443c93d307ea24ec508893c927705f405d838307164dbc493892126ae24da2c9c17d0176164c3d987eb1486286c1c1838b13be264412c96b31d7e0fd440a936f106a514c51d47eb817605f41a7879f27111ece0be834f017627a44fb83830716273c4bf82592d663afc1fa881526de20d49bf89f08b27281c4f2879702fa0d3c9c480ba86bb009c05d8299004203540ef86b92c6228748e18a471276257c0e6854b017602f42a6839f0b2e00ac0138593136625141d081eb0f661fac4f08157132a28f40b787230392048c0d5883b06ba5c744e5499583d60e844d98a470a9a05f42cb8585003214bc76186d1145a3ccca0e47bd8f7a21aca7547eb839a05f405d833d06f228f44ca81590a3a5c143f593c0928b291c49d80bb02fa0d3c4fa879927111a6605d86590a9625140e689b502fa0d3c1cf8397072226841418327067a1e649e189ad10922104421870b0a3a377c41f88791026230c46687390b4e4dac9c88ebf0b921a640f94f5583ee0934b704f2583be24e2791d341124d3c869a089de9e3f05f41a780bb125227c419589ce9c8f16e47234f1d8b6a1b4278ccc2f186613946164f038b661932033c0672959185e3cd93608133026430b827c9de307640cc4ed384124b2c2ea800c9d8303440174eb386d64d32752d59f08a25c5a724c15903a23922744c45f03aa4baa52fc45d14bd39ae000800b022d396601e823f2476207a728c5f50faa17340b74e4d8d1a392e3c387790df938c62729654900f201c9b64a278baa07dc2da86f3240e5c1c432c6150b3517b62ea8a268bd700dc43294cc8baf17b42b785ea8a6f175cb7542bb8a6e281200dc01b057538ae00d96469c33006cadd4dff8036464a31bc01b0c6d376600d970a9b67006c9ea4da380363b02624c01b1891099600d8264910f006c443440b8036102a2e6c01b0b99240e00d89028023006c0084d8d80365b8a6b4c01b27c5354e00d96b0853f006c14f4d4f80364c42696c01b2df5057e00d815e9a1b006cb8f4c8580365c625f8c01b2cd12e1e00d968e952f006cb194a418036482a485c01b12151ad600d86b49473006ca6d4a3780364f7a51ac01b28f128ae00d93aa9453006c9274a2580364a8a50cc01b28ad285e00d93fa8137006c04d4a138036472a506c01b25dd282600d920e903b006c40e49ff8036490a4f3c01b24d1277600d91de939b006c8ee49c780364782017c01b005d166e00d859a86bb0d74a1749bf9c563fba4dcc17d138a0e2c4a449b183f607dc17c8fde933f07dc8314999800e36cc11d8d8c932f1e0434945e5837617924aec1d112b9165625885948b33128c2cc45838cae160a499c3a9126526261b78e6a92cb001c8fa471983ae1c62042c5a501092566b438f568767023c1d942c58b2e0b124a9d56d02f9251e01e95e292831e7cb2145038d5e140a49fcd0d1b0924162d2973491ff13ccb7b48fd8f3e2e1a1e4c08f079123960018d689193000c70c48c780063b4a453c0031a5920e60018f229023000c790480d80063962405c0031d111fbe0018da28f93000c79247c580063c0a39fc0031e311cf60018ef08e77000c78e462980360a6405d930a8a77074497c44ff8a3a24121d9d62b2bcd0b1637282c4875b0a3cad3439d8d4e354a0f9c1f32a110d666e98fdd1fe208e47a6432d83f20c0eb398ffa85370b8485b425d84b227420cec5a90c5105f605d81f904ba0e749eb829b073a09740ce817d01760e7c0fd81f70a7e02dc31f8359075a4f642a3815b0766248405e81d5065a261432c845b28e21f6c3e88123102620cc18d88ff249a0c0c4bd432d85364d440be429b876606740be81dd05350cae0ad9380853707e414d825d101a13fc1ce80bb073e07ec0fb81f9124226544bf80bd0cae074c3ce935d2112415c6ff884106560cb43e78a091186048c4ff897a89ff0e7412e80bb03f24f5a12ec25d076702b40ce439d83f607e40be92df13a10a7606491f884bb09741ce829d06a60d444cc897686b305f43d1819d016e18fc92e898c853b0a741ce825d133225fc1ac89a0875b067405b880f13210e760fd81f902fa4b7c12e839d12fa18fcb2d439d833a05c40fd81f902fa4b7c1d6425d833a05f40ee825c853b05f40ee819c84bb0a7427f825d09fe07ec0fc817d25be249c4f0899f13be074c22f893f07660c744a3425d817607e41a98351135e248c4bb89b304ba0e7227fc19d03f607e40be92df139e26841ac80b712fd0e760eb8a0d052d0c160888930833b067414ed1c302f90a6e14b864b02f90a36a229271054109763cd89b284b7273c0ab894a833b) (ReplayFast.packedGroup 6 0x7ec0fb802880a707ec015d0d11fe20b8c8564019805600642fd8f552bf1009e0e6937c80333a640fd802103ee0064013808300a64bb409189ba804f009c015891f12d21adc0be834f00aa25d43d487992dbe210c46692050c361cdc385870d12de0cf44b3405582fa1d4c3a692048057165c2c286d102fa01543aa802b0b0a006409d812123d205cc48c817d0e9a1d143a98755004e154c2cb820d080610ccae186df0f2610fc49a417383f63e8414d9000827705f43aa8e0080ab05f43a687530eaa015409d84f328e504ee505813b02fa0e0c1c58389004e0d3c05d81750f364e949c48f1f12fd04ee0be838b071224e4494892112761044196410b8f3619ea02ac45700aa165c2c281f70da2159437b8f5525a6375c4b5405588ae009c02a810b0cbe5ab2085ca0b1256117c503405583f607dc02a810b133e1bb418a81231396249422f89c8824702ec0fb9404821725cc48f845f12e1015622b802703ee006432f96c506b225aa029c1f71ba60c8c7f84029a0a63f741719066804f00a45058053004e24ac40789f908b6281a029c94d134627f40158019022204840fd8f7f1f260b547ca4029804e24ac22e89f8804f05f41a780bb00a6009c02a80bd00ae5264014405783aa21ea014c05300520154085802726923b3402b80bb1e52075427c84fb28e2048c8f188b72b7d048e0ea80bb017a1e6c2a28657073e51c426387db0fa2178c26488131186267c1508309100d015e02a80530052042c9a48027017602f43cd865700ae206c47592850542528433d85c70bc6167c0b9410f8c5e21bca75410b82fa02ec50f89e9070e0e241be898512a233dc4ea405783aa02ec05e923280ab00a4013817d017624bc49e805512520e241c3837d123a2484493892304b23afc40d87ed12ba24c202ac029127a24bc01380bb00a6195c0be834f138651140eb88ed109221044238879102623849e98ebf0b060fd42cf893b123a04ec28b892729d6096442d91ea8053014c013817d069e00a402a8a111385015605d8929021624749df88b711c2243c490805512461fa4493402980a6009c3cd80bb03aa015c014810f0176148c794410f8c4a02ec32b80bd0f36043c0919363017602f40ea87d9017602f432b812310360a84942861d0c461e6c2a2839f03da4d2476683bf010e07ac11e94711e521f4428a8729118610e436b86d5100d07ae05d881b250a4d2405e86570542171c2f186231d1214540b9c99f29d647c4434412383aa48ca087c17d12a227a41c2898480af02ec02b8052804f02ec029817d069e043c05e802703d605ca013c123004e014c0f5817d0176290c4ad838506f63c844c841eb804e077c4a64123804e05f40918389129905d605d80bd02fa0d3c0b9d49913e5048e0878027129a1c9405d80bd00a605f41a794990f65043e0138f251239042e0be80bb070a0dec7918920804f02ec14c80530cde58c432b802700420354087810b125e24e4493817502e624f43ca83b902ae02ec060854b02fa0d3c0fd81f7057e24a41d88849108253ec409949d02460a843698309063624920b9c92102ae05f41a78387057e24a4491879d07620c1442487ed02e505d60ab854d0176195c0be834f2682096449e96b31d7e1e941fa8815102620d442088e306664c6c3b287070e1e24a433c8937074207ac30d85310a0e1e4c7618759099e0e72085c053021e042c0e680bb017a036c3e88813250a02ec12e8268821705f40ba838700a6042c4f241759d3205d20cdcfa71f260b8c7bf4175821e05c41c8817c821f043c0ba89c5141d05d60138171056504ee0b8817d004e006449e83810171043e0878923021e1c940b880bb00a6195c05e92af12ee05f41bc8699134d043e0298795067a0c9c05d865702fa0d3c09d8175017a0734957810f02b21c2c133898682eb1e540be834f017624dc490870b0a3a1894987890e8277014c3ca833d064e02ec32b817d069e0e7c1418379057e05d449789371252152c06081590e1614746ef83b110ea188c4248841107e21e440988c3262a4e4475f85c9027505d63ca833d02fa0d3c08589f1122e056413389ea82771a7c0f9410b8176015e05e817d069e5262029c35d141604ec029810b02ea281c0be819b04b6015c4d2837913aa50f44f1405783aa151405d80bd02fa0d3c1cf891513d2273c32c833d138a27c44fb869902b2145c9df8797122e015c9bc425b82fa0d3c9a685230a2e14844eb833d138a28fa0cdc17d069e25244dc833d06f225844a584712699043e4be833d1319015e21d942711623924b25860111861af402b410b80a604ec1ae817d069e02ec1cf891d125e244c49c892703a2152c0608659067a24dc0ac851700aa24840cd837d127a248c9df879726f21c2c21d942711623924b2586270c42230c02bc6bb13620fdc087810b0b92015a0cdc17d069e4d344944055867a24dc28b815902fa0d3c1bc89c5125224f4491879f2696509c178964a80a704ec505835d02fa0d3c0ba8053123a24e40cd892913b64d32029c1750276282c0be834f01760e7c0f680bd0b2615140ea8053134a036c3e887d323c6204c439926d116e096c0ab832f277e398c3e78173143e246c087810b27a64e4475f805504c61ef212dc3a90735014e2c981d50a8a02ec05e8327027605f41a7839f03da1fac12d894b122a)))) (q (q (ReplayFast.packedGroup 6 0x4a24aa18da11e2a0e2c1438c411bc648f415f404d860a02b405982b7069e153c2a9804d01b6043408980d9199e2abc1ae80bf08b61c943cb8da52512525c2118429192e36646dc83ad007616a41e98fd91b05044e086804d01b6144405687830ef6153c2a98113054230fc61c8a7d0a2a116c6228e9f1b49044e086804d01b60fd405682b70a9e154c6dd82b3199e2abc1ae845b0e5a36942148db8821b013406d83050a9a153c6208ce709ee0364150826881b70c14253945f0659036602683f51cc20aca026c3050a9a153c089804d0a3e146462582ed0735013618281130966129c05680ab056e1534162804d01b23144176820e81b30d3c0e1854d0aa21e242a78383071231d464f8c9d184e0bb4170924d106e225c50280db18b5013625984a7038615342a887890a9e013406c8abb15022adc1c182ed151e20a454480db862e396c74740d9869e15340e980d9017e036c8f1884707560bb461940d9869e15342a7855301b101361a7854d0a9e154c19881d3009a036666d8cdf18760e0c17682e119025ca41d5404d8a9a153c2a99515017e0efc2a6854309f60fdc61981d3073200e40f782ed03fa04341d588490fae06ac06c804d0f710cc625984a70a9a15443c4855315762a0455b8aab07060bb421b8a8f10522a2490e82091b810b161828113096602b415b834f0a9a153c2a98513058a2ae453f838905da2a54a8a87dc858b144c2a7855319520adc1a780bf08b60cf42898305094e12fc15b854f058a0cc21cdc305094e083e107832c866331341c48c24822702b415b854d0a9e044c198835d19cd0cc60898305036a02b415b854d0aa613dc27c84fb024a049c9318c2105f20b161768ea7041f39847474127869e1e7c0938c391d8e29f2093c34f05da0b84426884910821f5c419924d024e51c455a83831519049e66a838318fd04961a78ab1188233bc17682e107060e246418c990662074ca2583aa82270c1401c81ef077e02b405980a101560adc0b8854d0aa2150c2a7855307162ac46208cd119ce339417681fd09ee0fdc27d8b7b058a32641078127024a1f7c08942c58aa21534672854f19ce0dec641940918d20b149558e8e87171c940da80ad056e0d3c2a785530a2a1e5c1848ccf155e02fca4b9263192d0e162a6855306f317ec23b435d869e153c2a98ccf155e33ac05f845b0712325c19ec79f292d0c161828d4c865f16b49929530865b0c1418a84bf094e12f479d92931dd10c566bf84a5097635bc9498d5e860b064415b420f873202fc4fd81d3041d068672e86f729ce3cec25d8ed881570c540d083050a3202ac15b834f0a221e343c1877b0a9a154c05980ad016e299c5e78be3067a0e245de8e6917c218fc3ac8e611ade12f476c842327fa52da18ac0ab056e397418a838b067a388218ace5d03420c1428c80ab062a3882182c0ab0a9a153c05b8bdc8157068415b854f0a3e144c182832d01560cbc5ef838519410cbe1c5838917750cb62a8854f19ea0e2c5ec4305989a0e2c5cf40ab8342144c15b80ab0716153c5e340ab83421394289851f056e0d3c2a78bdf01561f744a0832311622e0c4098305063a31b2182c5530a9e33743c681c30f120c64a0582091d2a301a055c0ab061106862a78cb3060a068405b8bd6864f0ad498341a1856e0e2c1a78389177215445e88b9b0a9a0c14193879f07062ecc38781d703422eb40e18789062e0ad4a26924c864f2f541c58cee860b1454a3f42b78a9e02dc15b8305064e0cb45eb851517a50cb628f851317bd0c9e0de8511036a066415b8327060a0cb4197851f0a261dec0da854f189a0d941db8ca0865f06f428881b503320adc1938305065a1dec1978515188a0d941db8c9a865f153c6758373187d0cb672e854f1d6e3ad421184111d563ac425184f719650c1619380b70a9a153c196833d065e3ad421184111d560c14758433d8a9a15442a78bdb17ba11ec5ea432f856e0cb418a854d06e60cbc28c8c40865f15342a78c4a865b0c9c15b8511036a06f40cc8e5d016e153475b8f1b067a1044214953d0e662f8c1458da8864f0adc28881b5037a066472e80b7015a153418483271d6e0cf41978bd5065a33ba19ec54d0a9e2f7467e837318950cbe2a6851919950c9e15b80ad061215341938cb4865b0dcc620432786120c542a6854f0aa61464a8a43158a9a15442a78cf919fa11ec67743098aa60c24289851519aa116c55a43098a9e154c184845b2a910c26557851f15710ade28881b5037a066472e80ad0f061dec2a685530ebe186c214841d0c7e10bc15b8a9d0a9e154c7828ed51e3613dc2518ccf19d24fa455742b7837a14440da87830ef61d7c217841d0852066472e854d0a9e0adc7828ed51e360c1627b84a319cd0ade28880ad0f061dec3af863f0a9a154c54e41a18db20c7415b81a1075d0afe7588e5503220b846b342b39b4213dc6d442a18aa2153c72e8ee72daa362214dc01d010509a679d82f91b51098e370935f0e0617549bd822b029e402c91f425d8d7e149439c425b8f464fd212cce9b133107ce319863d0b3507b631a86451a5907ae22d845d19d905d601d83ce82e70bc47a3413b81de12ac24241238b5a12ec39687bf07a901567ec9544803300644d140538e2a568a014c6df0dfd006600c81fb260e00a402989bd05fe42ec1778fee8053) (ReplayFast.packedGroup 6 0x39fc2d181471a9a00ec8408e8f04765002198ce61032a15442a786f71e5e30bc618847b185909ce3c484e30ef60cc413984c51c42398437f4331809a38b419884271de50cc678880d8862b070c0ca823727410ade02e824926e909ce0ca8c468387381c4d580d90ef61e24a5586fc837b117c5ba41b58b1216042fe411398c2082c5ff40d99a1e06f406c823f032a410c0268e2d036a044c2138ed48227115c0de80d9047e065482181b51daa00d40898ee90b5e08143ff87cb062a38cc43f92311d9506d6026842d1c59044e0de80d9047e065413992db29a6044c8218edc822703640de92db29a6013471684270dee38cc08983151da903660e181b502a2070c0da82b71a1206546a182e5066238cc37b94e71b76366406c84a92d150cc668481bd048a39fc0268e2d085a50446cc432d809a109c7164319809a106c71643159cfe06540268e2d1a3e090caa987f911a234442188ee485cb36a472e8d42837b070c0da82b71b22345c0e381c3036a06f413982e51d210c2601a823529050b966ab8e5d1d1e00d40ca82e50dee539c7538e7b0d3641b2172c035032a38cc73f824329fd0b162d682c4852306546b58f2b1e36226476a4273838606d4271815084c70654840420f8c661a42093c5b9024d06560ca8dfa835705c42a04195832a083c0d58e33047600320d5c20f04c61bdc14881aa84c7083c2da81950462013471687910f06070c3bd81bd0f120b9477c95e9062e0c6435493ef1da6166c1a586f704e6098a148c4e3041e070c0da87890612082418c82908613083c0e181b5001a16d40a6820f032a08c40268e2d0f221e0c0e1877b037a1e241728ef92bd20c5c18c86a927de3b4c2cd826304e60d2a134cda9098a543a0cac195041f0c2410780f9009a5344716420f841e09a47384195832a003437b81c3036a553c3c481c3065a0c5c0268e2d062a57f46a143158aa2154c3c481c3065a0c641f983170d520b9c1988315009a38b473085510eaa3aec7578eb7098a2da2198c78903860cb418c8195001a06d4a93432d838606d4148c2e5029906560ca8290862b1dec3c48f1d0e050a46148804d1c5a0c243aa854d0a9e065c2a04309861236ec1788d4286130bb41778d7e832b1e240e18209063207c40268e2d0ef615342a78e5d05ca083c37e887f29ce0c2417782e71e7639c477f8ee91d8a0f0407c92f30b9616c40ca8757059a0cd42a08f4b0d2e37c43928603050e489a184c2e5041e013471695fd1b150c16020812085cb013471690171df239146c582d31b250b161728f8e857f03b472042b78212052a159c035047e1b220bacddd02e90a86143862e85230a441508d5705ce356a150c2ed05e639d2148cd911a860ba46c9426985de362a107c2d905aa36ea0fec5b105da4e7a0f5c5b105aa4e7a0d5cdad05da35ca0d0c877005d06762ea85fc82b73c0420641278c1a1d4c148864c823316bc171939e821b21fc70640dbae4a003c24340d98d361a746d48ee71b1502ae9439214809b056c06c8127001a08247198dfb04760464a2080d9024e0034104878903860c640ce8dfb021a036c2a6854f009a2464288878d0f061dec96d8d4d1e2217846ff86cd0c6a02ac3af82ed05ae0c74b40837d0596362a0cec10d009a15342a78af118ce145c634415b824e1dec3c48702824f036437b8127023217ec0da81c30a9a154c0a88081070a2a7470d4127821a01343bd854d036a153c05592612d020c8c6fd4119821a01342a6854f023104960f58cd082332b245bd851716f1043606c81190b7a0434253847e82335354086c0d91cc2043476c84bd095e35bc7978e8f028e34c40d081139c660034a7a9568821b208406cc77b0f06144406d80d90eb1036e026810d01b62c92086c54d0a9e162c08685130a322cba086c54f0a9a162c595851f16510366026854d0a9e036408681130232162c290863f19f504662a78b108227144c28c851b165e18fc596410d81b215342a7810d0a361484661410d81b20434026854d0226116458941138a9a153c2a98b1d0a262c6a086c119021a397408984bf0629044e6bf8f2b097a044a08cc4a509463cac089c4211dd1043679d8f1b0976108476c40db809a15342a780db1bd22c8a06dc54d0a9e54ea06cd47f0a9e58940268b0e815701342a6854f188230fc28b8ae4809b013470980d9065a013418280ab02e23bf420e9543082e163c955810d01b6044c0778de7050e3ce206dc51101b21dec3c1841d0eb2104419680ad1b7236946dd872d0612036a089c03b0b6254c442c87e502320be46d882871e9504367748ed91dca36643968e3881b301341828e6101b2129c25e8f09082e3b6206cc2b7009a02b41a7854d01b210a420e875305723c146d086a906120afc62040d9856e39840268305015a02cc055855301b2036c1ae810d024e044ca9e954308224a2479383891526116c64a411386ba154c14381132512326caa183ad1bc5044e1a78383071231c45498c950e1e056c19995cd28e1043606c80db009a0c146d08db90822105c6d28d990aae00ec2d48dad07a61bdc4288e33001a36444688e7f1ac5036e0268305015a0adc1a781710a9a153c2a98ab119a2339c677852d07060e244568c8319322374387815b1cd204946d08db92a86105c2ff819d1b31036615b804d01560a0c1a7854d0e4a)) (q (ReplayFast.packedGroup 6 0x20d63d0875a905305940ca4821803e363240ec1b9036206623fac77f0eea1bf20c7c18f0fea2c020c7c36d06d62c5a0c3c18f030e065218ac17d018e3864330934f27f20c54a0b4065811e0194a06443f8cc221dc01f8d8d074e05f4a0b843f02ca277407e899b06921dd4349481b8ef63e0a40ccca708c9205617694ba80cb023c162818900ca0cc2407c1d910611f4631d87a308fe1d043e842c7858e166a404cd2d04c51f760be87dc8feb0ddc64947eb8b4635e23f4c04f0b8e34123efd5f3147111d601f805d04f3540c047858708ea09e233cc6792e2d1f7650c834a8fb719e4ac347d98bf61ea494e8b270fa709cc11747d184e6166a301cd7d0e0216e469644e1829205040ca447582fa00bc1178165058225b21cacd69032905b607c802e82cf11cc046865f27f21a3ca5584332a16561c28284e102da059c23a8661056e579c056866f036e0e5430187d30dee1f442fa8c1d0f620e4c0be82c90d691cce396873321c9180e3019091212e424c3ec908c8c071f6c87891292232127430147db8fb612bc301911321fe446c3ecc557098a2f6a301c6030fb11f6e87590e70aae2f6c26290ec8fb316a4b51862c8fa7445c84a8fff223e448c87784a30b6221f4a98439582da596c1ca87d18f021de4a3689568eaf1d5c4df47cf80b257223e0c7a10f7f279c3ac46558caa39923dec2ed05e2401a3dcc5cd08191ece4e6922484ef0b0413b802e8e6b1cd453247938022142a283c5cd0a0d1e461768ffa8f1b1ddc3c386908f1304ac08347838d5231223bdc2ed05e240f239ac73517811dce3c2850c8eaf0be4a0a4739acbe43fa39bd001212e0a1c894473588b62f222e5c5af0072394a0f8c78b0efa1bfa06dd0c120aa433c0f885cb21a2036c865420f8cb6083a394d44704fa584c2c388a30bf91c3e19a82cc8043007c010801d0bde3942206c61308191bae52c845b16c9091e190820b048d15ee6438a90877f0e8c3ea81a081b7430c86385a70c020efc27b869b0fea15ec435888f01b505a60b4802e8daf06843ac83a307211b5636a82ed05aa3eaa36acfb305c244da35ec6bd1fe61b4e7f882e91efd1af635d90bd05e63e5235dc2e705aa42ba356c2e105da44ea355cc351856116461945158a461454588469f82d2059401746998dfe1b6c16646958cbe57fa344d6ff056d19e620e846c8cb30d4cb2a462f83624e5a313c3a5025e0652311c7a90c4317ec99145c9aad60d1a2cbc1e1018e0652123c247101249421ddc3bb2d89164e5b78a5916da0eecb3e458b84e205a49dc91ee8acb16cc740455383ca04c4b22455180ca01840ca454f84864e822a6c4c111764a44ab34543870a14de0bf819482270e9c1d28113000d14c636f84f10dfd14b629685311fae12ec7e24531894612947e5452d9f923f6a294c71706fa1d7228cd21b29ed13ee04a819489f31b8437e44cf8e1a0d8c39a44c9854a589a033c3a12e1e0e2419a8864801b00340334487801a289a242c00d0a6d11fe006868888f700344964471801a5c5221fc00d27c110ee00695d488730034b0843fd801a5b0a1fbc00d2bdd0f7e0068dea879f003429443b7801a22521d7c00d14650eb600693f682bf00340af43ab801a58621cfc00d0d550e6e0069706873300348e8438b801a4cfa1c4c00d2e390e16006955e86bb003490b433d801a54aa19ac00d0d590cce006945a86630034514432d801a517218cc00d142d0c5600693d080b7003402d42e5801a48e2162c00d24450a46006890084e700349654269801a4762131c00d103908ee00692068393003490941c7801a492a0e1c00d243106ae006869481eb003407a41a1801a1e4a0cac00d039105d6a0c9684821b0034355958a80e710dc028807308c9036600681f70e821d2431a92cb0b35013604c867c801b00340ba80d9028e39740e18e27093a3882006c1c3032a01342d8803d02ea39740868e33062a4e84a32800d048221544658e8f2a6a3a9a086c10d009a070c01e9465109e054c0ca93a1063205d40d581a11b8e08cc74241a19cba0c6478480d9007e06543c681f700ba266c15b82fd1976395407c81a0835701340e1803d28ca213c3db81ab2a4236fc0d581c3009a00f4a32884f10b61edc21b826302a605d406c878d038e0adc8f780d913360bf402e81f7007e0654047802f01d603e415e8df482eb05d46a6404d838608ec2d4804d1c5a10c46dc423b863205d40d581c301b208ec7198d4d1cfe39746d083cd109e1edc1399563086e0f6c13481471b5909ce0e181ab079a213c3db83191b420364a90951a8477154c06c9587063200fc0ba81ab038606543c6823b13360adc17e8d9d1b42350c17283cd086e213c0a9885b19764c746c58d8301f2023c6c6423b8aa60364ac38d811b3a0c640d581c31b420f34914952082eb06540e1803b047603bc2558174847708eca5f8e3e84c715e42bb8262847708eca9f8df5058a070a131c3fd00120f7a11dc1c30b5a098a0d5c1c3079603640ca804d1c5a1dec3c4823b0dfe051c0d5847904e6420425585a90b5a0a442128f4a84e70cb46b541ab81b21e243bd823b0dfe051c2a8854f0356124434b8d4d03860654b33832d1e5506ae0e18195009a38b42a6854f1e7635bc2d687c10076130439281ab0dd508ee13981c301b206543bd87891cc20cc47198703001a) (q (ReplayFast.packedGroup 6 0x5b3a344c68920ad14564888515162e145c66349cf96e22db42918ac693971a7c27049c9802214223b9c1bb0ee52716583968093872dfc564435f86be2b821a3c34b02ca1c3c1a349bf8a462c3a4dec7a9133f5224381401b8f52522400d85b90df9226625f889882eb05d4a30497b8cc24b8a4bbd0bf2186432c85690c70b323fc2239c28308e602b474c839691b33fec875910d1f364314ad788a39ff6417411990c488e718fc0b3c47302ce1a3a40cc17d1bfe1d6a3f5c4f12c411fa602283848f73428480c828722b91ec63bb8d488d1300f42e386888e5352cc37e4689846e1faa236c23d0fd1119634f839282cf11cc2f781670d12197cb4f96152641059ea4f84732dfe17d42f7828302ce024404c86890f02196ca85841b1386596a1b0c97b17e1059e0b384732dfe0a0c33780d70d12579c7fb8ff91fce118c1814173806605ca0b3c4732dfe01cc06b836102ce567c23684170d12551c232446d82ce17d423692b3002647a40b3846d2b0e11ccb7f80732b3e0d8406b84648d1311cc45141e785de4e820b3c3610f721ca40b3949f08e65bfc2fa85ef0f520a0c039866f01ae513c87f91cd21361a4487193f90cb602b404e8463220e105ca85841b08ca142c0f389be82cf527c3d4828308e600fc07280e10d12426c71a90ff20ca473434890e30c0a441c048950b083602b40b3805b0f622a5c4de472988e65bfc2fa828300e6023c39447b986c211cc889436188e65bfc03980d706c21ea490192b3003a012c00995872b3e0a1c2fa828312ee3d6c826823523d249d48454361850e11ccb7f85f50bde1ea41418073293e271440c8361012202640fb81e725621ee41c4950b141a4fe4b2d80ad0836267c285436181ae0a0c14389c51032105c980809906c20a0c98080992ced206614385ab0bde1ea4141807308e619bc06b86912dfe579c39c83032cb6423c3008437015a206446c904d0e4a079c1cb49c5a93e17d42f787a9050611cc33780d70d12513c34896ff0cb6579c39c904d0606596c40c908f0122542c20d89c3815a059c28587b1137f57844dec7210719119687a8f6d20ca16c411a959c88c710dc2328463263926ee5b0836b15992066a9084371031079e0f3932e8c0b18144dd48d991b211924ddc087086e54bca904285a14a0a148ae4361850e41341a9804f046a49d213dc9cd005e03d40a6421d8c2a09ea0edc1db043a2bcc1b08b0a93730e942cd8897066a04da4dac615034126ce5ae965516d926c65ae853d16d9265661992e1183d25ce85e8ff10516433a4b8c6f10f5207e4a7183bf0356185475e465996ba2db432c8b5a8fbb2d2c2fbcb5d063a2d4a2f8cb6916ce13945b64377a08e09147a94353acc243d203bcff321c23d7c1218076812b025413f827d02ca19846c64279ae2609ea10ec35306da2bfa0edc36b06ee0d7c63b40a5814a324c1b08c6e814b0db41a98c7c80ef3fcc8708f5f21aa169401a92b880e702044b8927d02fa08c412a824b0bee17c403986870d0a19fc18a93f92b6651243ee8077014a20dc3198994814b0a0c0ed965c80ef10bc7f98f5f21a616c406b807680e7020412a824b12e249f411882832cb6023cb3584730d221e8c0398973043a085c13c80a5031d25ce03982832cb6023cb3586910f4649f40c781dba7f2082400381db2b0625ca039c0d721b23fcc8718f5f0b5600d4039807721a501ce06b866f082e11b486b971700e6435223ad12305163ffa21fc43f08e926be7f990bd21a61aec82149ad9ba20a146c249ab9ff60a148484971850626aca368970935717ecb508254934f168c2cf90f4934b00ec7bf4995862e26543bb878722ed206e2d58f588ef7206c3bd82ef1fa1268e70084252d5d26861d59558933f1accacb49998c1647e24cbc3351909265644b83169323225c9c5498da5ba5b6c4b940ab898202aa4c5c1b1037e05323d7c7af03ca57ea4c3c6190b3526164b9824a92ff025413f497d8b66255a4bdc045029d25dea81857f0e5125d6054809d170d25ce2ea839892e302b4a99496faa060c0a4b4c2a50495259e3c387790dfd258638d871f1891257e1d181a11227071c489495d8f16070426f495b8e360d324a6c77f129920a64e688288df734b437d47d9849a01741268d7d0f161f624abc4390c99254698986fd0dc208ba4a6c619112d1c8639095a092971e8c34649498b7211fc368494592460e2249ec6450c6a225a49dd21b280d24e61cf92be926f1ea472649318eea265a27cc7ad09f124be00683f0925b009406a492b8aa2089a494c2730731249eae18490924b225c0d049238efe0ce418b4921871e0b0c2e4491f80c208b2410c01d104124763d083889237198414c80bb074e1ea469681a0923312f429649178a5a130497449158c12244e38d859a9043004c410490fa0821b9c2cd49018f5e5c22476cdff1c9523ae9c2834d0e3e166a471d385069a1c8424848dd9552116455848c58f42014a461c32d257d22ee0cb91fc91333ee48c184ad22e5225e37486e50b352256008850c8c27184c0d0487fa86e0ab243ec60d0b3521ee14c80bb074e1d3c31a8645073e166a43cc7470e9e068243ac1b3038a03a2439c09301a921be3be878f0d19219665a9625161d213669686fc908f04fc0a281949087023405c483f9c96523a41bc209000e0cd418884390b35) (ReplayFast.packedGroup 6 0x244206416f803a05bc2a84bbb8b6e06725d9c13725610a26144828b1fd12eb62d185a923092eae308861504750a1614290228d9703f416846c58d9615cc3624b8f8cfe07cc3428df7073643425c3c23f1ef92e0e2e3941096ff15449ba4b79a6ea007c65e4b778de61bb4131839b1e392d8e0398a78965f195c9a14b2d85b23fba595d5c720560bac8244b2985de3fca593d01d22ae0bd48be4b2581fa0b3a58dd02521792c2e520844c86eb2c2c6498375160108963708a250449289e2c78a2696170da41b38b16957b526cb6e8c36900f13144034abba2820b847de4aad9f1259ea4fac9f5155a2aec22e8cde955b116422f8aac921b2ee44868bd4844b089413149258e921d044924919923243322b5c42d0ad5143e008850e831b06340c28194929b1e1c4a649f5957a33fc22d8ce081fb03f44fa49198ce2433a48bc78b0efa1c0a296c9170a5a12fc48c4aff8f56356257dc71706792bce2dc84390e821932112c225102d2bc62d293cd04052b867cc84a31f392b261578bbe8f7b1ef47f88f9505f2434255cc2f305c242ba55bc7a10df92abe35486d095570bb4554c2d71fdd2a566ff8540947b28f4aa246139fe23e5417090ac8c1f183c309448d891a541a547c40d2a160e223dec7bd1efe29ee1778fa694c32984b908a7b08b22a023c8c7911f350a766f794ed0cce0a72546c6cf04c51d5e7cd82f92229066e3ab819a95131e8442646798cf22eda53fc7a10eb924961d2892494cf4cdc941876294bf1ba49bd44cf96e22d6c5b684cf158d296e2c3857f0bf9291e290851f162d164e22b859294873e6c25f9114947f43947cb84c121a528f691493ce9477128c8e2488391062d9a519c5bb07ad28b612090009453449451490ef0976447a139c7a104e528a625a84b121e118166e88e090c0a383a11bd061224e08dc8004a278b0219320deca5b16ee296c52f81bc943f29042294a1d9fe6410c8694a1b9fe64e74869454d8a9a3fba50cd0c520aa4304843860521850abea52805d2946031c1574a17a17e4e747f84065a95e01921dfc7a9077d09de0fc827681b3191406c42b385de0aca507c36b292d05ce256817284bb0dd412e44c788b2131a016c1b1005928265038e1882bf07640af48bb851e22ea3efc67f0fbd153601d854c854316ac150405788be015a4f8ca07141127464f88df68f4f1ac44e8458b8196162a2cbc3a70b2d14a63d3852883e7283c0f94a1188ba4d22507c0730031281eaed801881cb08240724a0588ba4d6a133c37504cd05960b2933484230dac1084a03a17e3fc4ad890d088eb11d486e42c782ca0b1a4cbc9971f6212848b04a019f323fd417090b0930f01cc00c898693f341641198ff4932f127425b8fb48ef71dec8b7488397f232244418c5c8537005414d49118d522442499c933132d27de18b95e913b9265ea4d8c929233129c48c91b0907f1ea40fd867f132d19062fd8641107d0b1e0be82c7069527d6080819493e725ac1b049f1800e08cc6c249eb958e2dc41b78b5c93d327a44f58c2706b631d24f5d27706ce30624f4cb0924ee2bea4efc11316d90b1e13782c70691261e506898684172d745fa820b18ad22063d18dd90d1a196c6ff8880922f4ba448b92fd0a5901ce057807290df2b8c60f836f186d02564998b6280e701cc04a886f0bf62ce2437c9df010209523e8c6df26b11a4e2fd86931bae20fc3e8824c907f375c3d1886f107d1a4e3d1869313d21a3a41fd4871bb220fc1488dfe8fa3082400387a30c7618c43e8884c93d319747258d4f0ea605f24f2c5cd13c728340d0490f921e06824f0c7a91bb1277e039809516711d5e084875693b74c9c0f085510b2e08aa4ebcdd31fe125c63d1875e92231a9c083409583c208c448889d70bde02543308683265d025604a82311222275c2f79327256e276c4b8934e93b7275c2f7891104620784aeb49d7812a05d24eac6610fe1244604a835884e734b437d874103410256118827312f6529403e80790f5224442f782b72e1a4c9c9a785970712185404a49d186720b2a139d30100d608c4039948b26be3a6483185e304e5272e5d68bb911062e3a488c7a91cdd24062a8822a90533fcc56e90d28fb70ce41d6468b838e3212344c7810ebd19e65e6836f15a511ce2398679205e08fc7bc4679848209147a84473a2b640641218f7088db28041cb44658d522832231c3a3139510fe80e917b04863dca18acd6908c909ce5db8b39171a2f241238baa83b72edc5e48bc51c622f0a0b3c20904520396003827280ef1dd43c0868a80e7059c31f847324fa059c039807703b65124b6780e483b71a142d986872602175418a40e588e601dc0b380730d0e436433780d72112118c43a85d31a8d01de039847324fa05f407280e1087e01dc4d680ad013a076c03c803f105200ba03bc43f269e0adc0b3868708e611b420e807688db1f6c0b34077a112436482b90d50c0a435a039c1670d1201cca248911260211cc0b3866f01ae19e403b40738d1211cc039866f01ae4d3cb3789111fe63d7c03b85a5006a567c23690568d1311cc93e8689015a063a344c167087e10bc239934f01c205f4039866f1bfa434c344805d2d1a2404056809d086238ac28a90de8d133fcc344966e887f039c072847302ce0a0ca24843f2601118e20e90d508c6435a488c47324fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15f42c3858927d62642441cb4715820d545a446598cb22d223d3cb4716922d445a783572ca91b5e1d087dc88cb30ccb2a8c1e84271194129935504251966b2a8b4e8427084c9af92d30fb911961ac85fb26aa084c9af87dc8613196459c42138426190c184825306121b5c279935504263f8423246d784a20192232c06516da2d742718b672a1a147c31f8b708613084c321821326aa19fc2fa85ef0bf61ea49af8073003201946fb84f10de206ac21c895f0b9a5c44b778b8f217e431c254888284271ea4125830926464d7c1094309861202dc184824b08ca1bdc37885f50bde4d543d4807300321e9c0228973051e473c8f380f701f223ac35a83910d220a7c21386d68f4f092c23286f709e64d7ca6c87a712e7092c23286f70bea17bc27984e326aa1ea40398019175a0d645ba43098612094403284f309c64d54347845713610c262fd80650dee275c184819112e62c6c50b49d780e617ec6fb80650612051459f43098bf6019427987a90612275a5eecb41258d2c36589845b161926de5ae8b7116da296459c89b716c92f5e9698654975f109cafa4bad93ce1d6a184c6870496119418486f70f790c263438ff1219e3d7482a85ab0611225e44b921c96eb2d744f589cf2d2d02c6058809f16c327349634b558a42543227dc09309f52d0e00b958c968302cc05089cc967f04fc576c3ab28192b7e07c83ac8cf316840b940a5814a2bb20c7c18f0cf12a6e6a9922e9363094c7f089b0887f1b7421f4a558e8a11ea4f2c0730032196c32e88ec92a7109c0cc433f867e254a4c3c6dd130d26d659f853d166d1e9e2fd84650de217d42f787a900e6006486889d70d0606ac13185cd0f4e42b44da82e31fe1275e0399203218a275c32a49b5a19e42fc7ae90d1215a00dc34e81230a82432a4add0e521c61cb486f4239a0ae08e47af486f83aa2b7a3ddca551536293a3dcc37510dd1baea7189b51d7915ee2bd8c8e8bcf487c1e84289806e00f47a74285850a0a243dc446588ca1baa109cfe10cde2d145a990bf1eba41548668213175a00dc02792bb0bcd1ebe5b58ac716ba26245b844658f5e1192345c5ab0f76081a1cfc39f09211196032814f17b654944ad85d50bea1a2c23282290d064ce45e98b4092b7256c0a7835926aa1a2c3ee495ba1920d64039801913c217d44f285f0907b256c14783488f1b2d3c5a88ac1107a2d1a232c5f500e600644f087a92dfe1e3434892b1026e119437f4b418f5201cc00c93b50dfe0e246d9822904da2f0a59dca9f196a116c6524b358c025cb2595cbaf02d52b3622d8c408c5718ac10149f3a2a258e480c416f803e05ba4ddc4271c0101960328e01084e5aba4a9c6150e4524063128cb889af0394480439389ae230a032c39300ca3a644dd929d0e021d4c4a98acc937705f44dd89f2959b1c0415c92890c06289a4f9c06507261c042dc951d2a4a27cc00c863504e527ce03283930e0216e44f992890c9927ce00c86330c0526ee0f089f280cb053c4dd81911d3226ec0a7929520160e4c032817d0e024a7480b8349159a2c9e59b8b3316620c1c59a4abf96562c9a4ddc14f13764adc095954b137607840be89f3813a0d824ddce99029e0e4c380929d2a3a4a5400c89bb071a0e5c48e901713e65c0a52bcb5516be0c745a649bb9d3226ec00c8393253a54740328acd167e2d0455f8b3714ae2d0c22f891d16622ccc59e831d26552b36b2d89f397b6053c5ee82c493770e4c375d4871af919563758b6c898f54144d94393872626ec2638bdb083a10a45eb91f8898f26ec5ed948100322cec1c989bb1d3201940de814f17b60b142f18655085e10c421484c721d6443c8628ffb221a26ac25781e721b234f488a49bb93e62f6cac78e99072626ec4f9814f17b6019400c8b3b281a02445eb973b08aa109c2e985fd0b6a4ed4b7995412cb62d0a4f9c065159a078404e89f2959b00645668b3b83b202841b04acd80ca0e4c0de8e991376178c32a84c708ee0c0a263cb4114ae131c59d49bb829e2f6c5ef82c48cab2cfc5c28acd16c226ec32a8b7497a707e45bb4b43967e2cdc5a08a57157e4e3c5a14393aa4a2f6c032807300320e4c343867f1d322f4c99c841d23f22ce452c8b6516da2d745a2845b0f3e26ac9c44393829e5494032929517c20e4a345c07300321ea498386e10dfe4fbc354868a87273a642f785f5072601cc00c89670cb628346ff8b39252e0e3cb2d43938f521a442118e9900e600642f785f5072606440c98b772cb628a459e439380e600642f785f5281a02444c38b39077e098c1c9965a93cb01cc00c87a9029e04c493586df2a0e14c40d986a713ca52a25f0c14f17b601cc16249878efe1b6c4c34bdf83f22f760a792b7008a023c4e642c583f2011404794e3139a0b125edc1b125f50196032817497a718345ed4065829e0d642ea932702a2076494a8e9917a606d45eb85fd0b6a4ed40328bc3260e24741cb964080cb053c1ac85d5252a24fc4ed932702a206c40324bd3829e0d642ea932702a207640d88bd297b71ea42fa85ef1b662ddc37f4bd98ba624ba5ebc9670b6a57fa5e9c0731dd6019499c93749653409458d8b2921c92f460d0833d0cd92f3e59f8b4116762afc6518b3c978b114c0689374970f3fec7b1823f218910fe36f83f086ef10fc1bb8241170d2f0e2ea93ba977f) (ReplayFast.packedGroup 6 0x3142318155041a0eac51b83af055e0c568318b3882ab01c403e80790102027406284631d3213cc21794b3085a1fd4a5396f309c20c540aa416b9f1608cc5564155828e138c1758ad0813b01c40708e9909e601c40a384e3013a1bdc074c7bd19d902760388081013a07dc4f7409d80e2051c0f0809d041a13840aa814107563a64279807d00f2118c51b83af055e418c485409d9d3201f403c842f296610b46b287f5294e0274b79857f0b0a138418a846304fe596a062c1f70189038e41688ee818b418c4b140c381ce01c627181e100e613cc74c807101d221d493393f901860314064862f008a05b498380d712560d645da40d7930a0952038c97508ae3a6427984e300e20e8c49f830880e333e427880e3084625d437b8073036a01c406b81e10fd1035e0f094d925ea5b6c461812d2e1a0d6492b8b3c80e333e437c86f10dee25d42118e9909e613c4271925b00e6035c214846b02d633ec10485d5000e276c1a183532cf201c439c4cfb88ae0d642634cf982ea25d422b8e9909e6138c2634bb5acae131a1a1cbb5068525d61258209000e038cafc81e10fd225d22f2c36717350d0e2f283430dd533de20e960523f133d60fb8069005d2d265a492e1169d33b65718b99183e30cc9828c2c95a30d7c5cd8ba115a24c0c5cb4ceb9922595466441699996595464940f5827e07e407a884702d20f7a1ccc209000e5b6c96e839897530c8c18f8ba899d359740ed4c9d8e2a570a5eac17d13ce29fa5b5cbd52caa2ee229dc5210a752c260c78ba1193a4b845cb496bac462c22485c081167225ac5638b6d16ba242c5b58f1699cf58d458048d98b2657b456940a9813a02a44e6459386ca0dc4580429d80e6035c46c90630b25099607394ed053a1634132445988b22db2579c5171e2d27be831896a8bbb0c4c18b85dd265d1b5636a89ee8a0b518c86740978206025a0adc77f0eea2bca04bc0970a0a056a670c77b169525fe5b58b6c8b2f501c12842af8102528c96782af0b2e161c4bf4b6b96d6145c5634cdf96924d345a747978f2e157a66cca27057132668758cd9221922964528ff50b4a43ca626d1111baa43e216dc2db1f252aee55d90288a9b066c2a64ab3803200bc64c80b88e1f3134387454d8a9a3fd47cc8ab3216115369d0854d200d257e21c895e99bb12ec251911c959b30e45668a7c855b4ce448f82ac99b7022c06a43cf8dd20f3a2a6d3a10a9a3dfa302c0070c0a385a66cc4b71f351f7e2a285490a963362155c2ab0fbd33568888ffb04824312667c0e5045d235617f88d4858f00941638280997b1c8c23d4ca9893a3e12653d119095244aa439c2a310e531ce816914305aa45624f9c47313e52c16582835b18e5328e3e58075801601d264ccd69020d31d617593eb05bd221e15b888694175144175483d8e3620f23edc7750fb5194624a8650891b018463a4135826a12324f0c58d13c126363088c9882db07ec0b6487d83f221f2471c01900e6282a46ec5cf10111f662fd87d880cf1eb4033401b80361a3a443d4d913191e0e0fd8782906f07ec41b4543808a150a40cc17d110d1f6e3c087da8ca71e8440c46518206238a1dec6510ca61fca092c3bd024a2372650c8cb0d89049622f8124993f462c8219028993b2e9456885231741326e3058f02982340248b349ab935643625d8c2cd05960404956435f976230441af8b9699330a9cae841378b121b9409b4c878c5228948f74a219442436217bc1d52ba50bae17582f699070b3416382ca85d70bac7d382e921c90bae17582f11f2d0bde85e90d105ee3e52164c0fd059131fe0e2878f23f131de8fc844f0cce0fc24ecc9d91869309663b84bf094a3f32611c1e501f9290e521910e980f1144acf8c06982f2bd452091f8981731dc8dd84ad1f9d2b9e60b8ae718450aee6088c2518160aec6114c779fa246f425391c08e971d2c8934c758546089a636cf6f1ed212947b24c69a70a0e42371c6e325311d2e7b490010e9643f2633d115221e12948854c5b8316060402d4c5795ea114a628d001292a43c2626c3a305912b2e0178af52e71243e565890e989727c4a7b4c3d89764e824f8d33713e1033eb7280cf01a60fb24f8c9f12e2e15f461e42f5a1b2445417a8ffa95772aec17982db1f550aae31482aa925b48fc1c2892d0241311e87690f7094a43c261dd6bd094e5b221f0c0510b8a130c1f04ab99fea43cc1218f6085bb0b7455c8fee9827304c60f835515c530bea03920d29ed2b0e1a88ac298333084638835b1605301e227844d01a25a325f1c4cd09292f86803963921ed27c699b971713e25b2c1554b83a1c23d7c8698b8320ad2f7e24d90ec971f3fec88882431ec52dee31491ee96eb14545a8d0012c7243c25a3d001224e090c7b444dda5321e2c26e4b1b992233341b78b1494b329645b7845f16d9275e4eb81a095eb03347604ac180c2114a51dc35115e9285e3bc8d0093b329e422f8c3293af0394336475d93ce1d724e1d2f3227e1ac4a2c4341832a0d0459245958e2a5bba2c8c5910b2925ce816939d232116462c889c3097625ca4e1c591147646d2487c9c316f5137609884dd0eee243a2cac9d90b2a46dc24e91c693a7103c4e9490f8efe1e1c48749b1ac7a37949204973894a46b24afc4850b35088e111812f02be4b1a316ca2b258d179e2f3862c91d7)) (q (ReplayFast.packedGroup 6 0xdec2c296ab0d1e1fac217893e86f701c42fd8b2f0c5d0c4e0ec809302c205940cc838306f60d3c05b858509e6138c0388a9d0626290c612862086272a745b58a9d19d62404189462189e601c454e81d9012605840b2819907060dec1a780b70b0a138c3618ceb02d21894b69831286db1be4378897c82cb065c29f8511012602dc0df858509e210b421880b30c4218a40b284952dfe13cc0388a9d076a138cb688fbd0d86462c8cc8ceb02d212ac1b6462181260284038833f0c5d024e08f81610746211c08e862900e2006457a8191027e076405b843b12da01849af89c3227e163c049458582c20e8c03880190c421a1421181d902c2254c1bf80710032188455a88fb0c5e01fc57a844301a203340df858508d2104422b84f1032e10a433e8c0515661244328858f2ba13016038837b06fe0e0c1a784f109e6138c1d18495067211ec92b8b6b092e32dc31290cf05e313cc1b686252c5244c41788fa4956b0764038801913f51616310841109e2161247dc1d900e2006447d89fb96820cca1b9c4f309c601c45b58373092d23ee3108071003203340688a2b0c5e05841d181d9146d188627981610746076403884770f5218840a3811d023e211c4fd8ab504261544509887327b623ea55ac42129a6539c49b49fb88ee277e2fd82548c43109c31048fb9bda4c4a343c6f1077d1886279807108ee1ea40b083a303b200640cc80b701422d0421483f70c5e2cbc310833e8d0b047408f89ca86e7144427984e300e22a7c65a886f117a212c4fd8e9919110db6279807106da2a7c9298cb486db0d3c1b68373076a308224bcc0519de33c450a8ab48023004424b46059dde0baa2b6d38311f5155e34d955488d706c40df89968393501ca2a846a822701cc089863303921a1433f8019190a0e6c9da41c980e600646d981c88227190c34385fb1c2e1a140d9856d1c4619fc03985ef0226181463f89df0aae10647144605aafe30f2089ce1729c207142298655022618142ab8e288c0b10643024c3d8c860192612c5bd1ac9304e90a82f119422152607c23f2d4d02ae17880aa981716bc01a82ef047e0812604c0712d7d2f46119847c979f09245e0c05d176b00fc0414bad80ba020a59ec14516792dfe3708ab6967f01c408e8b42967b01c459f4b3587ae15f4ba34b2f807e218c14d88e707152c1e01f88632ab22bee045835c95a31c4c9c94ac9944a589a560c67116692ab603c894a94af05f43d085f30bf22eb211ac11d2af1030e0618a5681eb013c11a80f4951b1b344814a5f80e6006451dc29f2d6d18ae2d5862a8a9b5a6c2a64a37807e039c1c54a358eb227043898711189127be621832b182922ae45583d293b7311c66e8ca693972bd442349c18fea1d62361cbc1176e29947348bca86770cec4c681a089b716bc17786c3040905e60d1817887fb137c26d87770efe14341fe4997808205322c8d2bf0b2126160ef847692eb0954032496b92d612dc654496ba06612847c045e78ce2179a4b1c209000e07dc546493f99aa43143c88c4c92571b84a05491788ce5aba485c22b042523be3078bd0918734a498f82608b07593c2c1415182a20e5a43ac2ff04bd1f7685f94951fe11d6e85f8ff12196434425d94948d131de43444597a986165a399c6830475020e03880828e6316cc404466983220114047828f00e202e22eec4a304c103d601a94fc812704fc08f811d03b207e42ee801d0126057c07a45dd84fe09f431483f68b0b033c3b144d18b362bec75e446ba9ee2b0411743e59796299422f8bc8874f410c8794385802e007c041433f80b2035218fc3e509bd0c4e65b8c89194a19a454f40c1995603045ff429d8a7e1d8213ac8890905091e30a827c84170d24a8941f1885e3dda0f4cb0712d507866128c0a809b01343904151851e31a2087c4d111850386398873322610326894872f2255031e19a833f034102b627b810e8153169c2cf912e8137171c10a4071815a01c2040ca2b029901f61778c3c80f31de43c0875a80e30784039807108d601e43be81c11c4615b403e85e302a201ac04094ab036a380c0f8814d0b6a3a0449a92c50be2001c1d283a70742277c105809b09ca127462f83211d1501f6038891700f3054403c807d03c203841c2407980f205440398081138201c40f080a90299026e65a8bf918ba091c644407983c2054403c80c9018e01f40388299017609ec012809b01020e140a6812f159209d41388ebc81370a6405d809a8193054403880c903d20996a59870081930544040807300fa11ac03881e1027a0e14aae80c906260c7a0f4c151010201e4235807103c205340958131025e528c0f4951d04ca0a7222cc99718110c4e1898a5f27150c7ea5181e91d32418c5b78b6508b20c7a235c0e702a1118e4e58b3c82a301c4057806503c20544afc80a8875f1c049ac86d0863f1f7418f4343890a0fc218fd66d2d290abe6098ce706ce28ea0aac1d7165d031692b8b668187303c191831f18b1027638b883480e302bc04e84f3018601c40a3808103c201cc0aa81b9038a031c06480c50bc61bdc5bf8bcf0f7a1aac45140c580e601c40408155018e3a640a084f103c2032404e84f3018601f403c80c5146a0c5411385dd0582577c674415580e2051c0aa86f71d3213cc27180e882ab078404e8071028e0504040807d00f2) (q (ReplayFast.packedGroup 6 0xfca059d455013202ca38dc2972cb61cd2163c65f28aa2f12140c17d0b360a0438d82c691b323645cc8c1f06d62b8a4e8c07b0295271e0388a9c8adb28e4725434584d60d140dc856c93870464611469f80f601fc34f49ada222171487c496d8b561694896478b846225ec8314785920a1ff446582ed097e1cb4362477da96a1604a6341c18b5e0be43c241b3898a25b208cc77d1c5e1e2c08c81c1036652ac0a5478ba9ce04623bec1190efa534c2f194a68efb178c08c877d0f161ca4a6c49a180e211da106c5a32801046608c820c92fb1a9ca63410d8372058c086496daa02532a4b5c5d5176525860fb8a0d0cc204dc4ea46038b72180c506847a92bb1334a9442d985b252c24adc24518a925463d49376928f2bd422749318d524e6a35dd0bd16523fcc35d82ed27de3e5a497c45700e25abc4ec4925980e2a72480c043175923ee1eb857d29dd23ae2cd89e708721d7a46ec01f002e020a247c7810836123ca8548738d525a0a3c2c0390b9652ec65187fe8c07044c30145438232150a373c11916790e4e0fc8ac886831e141a04331835e0e4a162c071058908d608c8330838704640e1412b825608d218fc6e7063d208603088728fb71e143ed400780e6006410480070f46278a29bc0450172062417bc1190a6d075e0eb807105ed1fae2da8b76874b2de49584225874a08921d1c5b311b90d1e1d1834680cf07e4033478f940e321a1a0c6b106810b761a782dc8ee70464576475d823226822c6c58d11d51c662e98b2a872706fc1c946fd8b6a2f4a36bc5b912490c2e29c830a8d8737fcb79469d863a2a1a34ccc3318561aac22d8b628d0f01248f34685a22a3fec87581e7218919f617390428cdb181c3364667a17a43841208ff282170374952810a8ccb323c22f8c9087d3199c22683e90ba6177c01f824d01051946218881c8c434b4c1278b388be31edc8f9439983b20e622c2c1ab00c91466410808289a7131465840f58b4a03d21fec2d521750fc612680e52c7d0fbe2dc80690bbe0fc426983ef29f207dc37a84390b361a9435490410cd61462087c6a7021d04e62fd86f90be61d741b640e1805e00344e3813907f903264ad80e1019115ae2b58c11230515ae2b59173095245922b5d009094a45822b4c56917be43ba2b4c4a3095e445a236c5a914890e860c9876086f3199456842598f521bfa0e2d3d90d12098a0ddc77f0f0e11ea08cc119038a380c0dd82591c7612a470e8329832636f212ccd85037638ec0e28d211be6071470182e313a24e8208cc1c51a42380c0dd89d11b0a38ec6f98e29097604620e2c071065209640dd84171c760f2c3c2878f038a1df40f88423085a54b470b91f91c521cb44fa43298efa06cc211856a84b31e3c3be94e50652044c12c4329800e08240a394e7042509660dd8e3b1b0a1e3c3be86911c6a108c7018d21007a37cc34e82e30246109c71441bb9bee06ec1948259074a1b5a194c6f72a4a1bdc02281bb1812257471189d10be21df40d995ad2d5d06ee1bc94e3074a405c00383a3037637dc6e88df31bfa0ca417f89ad174d06eea7181bb074206442364379800e08241268d0b028e01ec038801929a6380c11882831b0a251c3fe882f074a405c3c781c50efa06cc3c586210ad20de42c2973b08a6368c328458580e21614003437983661df40a3856900e210441bc81470f1e07143c5877308aa52a4328d29908951886685814729a6380c11882831b0a251c3fe882f074a405c20d842700e2001c3c781c50efa58dc8fc85858bf62a7472b8d1b1d0d11962cd821f112d11263c787790f0e19fc4be43bb877612f425b911e87773e7c2578fa086f725ac81a437393b20cee78c846485e325ac17682d51f5212747d6409383b2024c178833b02990d36558934d15250cee038801916810bc608f811d012605841d181d906262bec19d809320160644178433b83b20e8c0b08093023a047c047831380e2006418c8bf085e305844e18344848f405c34c4165819e5152059c44d131a113a049c1d900e200644fd80930c5e0cec1898165019a034c05b858509e205841d181d900e200641b982f101661dd4123844d125e2cd42c3843304fa065ca2c4247812602dc038831302ca034c0ec84f10b0a033400c833b06e60bc405987ad0eea4e8c37a87a109e6138c0b0809928b20d3424a8417180a495c1f2824719710bc60b083a3288e4f6cb63892f01a3107422640b3816e01c4189816501a600642c2833b06e603440b080b30dfa1fd44a886db0dc2176c2268099069a0b341268384848f2a7c65a8c89196e0bc438c40b3812602dc038831302ca034c00c858506760dcc06880cd037e13c427983a303b21bbc23d839b2966491c38b824709220dec223893f07ca596c19c80b315650dee0b083a3089a37b449743738f0e1de43c086630cce11244c68e4b0e5237fca2c8cd92b550cee189816501a6024c05b858509e213cc0b083a303b201c400c86f70df22f64317914529561ef419d8781089226341a693db28b212541b689d9069e495c1b9843286770e8c0d5896101660eea189c1650b0a01c400c865f0d0e0f1a0b2c093016e161427884f302c20e8c0ec807102ca066405083130f520deca4496ab12621a3c310833b0cba0d3421781f3092a1aa42968b3a8c430e8c04980b702c207640b281990626) (ReplayFast.packedGroup 6 0x1d0438b8817076a535c067821d20c6093407440e3800e4d6427986cd0d9e02a403880191a1a289423b8a9d01c61d4ca248bb125be42cc82e90c51442235486c40e3a6b213cc03880191a1a1b3c3668a25000e038c2c3824d00e22a7423b896f0629038e9ac807109e600646868a9d08ee001c6ff861101c60c0c18a40e3849a001e9ac8007023201c400c80a90f421b3c36680e301b24d64278940709e6138c4b181a114aa165438b83b50306086c5338477153a33541844183843a060c113964d023201c412a8149028e05041d58ab28307088402e817501d3596c593400782321b3406c84f30d9e1e84054807100321e042ec8a25000e23ac3e9853f1dd5038e08c82cb2c5e1c5c00f81a1144a1f4a06cc11901b102a608c86e1260e4d7c05480e3156e1aa406c818300e24d7c00c80a90dc2038c9ac84f1280e13cc55b86cf260e1aa43d080e9043e11944b1866308ee2a7412a81470e5224fa074c0e900e24d7c05486e101c62adc36793070d5200649ac84f1280e08943d0818f1bfe258c9bd861102ea596c59c418f80e20064072871727de3bbc00b8025070a2d845a14183823202a437080e3156e01c400c87a10522279436b868c81c704640388019015203a49af86e10baa038c2fd829f05220e8c32940e3a6be1754038801901521b843d080e9076a04bc983818f066e038c81882770dfe2ca41af82c3258e088c2d988370cda060c5ea42c3823249043d08a5700f22eec56f925684ef4c1c9f785a0831f04649af85d50f424c1c038801905861c5c1c48a3900f2194c37b8bab14b60d2c124929481c703a41da8071170223fc35d837281534d7c98380710152063c9f780e30dee1bcc19b814e81c7063c98380a901d20ed405293ef1f2e0bf485e90e11fe6199c35d80e2831f03a41da80a9014a2e049af818f04ee42f48728f5f280e435402894851fe5063e038930726be02a40c786f9066e03a41da80a505fa0cd411890bd21ca3fcc5948f5f064a20b4605433580e24c1c9af80a9031e1be419b8b81280e03a41da80a5066a2eec85e8ff321aa2ca47af90d300a2396219ac11900e24c1c9af80a90df20cdc07483b5014a272c37080190bea0cd49f58c85141a18bc1d281ab0c2a47ba19ac1190b1e0cd441f957b0cbe1a0c38d90d8866f04641248385059e0eb44bd81b4831f03a41da80a9014a4c1c9208b29217a43748728ff321b616bc24f869b0d8e23c447988571002302c7af94ab21a600f4ab340a981d20ed49af80710126063c23980a904ee0adc2c5943a84ef4d7c074930705fa1c042788147092a501c17586670aad02a6239833701d20ed4049818f26be4c1c13b870109e2438c85e90e121ca3d7c24a94070152091486d90d502e64af47cb80312ab909de23980e9076a024c98382c3139601c400c8277189201942718b2919d909de08c8473066e03a41da8093031e272c98386e105fa1c7c24581ab0b0a4a54118946704ee2ca487190bd1fe600c4192882d2cc9122e4b386111652138cb2d8b0888e74c1c16184730da109de13b93c688e703a41da8093031e4c1c2de85b508e6122c85e90d31fe6199c86e95af1f2e0104aae448b81d24c1c2788147092a0d02239c48b0b6a0cdc07483b50126063c4e5811901d211cc1da807104aa25d4271847b2d6e2964263448b8b6a16f42ce80e9076a024c0c7935f260e54742788495280e122c23990e121a63fcc86a8f5f007a4af2245c14706833e5c85e8ff305da1f1a19bd30705864d7c0388019066e17642b686070b72166a19bd30705860cdc15c80e9076a024c0c7834107121ea432690bd0b7616e47f98b2921a6122c33387012742051c51f448ba1c23d7c1228a1c85730ae43fa434182324c1c16180e926be0bf42c3857f0c1218341a581b91412438485e8341252a3d7c278847b1362091459494070aad0d0603880190d3e4dea19bc119260e0b0c074935f00e200642ea85b30892166c43e891503564f1c94a81b914120ada074ce99128a046474c80e9025e4d7c98386e100e200643a9887909f215b42e782c328ce09241c680a10c5903a674c812f26be4c1c37080710682024c161833712460e5c48e91c30f42221c00386ff09c6051407440078bb200643aa86cf1a1a001c512926508ee122a443c119123a01c400c86e10f4204bc9af9307032a1544172968d110e2dfc686843a910f01c400c88870bf25574520961686830464097935f260e01c400c838f071a1e8429f81d9068206e40308afb0f021c443a287f50e26234c1d68c49070a5b6a57dc1190f421b8400c838901ca0b94361866308750d0608c87a1164a0d04af244f996fe13e44a2c39701260e3a469c119128a2b7a071c3250072038a3e3d0db1f2e434c333811b1fe5168637b814e8aaf42f487290e121aa436c19285a1105e1f1c46988f312b6155c7af81471f2d272e98386e10f5613cc47f86ff15fe0b0c78e41838232047408f818313952bb6801828b2259161608c858492271dfc4894ad58232050c18c4395823207641ca4ad18232053c03f827a91ef1deca6b86d480cf1984931806711ed2b2608c86110e8a295411d8974956b01c454f4ab1823213341ce4a8780863022503cad517c90d164998345031d27ee08c807102920e2a4fac0eb0155278e08c85b30de61bb42f984391bfe255a1f9d4f7241a)))) (q (q (ReplayFast.packedGroup 6 0x23242708e3d1dc613e476f40898c0623242708e3d01123b8c76f81a909f320ac1f6c4111d9d06a60448d1d0c063b7c71e84b1097e5d1476d40898c0638f404484bb09f215442c540898c06232427080891e8a36bc01e86070cc502262708e3d035200ec3078d3b01120fb47a0408989c238f401d860f00e2143c7a48bcf1b9a00fc0448efb0c76158a044c8c900e2006430185470a8a22fc695805f08962724044450f807e38f401d860f003213842d085411e823bec02f81410292095c75089f5005d06a60d488a909c238f401e860f1af634ec0a38f408353138471e81a91b6e00f428746678466079a0d4ce3d0b5a5d0445681a88cc71044786460f8b5a183a31dd2292429187e2088d268c1f22acba0459d8122023c2ce45578a9615242a284e71136227c3db88550aad181e9d697368c07109c46445e18a96151465a8467194917662a5854519a1158e2a585492b710fb62d08e3c812f133421e83ed0fbe025c2b1800c8b4312d4287459d9bb62304767458b896a37822b6c54b0a9221a442d885d109e155e6e783dc8a1f15242a2850e8aa3051c69a4541aace148e91494f08a1f39dcab344fb89f6341c1228db489f7090411f8d3689f312ec2608d7489c310a446444598a961524b95437b90ce5cda178d5170109033622c837b05e20b543568fae810307640388019037e01640668080872b01c400c807f00f60e5226bc13103b20e544cb926a84e718ec3188272858323b416044d18b564d941014487a7b2178424344cf84960192264c01318ed131e53c8c1f186a39a4615448f8f4a564c31f8fb6891729f46218c211cd230e2223cb7316fa2d7c7348a5c82e73d8c88a8f9b1ff6442c2d781728233111c184410d82320432243c11911d5121608c860288ff0464365410f8232043a0ddc1190375038608c80e086270464189436d82320db20e2c119038904e608c813888f7046458344738232316a238c11909f5119608c8a3688a30464597443b823223ba21cc1190e610f7e08c84d0868704641a143b782321cca1d9c1190fd1031e08c80c681af046406b42c982320b221d6c11912bd0eae08c89d687470464496439f82322b7a1cec11914a90e6e08c839e830f04640c3433182320cc21c5c11909ad0dce08c87ea86bf046449c416f823205ba1aec1190df90d2e08c8baa81fb046407e43418232255a0adc11902b5063608c818c867b04643074337823220fa19ac11910f10cb608c894884e70464139427b823209ea18cc119108d0c2608c84e085a3046449442c38232203a160c11910110a9e08c8550801b046400642a582321212151c11908fd0a4e08c847a852304642384281823210ea13ec119087106ae08c81aa84ef04641ef426382320eda12bc119075508ee08c839a846f04641c54235823220c2113c11906b9089608c833c844704641ce422182320cb210fc1190631016e08c805a843b0464148420b8232098a0fcc1190475068608c81a0832b04640ca41c988be59520dec15915e504d602f8bb4820f04641528486812b088408380452aba08741478071011e025409a8255028e050c03d929d046a087c1054135823207e45d586f30b6a31242f9839b024203dc1408969054e0d7204ac1190442041c022955d012a16d45d59307011e01c410e828f076a095c0fc8ded024248fc78e87eb045a03ec07b82810d4a20f433582a712360d14247823506ba143c0f283590446273c0de8c730f190256047821d020e011404a81c904420a3c1da81f9044a082c6f6928913d61dfc3ba8781253a544c09a924709e62a52112c107044248fa111c4272d5e1502105c045011e07e401780f72512082a0e4d06302ea0174113816d260d02561108107043a0a3c149826b09da4fbc983809520c605d4246805d028608d204ac109076a01c404a81350836109c22896af2d6a06f45678b8518a62e2209ace01139e437a083c107029e13c409a8495043a0a3c1da82210dee309412a817513d60d0209ac6b7043a0a3c1da8221020e053c27184f30dee309412a8175026a4c1c6f689eb04522e0a09ac26b099d041e04781f9007e273408381e509e60532083c11903f2023c01f89cd044637b494481350dee16d478e87eb029a1a9435381ad020e0ecc017891b00f617f209ac21d051e088c9448ded260e08841da81f9026a09ac30f963f152a145496782370f5d04d610e828f04464a24a5981f9011e00fc4e68221076a0a4c14180711266544c2768135029213c40e483852a520d020e4c1190dea07e44e689d1049a00bc10482a309920cb43b88965197904d61da8933296637b4983803f00e20534a8e81ad036214646c682b1046224441128541084e04d40e496b5153a23dc61a4225a53a089428a8c7312e5089609a95c30806104454e8abb193d088e354821d00e2088c135822505820e146f68f1d2c7d089601f808f03f200bc02e935f2c5d088e354803f011e07e4111802f05a201749af422380e20e1494494d72dea544a10fc0d3043d088605b821c843f04640dc8821049a0e2a10ec071011e37b494480a91d7a09f4049940f1dd650ec317814f09c613cc37b8255045a4b4c15880710cd63a644db418f8a4607449df926f2631060e5f489ef14f9001e0038ab681c72ec496f400782321b3c3d080a900e200649ac84f1000e038c0d0826314aa) (ReplayFast.packedGroup 6 0x167476b863b1c9d05062a585470a9215142848cd719e6119c2b3406380023b24211873c800b022400286a71a964b1403181e5012e04c412b4097808a01c400c80fb06c600ba031c0fb00c6025c0c491ce80c701c400c80fb008a00040458af5005e176403184af0e7a03ce2138ef4812f025c0db8542812f02243538235258900261bd88f8800b151c2a48545001235b424e80f309ce001413a889a801f00042a585470a921044130884f10b62224241800f01d60fec017805f1dd9002ea10844a8013025c01e80f30e7e002c2578008801715242a2800a81e715242a2849d0281025e3f7809709c615242a28db51b4e12740798d07006e050627385470a92226c44f888910aa15cc24040f38002366c022807100be561c0e180190286110413d4097812e1fbc6d3849d0bc1025e01e85a30a9215141e8840110a9002e73b82608013109c79840018a92002c000809707b600246978f350bd6090c6d3400980020f6c0a085410f6e213c04b80090e7620e445380f3120e239425780fb29a22042004c00107b600242a043dda52a14321edc0010016152c2a4803f07b60fb479a88391aee039c07d801908b20f7402581c3005d116600083ed001220e21f6c3ed0a921514a7888610803227c2754009812e05042b68427082200221fcc241254d0fb604b800102823cfca7887b7080236aa1edc09700020504079873b1e7e143c25e86fc834f10a47a040f3812e152c2a48545096e139c0d38556812f000427088c71dc21284a784001828213842bc842700023b6c76f81a910d221742b183ed1b86357404b8bcf1a3900062bc8411084e15b40a0800100131edc42780f300123c2a079c85f10d6152c2a380f30ae20fe2004cf131e1a16a425783cc800315e4208854b0a8e152422c856307ba0f6c00480010ade0f44427885b07f6349c5e78dc48af315b40a084e1118e1cec3e485a90af21f1420d8811095e155a2b6c14109c2152c2a38549085210c420e88c70e7620443e284af0ada15c42b783f923ee0f6a2b6c54b0a8e1524079856d07ba00241fd44f98e8207e2102ca390b6a13e42cd414180160504102858b08223c1a2c5c00b0282138476b82050af210a479b45798a9615242d4973701e6216c1ee884f1505128642f886b035310a420881a91dc505060a0820509c2022421484111dc63b3cb9b886910ba53c437b8ee08937022c0468308828308140a085a3093653c20a0c1410f6e213caa28578828308142a585470a9211641ee83db00120004025856f07a2213c42c885b10020fec37a84a1028215e604486f71b69128630f8204828300fc0738bb5003205040a4823104ae410c23e802f05c20414721449b8f6e03cc42795450822367a200c84f2a890f8e5e09062840b0f8c3db884f04090f8e04494f10b41081627088c72a8a1fba005c4e10cc6002c1028d5c8017100400586631db65cbc449888b0fca21742a585490cda3b842e283e31cd639e41768d968803198c46382050d5a129c2bc42058016198c76d88c708f20f6421384010912224c445880110ba152c2a481471a3a39e46cb8051047e0b5401a83e30ade0812200c0450112151c2a485451c9e405c9f7955d17e651f40ef8cf28017198c005849b09421ab420084890dae108c2bcc4271dbd002e2a485450016222c44e84e688032234435888b10ba198c2a583ed085e108c21687c91022105c98b87c487db53c42c58ee08017198c044854b0a8e1524b9784830902003c00585790aee0f8c42f886b08021ab4a6983ed118d1ab66ae842311c9198e2a585470a92198c24e86cb0906120400286ac8d97152c2a4888b111e217442a83db07ba15bc6e746638d96128c331873b0dfb109c79e46638d96128c25586630912222c42e86f48cc71bf422c87b7109e55a433146d7901a57f440846638dae011433184270326557440646638cc6022237ec6fd028e1b5a37ec8a7084e34d236bc8e5084e35d2365c6d7109e1edc44484590ac653c4b9786ca8daf151c2a486d70906120400285738ae60f4a36bc88b10ba11642b186d729e21b2e36586f5a9e2022437a86f72e911bd633685408daf222c42e856308b2022428786cb0dae1bdc69b46d78a1e02242d0803b0a1e222c42e85631126200436b8dcb00ba36d474e8bb50b6208c423e46d78ac62f3c21483d51b991b2e6998dc9179e3cfa356c00b0ae650941ee466d8dee0222331c6f71e850a962668def08822ac20d2c4ab2e5d067e2dc87490c6a0a942cd41778a8a152c66880890d4e1adc3b681a5033e1da40b195b7163a05dc640463ba3da12221b1c1df247d05de1b181768c1f4fbc049955c8c131a9c72346038bb61c0a04bc4b3012d168637b88388b17152c2a4856308b20f746e18d1d0096092402080828aa3534c0444541a9e2116469b41a78ade069c44d44898d4203c424445238b460f4a287c523265113e630481f881130224270c4231191025e2a4854527961162044c8c909c238f404480971dc6365c27c87f7181639e227cc85b082206a6b9b8ece812f06a404486031192138471e84bb0952162c7a28f311b5e13e43fb87b710b61164b9b8ef5012e3c3227ccc0b1d2d06a630181a9011200dc27c8e3d0b5a2324270841107a621644008c0b0a1e3d143038f0c8a1f38f4270860f1d4113e62708e3d1b5e183c6db41a98c06)) (q (ReplayFast.packedGroup 6 0x80e0ec853f01c201c400c812f0f865624a0986e50dd211c497381a90c6e54420d4c7172ac106960f6833483131e8451a417780e200645a0818c826f18fc3d180e100e2006409b8a9b1aa64d1a09bc7a3155a3a8c34640f38c6a174c21c40e180e2077c05b80f301c204dc0c8863f08522e641f282f48207040c0548ba9166e0c745994137826e06240bb413781c202dc079807103be2ca40bf8137011618fc21481a52a2227644d541a5808a510c9ed80f90c52512209bc0f3016e089c09b4189831203cc0c081a5034f1de43c383190dfd0696079818103161e043bc878701c202dc0388019037e26340d2811d023e2adc57a82aa834b0b941c541898a7e285a0bbc0e1066a0506038801903d904de18c806481c30384079c0b701e601c400c845117b9046651d838882072e5c598832101522e4a079c0f3016e0bac5cc40f3853a0bac038801903be18fc5a084290ca233dc1fb8a61282e26aa073cc3b15c25af2070c191074102268c1901f05c644f203ac661026e1fc41094063941e068c108401b801e332c58985251969003e52389bf1971003600287a90d9e01cc00c8a8c800b01cc00c8005001e003436686310e821212007c6f70225003621489bd085201cc00c801b0c8600142dc87a90dde09f421784e3085201cc352823b0d520f1c48d95e7001a25848318e992d5e26da006c7a904761aa4352823104aa093402e960f2e1e24842e480a5135d001621480050013392cb554005822619fc0d587a90de209f403980190bde16cc2e6820b077e1c8c357841d08620cdca0b85fb085e14c474c93070e320ab47088a1913b6030a001c5b50476166a000c0051c4a19b400080030e7a00242118ec880130004001873d01e600040018e7d1dee003c6cd80091ac212f4aad40098002000c0048e7d1dee003c6cd824301f6410c00080031b360b9caa58eac801300040018ef7001e01d46cd4003801e01ac002800300121cec3f78839171e202c27088c7001a018c39f80e1094623942a7949505ce01c409f814505061d742654063800a1cec27088c7011225f44ae88e501d612f4904400d801220e400780050e76138446387ef101601ac0018b8f0112003439f84cd12fa125436a9042801b038447286d705aa207c44884888013018c006800f00d6152c21380e700123d0c74e8f3509f6128c0818f0f087a4fb41288b728207003c74e8c0f1aee011404485990c1e399a004c0e7084e018c006800f00d6152c121810300ea3c3400484291e8901d612180370a8e152470f84a3120e213c42c88890f9a01d42414103887a4fb41288b6481cf109c031800d001e152c2a385491b6a369c6d780e1094635040228ca513fa32c465983e7087a2722031c00f00d600142a480631b5636d46c784cd130209140734063800a003c035806306ee26044ac4063801e01ac002854900c63a4c266898101cf09445b44063801a0014044806312ba410c17682d505ce35c472f954d1d71018e00680fb020a410c17682d51aa10036007806b0112152400684e1084e3b846cb8e791dbe090c0318ed7099a25744c0849504a2370ca198e4f05fe2d5a031c4e11dc2003c6cb82430b4a39e40318d5d01ce03e472782d509122244aa940e789c2357473c8d9701ce0b9caa58ea881cf13846ae80451dc2003c6cb824300d61514aa987f710b622242ce848919ea393c128955d03be2d3a031c2ed01de129ca5d400f80c6001400080890a8e003c7498d15101639f421384111d2e051c74181491aaa10a415284bd1d423a349c3972e801f018c0a085a3000a0004044800f1a66348c4538d0709f6109c69a80e70ffe215c13085dd097a34bc4be8d0281cf207c23e82d505ce340c689954d1a31003e03181410b460014007873b1b56039c01e8241020621c44008203103e11f414182e71ae211ec75c4103800a1cec2088f0b2e6e069a007c14100c60004044800f0e7a1fbc0a388e5120a1fdc44481a50e7e53bc266895d1bde040c08c83e8801f05040318001001e5cfc0a0800100c6003c6cd89050ffe215c0bb84bd01e505de03193290281003e073849b003200fc044842700be1044b5f8147005e08c40a4842901d60a94007803b02ee4b046cf86071b6d003e0738019007e35d46a08d6d0946003a0bbc5a3120a0bb43fb94bb10b612f478697371e890506031800500023cfc77b88391a6e36d4213805f01ce00fc2d896bf1e86051c00c849b046235dc01784bd1d3a03ac40a4063811200340a094b31b2e018c0a388711aba39e440089051dc105060448c251a39045649d8c4a81c312acb988906801b001439d84231db50016006800502120236271814e801b023401f8005001a12dc60482311b0e07f46fc409782e20452046c0011c15018e0d488c6801b13847024005800a1ab4002800d0312018c01291ce80c70624022808900e2050c0f2801900c600bc07d94d30469018e04494d300c601a404488c7046a084c35392c507ce11da006c00500c6138c0388019011a025c0bf800d1455025e002807100320114271808d139a018c0448773050605042a888c71b2e08d420881a908521a9c96294a901f6025c767885b1dc6038401788d70b5647ec1f38176846b01144638ed7035221b444784892aba393a0a0c42d084e231a046c089011602440468627046a405c7398141085a) (q (ReplayFast.packedGroup 6 0x1ea4346865b0d8608aca438d7d126a3a6411884ed016e1044234833f00f6051c0a483090446040444a8a970d3e145449983911f2e450c8ac919520ea467416b8804845701cc00c800513c21ea4346865b084e5adc361948709da02dc2378423043208ac3f89063139e418c0398d7d0426051c1c289352a525af45b3422b80e6006400289e10f521a3432d84272d6e1b0c05180b5016e0a0c237821913ba23a40ba89cf0e95040605a80a300e600640178469000a13b403089e1290e08ac1178d7d13ee0404184825480c3018466d42718dc2059a11dc7a900e60064330932323de0efc375423587763e6425990ee843311a4b8b84230426561c6f784f11afa176c109421784f209fa108c05908a9080e8988287213900e601c85cb0ffe1f8c3fb888905f21b243da851d242107761768a7a83770a0c14281a9811e50ea0d3d205081906964418199158a0d6c5ac419986ce2b0a0c6d21f0541062e2f28bb8831301c43a980ac830b10145854177a38611da099cb0d14a102b63548069015a0e045a180a90599035601a84d0815b1aa43aa874d0e8a0d3c03493ef059e2d0c1c380ad08460354099846f08ce05dc0c1c5b5044a17f20bbc2cf070a49040ba80e7088d04ce06a80690d520b3c056841116860a3c35482cb0e9a1d140bb81328303039c8318b6682ef1d343a286a903f627c41bc83cf0ec6166c998847682671aa416782cb0266007c60e815d81ca08aa06ac693015a1aa416782cb003e00940ae824d0622085c092817708ce03544e1417783f6343423b415d80d21aa416780ad08222d0c14782cb0266007ca35874d0e8a07ec2da8225129a166c092837914820a040f28476815b01a435482cf16860a3c14182cb24821d540fd872502ba16f420b91c3129a04945208a0d2d4a2a747fd91012216443c889909112da02b20aec6a9059e00943aa91ff059607ec0ae843282bf58e4802415d8e9a1d141c48d0d151d04360398019141902ee14c80bb144903a680082e7219502465a0814c80d302dc034809101d24f6c05494d681d3023c03486a9016e1e8436780a901260e4c1484091816e01c400c944302ee024475e85870afe18441054091a88603a40ae8091016e07740c08177021a087403480710032049432e8dfe821b05dc086944301d2057404880b700d207740c08197184a057c309818282bf040c1a9815f0775060e5118b9883031af4b2d81031e5a2e520bbc15d255201a4a218091016e01c40bb8ebd08a22b220bbc7870efe05740348071003205dc2de84170c3227fa0bbc185032e01a4351810d01d2076404880e70662052c0c0814c821b510c0bb810d00d21a9c05b807100324a0c75e936f0b0e15fc30884910dbe082a086c0e902ba024405b81dd021a030c3098a23173504360bb80e903b20244097938b24365b6c0a687770f0e04340c0c03f13f505de05b81dd288640c4074815d0122476c0bb80a9018505de85e90c70c26065c5cd8c3f2196288c27b9283218503a629f80b7012204fc0ae819127b205fc0c8811f023a07640ae8091016e01a4038801903ba095c2a18a2b043e18a41538093299e3bbc18d835901d10576049842f03b201a43a98751012207740bb92d725b206640a68257007e058c0ae81bb083a547c77789f701ce030c4bb417783b201a404880b700e205fc08e8177027f04f409f806482ef16e400c82570c6a18fc10f836113fe057e37b80068123057c03480910b721d4c3a087490ea202dc03880190d9a001405489e301e60fc408e811f0f1d057e03480910b721d2405b807100325124a0b860d28861aa443e83df04360932000c00127b904963a68745034103460c8965a812303440c2819100d21d143a681d900e2006409281a102be06343138177011e024443b861907e217440014177825a0e74568415f837e0e740a6415582aa26947fa4155807a00e47cc412581a206140c880690a7e07640388125037e18bc0a689d12966055414084432b51055615481378dee0932092c17701a302dc29f81d900e2006434493d9024a05fc06882c50c4e089c8f780d681a305fc08f811d03b2022c3148a2b043e0342092c53f01e7207496b839525b1038637b825481970b7416d8f7e80d35aec29f80f30c7e03cc217806900e2032c0ee87bd01e604dcb4d80e12482476c5cd8c3f2062060a070c06924b6038411881710a9903ce038801903120382034c0a101c2032c034876125ce03cc0388019145501a603480cb01c201c400c81a500321e1c0508a2b01e7062c0c0847301a3519c06b4069942e032c09280e100e2006421480d101e603440508019049a0954a7b940700d2051c6d1920c824b032c0928137a8924f6a092c0cb276601c40ee813701c208c400c81df035205540d3824b049a051ca558a29024a057a0aac61b165229840af9115221e26ac2588ba317162e840aa8b96835301c409b8984834f18d43a7818103161d1c1d5893d05a1057e2178684819702dc09b815f0a7e03840388019019606220afc1d90a7e01c400c816127b60e0c13881a90332474c51540cb81c2505c0af887f0436032a0afc53f142e057c0c0811d023e18a40d3415f8a7e505c99b807103ba285c1a7842f0f7a5a6c24540cb8406076429f80e100e2006443f91ef043206e40df80cb02be18b40cc807f0e9e2dec148887b0f11) (ReplayFast.packedGroup 6 0x4ec410a425f82a602ac7b1911121f201447cd8ffb0b4a36548624153a222013c0558f631ff62e3c01a90c504be43ac024877d21f20b0417795bc81df02ac7b191111ff6554c3ff87cb006a2e3c0a9409b81363e6c15882cb009244447fd90c501de0b069d8911481df169402780ab1ec6302c3fe87f91196234416c895b01de42ca158c09b1f36539c0f7d0c521d602ac7fd8b8705a206c60f3911481df2f8c87c409b81560b045c38b4c809f442c0558f6301de44547fd8035009e3e6c3ab8d251ff603bc88a80ab1ec6302c862404fa21603bc0d8804f20ba444488a8ffb0b5e1a6c0558f63218a097c12a82ef181643ac3fe87f911962344abb895b18ce43e42098ea4809f02ac5c79111222a3fec2d78f63006a07bc34d83c11c2a171c02790c518160bc43fb84db077a1e5440187f301361c2430e8301000106c688580ef222a539c87584a901562e1c34240ef85b602ac7fd80ef2216042425382b1036103be07782db9f36534c168c6f70597097c87540ef81de0b060848791218903be88580ef01563d8c01981170fc21ff437b91112aa63fea15ec1531ec502ae05594ab015652cc88a8ffb028e3e6c862911107ae16ec8898785056310b488740ab828e3e6c87580ab04bf0f2c08d8cd5049743147fd904305aa0b9c859954d21b1046e66a90c51f361e4408d41ff8d6e43aca1495390a4502ae86281ff22161bdc88a90eb01de02aa0ffc6f721d6445426085ad218a01c401d81ff0462537c1c290b30d6609fa0ffcffb21d6445426081fd2189046e8628ffb21d6207c3ff95af221a085408d81fe842b444442b90eb2ad23d8a0ffcffb21d64314ad7910d03fe12ac88594ef189907fe86281fd21d5046e7fd90eb103e1ffc42b811b242a445208dcffb21d6313402f85df049a020c00b811b12ba442a083d0b305ae03b4084823104aa3fec08390eb0b6252ec64c84c102e71bdc88a4153a46243e2083c15320ba09547fd8f630212041c37b911502e616bc4c0828121f1041e12a815320ba3fec7b1803303ee42cc16b80ed0462443410a82fd03fe11f4a5d87ff09721f2c88a9231020e43e20ffd0b302a641740fb8f6304aa44342fd8ffb00660b5c07682310b5616bc889911504961ffc0ff828313c5092e7fd87e32aa212cc215910e842b17ec7fd803305ae03b4118825f222a08540ff96650506278c889421584621ff4417832482a7082412590b3041208c41268ffb29560bfc16b80ed021243ac40f87f70ffe200c0a987e326da32ec15e90f9221615dc6958215193239aa06cc6cd0c8a18d400c8a410b36036427c881684eb1d0413a42ada7e24ffc291412f825e5602155d063124a2e3a154cc170f1e0fca153c79b0ab64cec33a42a584b2405214ed4d30e010a4602e829103390a66b578a9c852304649ba428585220a143dd8a072d5234e45754285acaa0a1457481cd15010a4653b8c2917ca34e46134285acaa2fac2c18c4e850301446ca4107a9ee041c62542738cbe5b12136cfcf22da46ec7bd91bf0cf2470212cc2ef07f9035630080d4842f501c125411984e617d408987a90cc201cc00c82170dc204641c482590d4a1b4210bc2730bea17bc2fd866100e60064156835d276a246c13682171336146423582b084e71ea433093230c6601cc00c82732d561ea431e832d0df5042e0ea810a84ff13c495f427b9202418a13cc071003109d63a481a0842f1ea42fa85ef0b0a0ab44898615042d09ce1398880847706b44c7422f892a56d4922422b8c8a18d416041b38b8a06ca114c0490d52557429f939a844701c452c421982ca2a720e3c071003204c49359299029a017c14d8da2836343147b18f9b21d6303c885416f8b062ef2080c52d1889031e26c86a72b89028e5a58b7106d22d72033c2851369008605180210202031c033800d08de109c00287a926461a34af3816f20c618845b68b7116ce147c39b416f8f521a3405489d48203277c063c067004200143d4807326461a34af380c708a22f04b2d8314818f00143d496b7264602a41f840a38446019e01084230bf61a0c03380a3240206e40d884650425028e00285ef0bf62f042c2877f047602a448f406780e611a401085fb0d06019c2f78411084e108c10c80a31dd622bc48540a38bea028c03980190bde17d40d585cd129e17ec00287a91d3224d405492b10736276c109846308a2596a051c0050f521bfc04994cf130d019e00c86f700ca00fc457851905360cfc0968eeb0a6e1eca010c0050f5201cc00c80b713c20404341802100060d7437687a9038e087400280c68043008408086830bf6028c05b8411084e108c10c87a900e6019c5e783851d3224d49af86ff000a1ea403980190bea27843df82830db636cc4c3859104de0a3c4998a0b1051019e2fd800500ce05bc37092b1042505be3d48073003217d44f087bf03420efc9e480c7933a0a5a033c0050f521bfc2fa8073003236cc1368986804300143d4842700e6006408085f513c21efc34185fb014602d405b842303561bc43ea85cd0042084c1148067052208b45e1816f051e09b41da8345190a1abc0a290bd0a5a030a033c9e10f5201cc00c89dd1462019c063963a845308a41d289b880431a0c0d585fb115e00844fd41018202088e0028936820308ac12a821900e611bc05a80a3003200144f084272d6e))))) (q (q (q (ReplayFast.packedGroup 6 0x51c7ca82831406060627986f703e60604116807120c6296401941f38dee01cc0c081f30cbe1e2c32a803283e71bdcb558181845a1bdc5da805f03021a04151881703e5060627985b900e2006423b8bb500be01644e98a410d4e109437b8147045a52cc0c0422d8b72017411686f705a20a4c3778275057108b60fb8589045a163c354899085b3307c53c8c33271a30d2168c0bb2d190b2e1c7806907190b1617682e71f2d0b0605b80a10f6607640bf8b3f06250ab62d182ac857b15a488c911f093a43c2158c963156d0aa61488a78854b3174644831d18590a4634e8a90850311dc54e8000805700ac12c8b2d200d097e028846c849f1dfc491839f062d092e3d683b52e1e0e2419c839e845f00641c2829b15a908a635e8b98842b58b400c894683db1e840f681a0842317cc1b941ff8b7a1aa40864089854a02220fdccb919122c3c4c48cb283df5a6c281925680b7007400988e700e2218c02d40e981d2437a0e3c157285906c657690e082a70bac4ec412780e20f9208dc0c91889045e02194e921c610b408b8f9729660baca5587f5008647a42bf857d29d2194c8728127234e456408d902c824f1cb425f8c448237045c7cb94b321ca1e1486f4117a96652ac4f6411380be0842083c477080e115207fc131038e137a077c14f02fa00fc3d9408596962d745a9830716b5015603880a9168658ba000c085222a00042de83d700a903b635481890da103ae0c48930809f0924148400180023e6c0278c9921d600ec862879101d60b2c04291150b6a3fec07787e1022e03b4859910d2aae442c92280ab2d3903be3fe881f04620a4445140eb809e00047b18c9921d63fec86287911285021604280011f36013c88684b90d6e1a140008f9b218a3fec027910d0972021487582f912863d8c08d88a31336098442c880111ea02ae14180a8810b015402786b700eb52ac38040558002013c0a7400180ea000402787008003534c03a8cd500aa3fec875949500024f9c181866921b10006042910f21d601547fd8075009e098442888d110aa232c01e8cd52222385430d80ab222a07fc2e085c30d82175c3958727000102ae2dc80551ff643ac03a804f19aa525414193a104c22144468803d222216948628975055a0fe416a82e701de010482e85d70b7e26b485990d903ee19bc07c86a9024e1114154408580aa43ac7fd807519aa4e841308859100200f488880ab218a021416a91151a8a42ca055d0eb00aa3feca4a93e706064364022809b80e222ea02acffb009e443404d90eb285212bc24e910f00aa442a04dc04f221a02ac88784b1013502ae0558329221502ae027910d093e026a03ac04f221a01d488580ab093a03aa055c07522163fec07f910f218a044c05591150d3616bc08386c71ec623c4a55885704c243aa055cffb01fe443c862811300ea442c027910d015642cc0a990eb118643e44a1800b1ec5054e2da94b481573fec07f910f218a044c11480f91a8a02ac875411385de0b541739115216643642da887281ff06c42da8ffb02a643ac01e90c501fe3d8c5c3894304c2525416a82e71da2216485990d920ba1f340fd80f90d52405c9f78d3f06220af419c96730de60eb207fd0c5036216d403a910b1ff6013c886804101fe0b5417390b321b203e435490171a7e1e3c17e920d056e112c82e88a3100e43e207fc07102a643ac03a910b1ff65c9c07f93e70606334c86c40ff809e044c0d885b502a643ac7fd80ff274106c67fd815321d601d488591150d364314177832e82a701d48858ffb29a64454a55869b1ec64314083c5af05de52e4605409ba9a6445203acffb009e443404d910f00ea444c862810702a64454258872d0d8a23c442b80eb02e700f41ea41538136443c027910d0b6a054c257817282a716d47fd90c5020e01d40a990d927ce2b740b9d4b521d5054e07d954a820f0bbc16a82e7222a42cc86c86a703123c7203ad4e700e903be0f393a1222a0b9c30490d880eb013c886809b221e43ac25781130b663fec07f80ef218a4e8416a807481df16cc027811301fe443404d910f21d612bc8628ffb03ee03bc0d840ff8462067445140ef809e443404d910f095e43147fd86a70c12081486c85d505ce228c9d0409b8862026c075d4e721d5026e04d91151ff6431417780fb009e443425a80aba7422b741188b8711460a0c18180410baa284c162409b9ff610b487580558a024404a5484f500aa42442998094809f013c04d94e721d600cc118824a8137054c0274075845e42ca027c0ab1ec6013c7cd8033218a041c24a84cd21f201447fd879100ea39648754075815600cc12a8ffb009e01d47cd90c5020e125426690f91ec610ac37b881b050101d601980ab00ea038488a407580ea026c7cd8ffb05f203acb5280ee81d701d4019804f01562604b52824e8137054c0b994e700eb43ac88784bb03dd00ce027809b042a24d4027849500ea03ac00f80ff01f602ac7b18f9b006642cc04d86f714624454862970d1ff62e1c43a905c80eb013c24a90b3013602aca9492bf0b1e160435781b503561be448d807512c25bc486294e720ba1e4417f8c0c842b174c26694c507d6007c95f85810d5e1a540d5409b8136054c7cd825f042a445452184c1085a43aa10ac0ab1ec644447fd8f9b009e133424a90b305c2554c3ff895d002e) (ReplayFast.packedGroup 6 0x457895bd05060ca405490d30596024c1cb8717025a29641e38654825b1e84b57807107e21a4c10c40d79fea22948798f61157200d495e4089a0c6094c1098a58809301d40a294d300924b3438040758846011c9668075002a380406b93b1011204ae038830081af01d400a8e0123d253a49d8857d0b0205ac725870109e2035c07e96d708061244095851481fb01c41b940d789e247a42be80151c0201c41b9807100322bd45658c57110a04b4a7683350a2901d600b807501ae07fc21194ab09e20f5c2be94ed1c9601c4178837281af01c400c814b1682005403a84f1092a18bc96e96db06ca052c09680fd03fe108c700807102ee035c0f085b70df257fc38741e184da2d1c52c40d78c5e5b6c0a5812d002a01d4278849525ba0d940bb81ff084601c4118859703c20a64a2a80d683c31dec128417781fa07fc03a84f1092a138c21180151c0201c428a87a102ee4c3420a8a7f0686113c1a782991d320784b40965519690d96285947d0d6211fa128cfcf238240eca5e91ba80eb01d4354812f029901d603a814e83ff1aa4a59812f029505de3b087db2de5005e0248244802b005400b870129a616f41eb814e802f00542db94b506c9005603884f109e6005496694ab29ce1bdc37c841f002618bc2098c77002e1e0418186610bf605741ac865519c1005e2788015083e52aca73862f259a004c2098c770856005c37b84f300e20a640bb4017a89e06aa00ac41f09e200540ff80170c5e0de472593b1082613220ffd4b31c960dda00bd4b529a615f42098e4b2dad005620f842b06f613cc038801905321ea44a8876f00ee1ec400481ff0cb61ca49d885bd1322004c00a80172c1e09445eb437b883e00021bcc41323f25b5c317857d29690dde1eb841f08265b621b9c29900010d960a78363a956099214cc45705310d861c889331f2d02761c0809c818f1b7c063435f8b3e15d4315435d8b9a1e4a1adc04502d90cbe1c8832e866f09ac390430b8f420cda183c071070a0bda167c061028601c409e877284a3333c017804304a10a3e000802b13b10a06686820a8217195c05e845f0215096e4dd825a843b1c4c0fc41f79f223dfa0f8d3d90439059611f867c815f06741ac401f8c9607c49ba801f2562567c0fb85d502ca279c05b80af05021e8c5179205245e123c02992e5084e124c91f800124ae1ef456642818baa05942fe41f183ee17540b289e70f4207c212dc0af08ed05de3bd830682cb05dc3d085f5059e01c4b57853102ca0a020bbc07104b60a3c01082cf266e05da12dc5f90b661d8403c835b06ba096c18580af0836301c2c08c75060d0d762d984270ec10d6e2d983810baa1c5c2bf8652859f16042ea87a10bf24dd495896f1003e0b3c38b838110310d1637092b0868301cc00c829f03f10cfe9168206824b34340924339a8060a0219bc9670dfe4ed40f692e6866b018496343338eca1dac33d421b8436508a198c0610d0d0cbe4998116865b16e41eb43298b2601a44c143258b8e0832190c05f06850c6e03882aa863306945a443178e261c4462487f4862b1e8452b92f686271e842788935284201a429887d10d4e1b3c1088a412d3e530491f814e8623117493940038de6000a186ce0106050c1e5308000860b29044e98a1e860701c414042fd80e2276211ac3bb046a43c204fc5b50bf60bf437686f306820a5404f430193b2000217fc061029d027e2fd82fd0de61bb413e817d18921a9437b85b506820ed43c189a305fe027c18083490d3e4a52180c93321ba1aec78c409f80c2027c07742178896085a17fc17d18921a9ca1042fd8bf6192c3a9817d13c506567f8819520a90bde030830485eb1aec50d42f1882e108c22642e588a6104422a42e3ad123daa16ec4ef28561ddcb1b42db8afe163c3058b0a85a32f04b4c42c9808a088603891fc832b430451e90be81c352cc0704011832a0884008427388ae29641398654848b03e40308120847b091411e830c84ef018477840b180c202c2048c07100c2076400c8090846f077c647421f812601a41c7417f88f2508209fc00500421a3a08fc9df00c9047619982c881a3064414b4061816e024c03040a1a8624872030c06100d23a641c74061814204fc0ec811d023e05fc0ca862904ee01a403083b5014a42f4068810280c3047ca7480a1027e04740ef81d900e2006410f817f0a8608dc57a806104260a0210fc11f014204fc08e81d90c520bda0e4cc93154e332c0e48ccc814302dc0bf811f023a07640388019168202840ca821f0c5202a406b42c786ce0d9456942b9806e00f47a642038406401a0dfc1bf13bd071e1ad81c6854712744614039894a00e2040c08117b509fe2fd82c684d3073497841398b6604e2116c5a30bcd06fe08c87d8830313046094179839a05e20b5c7a11381043e0df810e818b01c4228403383e605ac0388385028e06042788e4b0fea28cc01987a906be09a4062403383e606043fa8e4b00e200640f6803300e228cc0f9816b070a051c0c096c7144e4b3c13f80c5a0c603120f9c181028e1ef42e794ab09e206ac0f78c2c82d700cc05440c38b9e0db43788334806705249318147030200cc21284210f7a5a6c61640339466190c0f98071070a051c0c08033045a59c40da85d504fe4d7c0b580c2845b0f8c019c071006613cc52c41f39466)) (q (ReplayFast.packedGroup 6 0xcfc1504101a17e3fd411f8f6081e7401c11f8f6e80bf2dc4563852516cd013e37b84ce80471ea44814011abb2039a005c0810cca117c18e8c60800704d40278071076a03cc011855300060bac3b08153001609243b082eb0e020004064842313020402005c071049a178cac3800b28460a12001c13502fa0044344805f049a174c10e800280bf04d400885df04924f6434482b0802304d402780112841013e225811c80231334027805f0152004202fc475015249141144011a48a002c27180110fa25762008c4e300161f4435e8011009f025414b401189c601c40be8b992cb600fc16081a88017017c0be95870ba6013c2da83b5087e1bcc140800b0d4e166c520834b067a09f430c82970e3e0294008404f8896138c027813d031a541a027c4e30016112c26a80290f424ed41da805f02fa08ec4c584d7026a08c4124921d248a0d244998361065e3f0c7f990bd03fa434a008c44b0ba6561c271817d0b6a013c0088f97022e163c35384dc822f16d408b817d0b3629040fc871f1fe642f486990570d7612dc11993a08023561c02f8041027a04640a1802d0d4e004208cd507089503be300884f10a6216c46d83ff2ae613d4a8c40ed807a1cb425d8186818301c4a9b40b9804e0202056c34512d501de338808080e707fc5b7401f807a08b200ec7a9000a35f494e932304e1006600f800d803a1e8c0068743044a01cc00c84270159007e03b801d0bf600343d18005084e10b490293e5003e17ec178821280ef003421381ff00d201cc77580190bf62ed403b8661053e161203bc07300d23bac2fd8bb5001a10b49ba8212803b2ebc006c005001a48bcb5b8005001a48bc0398019053d00360138069003a028405c8e9901820034a5582af05ea1e8c03980190e8a03b200ec077000a0074344897103e21c5ca89894b000a1bdc14b811e803b1e8c03980190e8a0074076c3b7044a02b61078dfe803b1d140028073015a01dc01387a3184a084c0ae816700260074a4389f6818300141c0871712e101de3d1800500ee4c8a05cc07301720a6ca1d40778dee0462006c0050042003403b96f2817f2efc219404d83aa08dc0df4027800a523c635845713c217ec10c804d004e1ea471b93550c46547427180bf01de094c0308398817f01cc3dc965502d22a8c0608799292d01362fd87a91c6e4d54039857b00420002013c5fb0f5238dc9aa807300d201340768c89191a15ec0f48b0102b202fc0399355152202f40348b010c8204b401340eda6aa01cc034804d0bf61ea471b80ed162604cc5878b110a264d34320812c81db17ec00280ed08ae27943b740ed80e602fc3208131017a03b2098ca9f154629942908eb281db4d54034804d01da19040968131179258949a6413182b206f4013851b196904b603488d881db330cb128eb30c822f1a026c0050c461ea402987150a661b343678971021a03b4323804d071902fe3379355000a188c3d485fb00e629b45fa812d180601a456c8e3717ee470c5ff845b017e14845fc412d800a17ec0ff84570c4601cc536935517ea074c3cc8be706d20ec442488b9290e1ea438184e30f2e11bc5ff40bf810200143118eb3269a2e341b3836f0c822fb2040c08103be38040968ccd122e14bc05f412da386020665b88e3199202040388e991922094454e812d199a1e840348b1516aa138c2728cbf02621f44189831f0a62296c6ff412d8102332474c8c9124a221243f688b900e2094454e8aa5196e238c28f886f09c6139465f893507ce04b458a82cb186a04440bd4081999232dc0388179012601840348c7b199a147c74c8c9104a20d5c54e92e109c61394040823b058632fa0bcce99199232dc58a852100e22a940ea88e319221e7c1288457153a0b2c97083b109c613944248cbf0fda50840988179005a30d418e8323287e318c5b78cc5183a5bd444282091802193c14642cb85963242180c40f07b90b2e61a8367162902fe6628b150a3a0564656872500e20a6455280bf004e0d3c1da8b1a843f4194833872d20c10736896912f0e5a449a0d3ca5108be2c520c6c0fb05ed061e0c683d482d72db45ae89cf13d64d32011c1cd08d25c5c011411da80e0932077c0b900f601cc00c807f1ad202849aa81d900c21ae407780b70e6a000410f895281df02e432f816a817301cc05c80ef0cbe00fcb6240ef800201cc05086b9016e1cd205cc0ef00e60e140ec8061016e11940628161017103be05080b7173102e630286bc814304fc03985fb070a0a6ca5582830032001401f82cb179e03145da813501722734077805903b20fdc0c386f7061202840b1811d0f5224d401085f50de2124c21986b5034e0682178c073070a0004b578699176a0bc402d82cb05d50bc634c80b7239e1ef207fc147028603fa165c061038650ea155c005246d09ce086826d800a1a42128c3a9199230d41288b15012601a455e8ccd269a147c65b425199920d9c9a68521196d09060e78355076108662fd80052b9507fe002868e83c301c453c41cd800a31aa06cc07101b106fe0e681d3160105de214800081cb1d04072416b8bf60f12096c08109ad035e22b825505562962018c93521e6439c7fa8031048242fa018c0d7114a43cc2e296af00e200042f488cf0f6e04b4018815523e609cc0a38435037e0a62096cff521e61714b578e9900e2) (q (ReplayFast.packedGroup 6 0x4b464a80af08ba51d40cc8cb4830b050c74c86cd0d9e01a43d08ae5184206141a7836b06aa2e6c60a819d00621d7c2889475033506761c481a1068e09bc11b419b9882083c11480bb021a1aac5fc8cb703334a2c30b41859d3230840348ae5041e050c36686cf0f42470c0088c41001a32dc9c685110a2e1d7c61f815b024a0cfa0adc6df081208da011c10d0682008a0a1c7430286056c7008c4082b73a640a18c2100d22b9438b8c1506aa1c5461f820f0a2e4e340948cb682871c5c74c8069028605dc60c41439d3201a40ad80a3028620cc420883b11721c540948cb7196a4d7409689c524fd056e3a18e0082873a6438a87170e0e01a40a18c1918e2325c0ad924d064e31620bbc35106ce2bda0adc1c7285e2c820a1c3a90e8a01a461682af0d7504e61d4965500d214f4b2e89411162204c09c822d063a0c8cb0f81992dea1b8490e864115ae0824b7c8afc82830494181411d823a3f4c0fe413980d22b8c1d48521055e4d3209bcae504823052011c005004503963ba80e4826752ac394412b80c209f2026c1d3009904a60028a5e821f01843734107835e043a07fce0103ca13cc9f995fd260d019e008806681f308c418d40e981f2091a072c781049d036624e84d281af04d494f40c3825208f2057ce991771027e665845f02a50226a1f8b0080e30644373403389e60042018c9a3002100b60cd82fc8023004400280332d8e00c41b685b30892326c181807102ee115c057802d2d8101c60198011000a00c47818303085e0db474c8a272d8e08142d98185060a10945148071131601840fd4031813e004400280332d8e0c0c01885b929264cdc04485db29da030c054963f01fd030e0088005006600c42dc95eb02b60a4c181817708ae262c0574089802200cc00280310b7257ac0ad829312e900c60bb8701000a022401882fc81131c042178005013e02244c080c313b6106406b40c381022ad422f8cb4815f001432695eb1331027e214841d002200cc002830305b619342dc8e4b089901c6002830503720942019c0330f4201c412686450c6a08ac072831e80e300cc0088005067a0c5c0f683030cd610c41858139069e193c27185e300d2186c040809f24c614a40e581ad26ce02bc33982a700e2117c28b8142815f04cc5ff8cc318f20cac5e4409f813e5944051c25303ae2c4a04fcbf502ba2854647407b8cca0572019c069002200141818645086205040198ab70616030c2e781f3033a06ac1da87170e2a597485e90df047225fa019c6cd0e82067c06c4031828e1ef2008ce99000a004403d80330c9200c41118001084a0c0c32584e3013e0d3c4d9409f89c6027c3d380a30d75027e3b380b1121e27ac0748cde8063001405781748023004403d864b000a027c09b86f704aa041c0a383ef01c208c414180010062264c17e9639045d004603d864b013e1bdc12a8107028e03841188283084a00443ee812b14025254117caa91efd04ae207842500f6027c07086490462192c1418c511bda57641409628820f1924557409f800a0a542148b29025501fe022824480f7041c13f822f013e01fc03d89670852027c002830300020b2c14782fd01f21ef213fc1070e020cb4a8e8107000a0c0c214827f08320fa48fc96d7005b00b4a10427f885200143248639046e1c0c181941f016e192c141801b16ea449c51690ca820f2f6c083951d0852001413f8302820f00145ed8303045e027c4b3810704ff10748fc4107845e027c9da85e3029e018400280490c96186c2128301145232d465b8515219619dc2d98005045e027c2f9896705221b84495946726be4e2c15b814f17b601141ad80f904fe041c17a830284ff09fc61742919d320aa2117c5b3000a15940da8303060a06e44c5822f17b509fe31c95e084f308c4168400b80160a4201cd17f230e3e548ba8039204103de030816d005e03dcb0e40b5828e539c109814500c21be4278940704fe1b9c05a92370585069e344834282bf057c87a402384f2008a038c071034d049613c8124853301c414c408980e2022206bc07101ad0d2e13c835c851f01c414742db84f20b6a19cc07106710c16038827906090c4e13c8312861709e4185431784f20c5a0e4c07103910b6603882d8852301c414841ed84f207b2108c279042108be038822e830b09e40c2410780e2041a154c071055106a603881a8837701c40dd422b84f208aa1a2c071098d081613c8204868709e424340b184f202c219fc0710915067e13c819e867b09e44f1432f80e20d32194c071092d071613c81c4827309e409c431f84f22a22184c2790f810bd613c8c56859709e456542c380e20e8a160c07116850ac60388b3a854309e444b429f80e21eea14dc0711dd50a3613c8a1e850b09e4426428184f2141a13ec2790f6509c6038884284a701c41e1402d84f200b2128c279081508ee0389754846f09e4696422d80e22932114c27914810896038943a843b01c4a06420b84f2082a10cc27913cd083e0388a7c83fb01c453a41f180e22a12017c279005d07a60388a62837f01c454541bd80e229ba0c3c071149105f60388a6882f301c4539416980e229aa0b3c07114e105760388a9082a701c4553414380e22a8209ec07114d904ce0388aa2826301c4529412d80e22a4a08fc071153104760388a4a823301c45274117850e) (ReplayFast.packedGroup 6 0x4d45e088dd00425abc9af89350002007409f94ab00ce1bdca94962f0d320bdc06682b080cf0014010801d004e0bc200ec005004e00fc041805901ad00668028ff30e5e401a002c02103fe0084b57801d00021ea400280b50dee0064136401d80421ea44cf8021003a5a94109401d8f52009c155801d0bea4ac405686e10dfe1aa41394057acc619a47d1402d805a00247ae80671782028402b4067882202147ae803f181200b422b8079016e024427189fb17822ed44d080c502c2044c3b183b52c0e418c03340799eba00b403c4085805a3d740ef8079976a0a6c1418bc10012015e83189a8805b26ec0088f5d11ba00241e58bcf115e04d402c8021134206d4208842705ca24d43bc8781257e060c2b580da801342fc7ae805708460024016403981061f3c4e3402d86c63d7200ac231295609ea004c41729664344004800107ae160447d81472966010ca558015007207fc4e38215020a00b201cd37305ba1dd44934009802a52cc0a38079008652ac004823104f22a1c46e8527042a0ac2004d4b32956000401c8671001232da03cc8991f2901ce17c8f9480af3d7451990ce804709540ba8072803f000c38040198cbe1ef434c400d80062312005c4e31d3201a40088007069e000c3d0899515c630cc28885170eb21c546184007800e000c3d08315062e580a003c00709e6001c271806900061e8400888350ec201e438b81290a22005427883b5001648fc0a3839f260e1fd416f970d06b20c62005c3b5014607bc65b8cb50f36156c45e884b05d604dc6104007800600c49da883480071e84367801f0016000c37b8031000e1d7c0e287150ba6031c2ca96a50579001e001800d0dda049400c83028007001c011800300164a7494689748047001c011839d0769008e00686cf0d9a08a400383b90605001e01880070dde003400587a100461d7c092830c80470034001800704aa05d45b784e3001601a43a28717034a475c35d8e010cb1001e0018007029d00660058e00800f001c3d0800b1c0200443af800d0092007c36680190fa24b1415e40198016380400686ef0281001e00c800300d2002c7008011001a1b3c3bf87450e2e086494e8007076a4fbc2c6814500464b4c04240238766123414b401984aa000e00c80bb0046015c14987150dde09d4a59800b000602fa05dc0bb0007008c0a3805705261c4c38b86cf0dde082c1ce82750dee002c36687a1000e02f400181a6817b0a5c5e0821b2a2502ee060802280af002c36786cd045200c43448189069e04343c080230dee1bbc700800709e24c1c0a3829913420e0494688f70675008e00586cd0d9e1e8401880230f0e1e0411480bb021a5474099843b086638044d040238046002c00f821129560c1c11a402380161b3436783af0fa24a740ad96d50d9e0f5c00582bd003d002e36686cf0046109c02b87430ea21d5428887a1017a0e240fc83b52d5e0b6404080010016475205ec6cd0d9e08a407e40578d9a1b3c02b810d04520a6400085391341015e3aa93bd0d9e1d0c3d0829307121d543668069017a015c0ce80e30352053a02bc5390e861e840d086df00ae01a457381f907121444065801e817b1d0c3d081a10dbe015c0348293071203a43aa80bd06922b9c0fc8511003e14e4065c9e909ca032c29982ba8197007c0348139023a115c22f94b71835015e36787430f42068436f829307121d5400f806900ae0b1c1a88367033a2be4577831d0261015e3a187a103421b741c487550d9a1b3c02b8c8301961d0c1498069003e1e841c486cf0eaa015c0ce81a10dba1b3464186df160a005496280f102634324272853913d103c617382d32026403424e9010817b06b40db81b9029a098c94a40578e861e8414983890eaa1b34034965d00ae4b0c0db81ad029a0b3c94a405785820b3200fc6cf00d21e8474c8143030a015c0788755003e02f45818c1906e206740c5401f81e21d548e186cf02861e8402b81a1046e17fc74c829300621b740fc8389030a1b3403490e1054a04c48ae8511002a053c8a890190d7a06ec641801f121904c636f82a5219203a4962923f226645544aa843f22a503c60a187a100ae3a641c482a50d9e050c02b82930f42068436e80690dbe00c43af8189219204c436692c5247e066411b85ff03f205dc8bf913d230245cc2cf80f10d42067c7ba81b3087e45a20cfd0c9203e067c1eb9164833f1a841e081f504c20a8c42791690fe6501c83541998a160d2c020929482ef01a48e18864826301a40c281430f42015c0d086df23860a4c018875f031243240a78f9502625b540bb82e1227a44e40cc84c5064244d20cccce519c6145c58f417790ca407a098c1430f42015c0d086cd0d9e056a05ec177033a0b1a02bc1990a22380436786cd045200c40a187a1033214443af834f0176043465b8bf90c9e1e1c0349675196a015c0cf8131017a52620cfc34f2caa138c73285e3075d015e36686cf021a32dc65a81990a223a6405d8bf9045201a409689c5192a015c5088ecd07ea0f6449a8c9c83333a6436686cf021a32dc1148199033e470cb3a8cb5014e0cba0cfc069161d066636686cf021a32dc05d8bf90452061474c8069033204c45818b1903a605dc3ce82c708ba066ca3a8b2283374a2c2ae41999d321b3436780bb021a32dc5fc8229030a01a41b383711832)))) (q (q (ReplayFast.packedGroup 6 0x232023c02509e6009402386f7050600c4017835300ca00840fb808b009e12ac25e80a70e6e041c20d8427032e0234112814904ad013e01284e3015a015c55a8cb5142a2fe2023c03104060194018802103ee00bc1a984c1015a18940c08a22807313cc012402f808e309401c402581160a0c0188021016200fc02d8025005e023c05294ab009e598a052c065050600c401080b1007e022c02d8025005e023c0fb8a23104605541a984b70b520f4c42c87e5057e02a43928181040606240524025804a04ac160408b80ca022c0a780310116596c047828301220892058c065029d022e04580a9806202c4010408b811601941418069277a51dc00182eb09c633b2046c08d0045022e00384270062596c2118065012a0bacb4d811a80cb0184032803105060b24b2d406580c20a0c37380450cd20874138808b044e133c032823100620084b3c80a90092312c1a9825f0e7102c603186250101029e7fe8287212502968428fee813f0b5c17482ed1fe606247f74063801e332c0318c93013e03fc632831d186d027e0318c93001e332c0ef8b1702a6020448b8a05195d018e00783b91995015e99b8036801f02043cd815308be15540078b170036027c649806300ad027e2aa800f00362c5c0a98081076a0d3c053400f83b2498c00784f1198232e40a9808108be07540498c7d1cda331c0b184e30aaa027c1a780a504ee02c4288806b01bd003e0a9800f00d6020406f85550122006a007c0bd05fe003a05ec15303aa020422f9723116e478c459926d05fe053c58b810904d1015e5e680810f36054c22f81d50aaa324c9a689330156066c601402384aa00c4010800101422464338900321e6008cb1c82ed00ae06c201cd2cd00690016002803880f7001403d4081800a0202024c005009101d600280748177001414c40b5800a096a056c005196d02ae0028338814300145b7409f800a072204bc0051795023600280f8810f00140c14085800a049a041c005125d01e6002832880ef00141114071800a06d2037c00514b501b600288fc80a300142fe403b800a047a01ac701000a01e4028870100da433401a842f004100d68978f6b18161ffc3f1803505de16bc30d8047082e10b488281cd224e045c01d94f321323e8c1418221097e025a036c00502ea09545b7806780ce108c0004067885e0176338802080a30014211800100a2400a02acf6f0e5a3da2028c42f00ee0082027c005084601dc000404b800a268201bc0050605006600294e7009e1bdc0878019052e012c7fa8f4d006e3f9c803834f01a20144022802100aa49ec396884f2002216c20d82451ff200ac043931d01de10d41dc834480970114122804a80ab00847a68ff50e0a3f9a028c28300e2596a00cc005009e1bdc334801901921d8400080810a4e027a00cc08f0cd2013c01094e70dee106c11d828300a23d347fa80191ff200dcabe404b8056012a028cb290095013eb57801080970a0c0258147004d012e9ce90f6804700040118671074d00ee01394e70042108c000804b00763da45a391271582440a01dc00500421cb4000802729ce169c35b803b05c632dc1988c6c807700d410394f30ff2441446882430ce20d7a013c021004e00ec878872d1ec200d42d386b7022e422c33490d30ec248d414587fd119611848768ba5008a02dc8f3403b804e3d8401a80210b4e011421381930836000437390e905061804103868b0fee1fec42d88db00da434c334824521164c7422e843700de439c08a9058804f009c0c986e705064e72013c02709763da4865823f2085009e00282b9004232dc013803b15ba0a2c39b866921bd00ee0b981230e5a2b7442a8697050622b496a86e709ea05c4295402785720084013812301da2b7434d9093051619a486d4027804244647b48add0c4a0acc865402180423db40138147000a009c891803b009243d201dc0211eda009c01d849d031a446a01dc005219e00ec898900500423db402785b500a208cc2f6906480a34014013949503d64e8414190b905ce438c0c88054809f433c01d9131200a00f401380211eda01048968505055a55d4832949505ce0b5402e828321c642e40c4816d01165694113403ba19e00ec83284b50cce401201dc4b5200a009c0108f6d219e017402081e70462020a010c02100d65a4c01d804f082e441c2118001200a44b412a8051050648ac07a87f720ca1edc60382012e2e43fa028c03b021e009a027c02702be012e141810e8077008403596930076057c14189748077009c14e8021a19e00ec87a806b004e401411f8165208600840af90e305aa0bbc87f8283217244c402790170d5216d4b8b830f01ca08a40fc403ba9ce009e01d91231f4a009c7b690cf200a0bb411f804b04aa2d2a025c0271eda08fc7d286f7226252140e084ad0096014488d94c521fd00ee046802780ce009c01d9122804f009c802806721ea3e9425b90cf0a0a0bb41199065133602ac56e4027a00a019c87a8fa5004e448cad790ce804f019c87a90050b623e94867847d004e1ffa033c00500ce448c03cc14900e9019ea5584e304c9009e42b80268077009c42c88011f4a43d480285b10076433c5e88bcf20c900ee8028fa5225a24148674027a1ea3e9401d921522621bdc89689a707a1008687a8051148a16c4802401d886a0652002c027000a) (ReplayFast.packedGroup 6 0x9540ba84f3025e01dc0a581e31365007600e801300421ef49ce401d802658e400e800a80430014080401d83ba01cc81b4009829e0016002801d00620024167829700060252002c005296600760048b290015002600e802100460f2c005806b29a60964004402380860912010c01d296600e200ec00b003a00ac00280610082009c0028e990016007401580030386018400c8041253a19a491f80f6803b0014007c041048900160078013000a58e200ac61305aa0bb47c9400f801601ac00482ed1f310016002823100d604d45e08015005a003c000400584620f8c11896a5178227e401f8c09126a2ed402c807111ba004cb52803d003a5abc00080bb000a100c146841b1d3212642da802513b625e200ec03117822ed40098233084e10444dd804b02261de43c08e99010e009410f8323004253cc82d400f803a02ea006c00d1d322fd2006c0230aaa004401783a9002604f45c6803315b24e3c0078003013a0abc9c68517001a2ff2019c013016e2e32011c03300262e4405b80228067077c011cad917f200bc01181d30066002c56d935d10921fb401d81110a4a05ea011c00b02ce00ec1d4803300461eac017879d03be13cc9ca8bf9030e14bc08886bf039e13fc0de403b80c600ce8e18bfe805f00bc05c8b44805f08c4017402980162afc00c8028805f3a6409e8081005e00945a28bff2386300c019806b03be2b649e1836f108a209cb578917274e03fc22b96e917f62fbc73286d9018500ce0178bff2386300c01281d3010200cc56c93c310921f5c188891717ed00ce01781df17fd00be0408025168a2fe4019802f2656117c09e4033804a2fe456c806900664944424813d180622e428f927e806700945a2802f8646002a013c0031e3a048474c8150804705e41b481688033051c00c817504aa008c009802729a62d445b3802f2386077c02f402f80262ce45b68521016e2b1a013c013005e006401a802302ea1d6c12a8b3917c20bbc01380110c7219243d58284805f00ec00c817504aa028401780010046011c01a80330089011e00c817504aa008c8008f4d0076534c7fa956916ce213c25187b71ffa03ec4be952907c23fda022c021265a1044023403b828e008c00c91270026400c0ba803b29a658e4879403ba19a00d4897807d21e5008e0a3803b0ac200640ba842d004500ee00c8147084e0954000817500ed006601d8147084e006201dc031028e0114a7380210dee00ea022c14700321044a7380210dee004c023804521a23dbc07980d522110116a7386f70042051c00c8061008a10440238013004e0bbc8f390bf21860a244ed9584808f004c8008ff5200e3fe425d82b92b0900eeb738055265a08fc0098be10e5a2d42017c03100b90096644804702ba013c012802f0102144c272927f1162228401d80631602322c0bf84fc8077011c0ae804f005e0204289927f11622284272809300765774637403b88f25084645402f8102004c017803b016e02ba01dc02f191a076403a8061009e138c29a8234805f011c012800f008e057422f81d5004a01b40278b5d002600bc45a88b3116e4964412926d119a478c4708c890a3e07545db8c8d16022fd401d893318de1c343f384b9253500ee22f81d500da548c19b834f056a002c02686bf022209740d182fb0666090c06e402f88be49fc9df851f1605009602380250026001c034805303d204641c0800b037e055c03d803b0f36001c1a7802f0259014e012805300d2011c01284f501462714644800b000e0d3c040927f116649b4044404f804a01ec012804f000e01a4051804700ae2c0428b8559069e22cc936800b287e322202bc04f004a014e008800d1919013e023802516ba004c0ae8bb7016e0754036807b0102157c92c8bf5001e2c040c780ab18dd01360b8806d00161ee40174047991e00960408c891c02470c031879503be2c040ae804d0a5e32343858159004900e63de800a80530bac005402584ce002e00580250772307a012c00b238630dc0f080830752077c7008ae30f7214449e1925f1091002e005820f1d32307c6198025001602040148c45271e237a014ce99183e009400580811866001c05b834f15ca4e340058081186600449c78517188a003461f40258016004c5cd400b80262e6400580b715c5002e619852100163a6461981d10102020cb918171183e4d341a7800725160a7a005cc3303a2020404185212e4622f4425803900163a6460f8025278607c2012cc1f18660204290817100224e341a788d9009e0092005cc3303a2020404185212e4622c445080130022001c3d0800b0006011c01480532d720df45cf8b9d12122e52029c007069e30cc0e8808101061484b9188bd1096511460f40399866074404080830a425c8c45e884b00262e2c01c96b9000e307c1a7944480732fb40408c3302fa4e3c01c404f84d60a5a023c00300a500e674c8c1e805f044429d4025800e0ed44994013807200dc012801309e200ba009c2830062008400980ad0c4a00e404580470792023c01284e30132540cb0980790b0e15fc27896d70526109c184402f81a619ac06782e4802700e4023802f004a022c032828300ae5a6c92b84270136013c00994c5016600da02bc02f004a019437b804f01ce13c402382832a520b040348094809f00e4023802f0116106c213809b007e)) (q (ReplayFast.packedGroup 4 0x64b52803b00663c7435386e30012085c06c8016801f002c00096a50076496c00d80190066008c25a83cd10aa227c42c87cd046200ac00784e900520ae42619231042e005a00dc001001617e43de8003155e00fa000c03d0102019c040803d00620174000803b004208c412a801b002e53242e280b5119e083421a85f08037007c02080b7084e006c01640218042038401a4021807a00640178231007622940aa820d29ba0c942bb85c5109e008400b8889280e2604261813b001101063d58602807f009c555802e800b0014369400da846003201ec005200500ee0028ff4806700147ff402f800a3dfa016c005200100a60028f4c804f00147f84023800a401a010c0051fb9005e0028ff6801300147fe40079fe6001600b8007000a00240ba83592d4a008400a802b004d00562ea80228013004c00a96390012002a00ac0490016001c00a402780264e7200bc00504aa002c11896a50012004cb1c4009800e42c416a90be800f002401380070016005c0044027801203ac00496a50069001e2de8006802f005c1754007800e2aba004c009000a009c0058b290d5204bc19a40278012004c38e8005004e053c27186f70051009e002800b058a3e5417989f2803b01dc0b5400980fe007400440238b6a014200ec01d0dee138c354834f000a) (q (ReplayFast.packedGroup 3 0x9c3de802f000a027c00e8006800300040b7402380020e5a010c00111b1007600089448037000416740178002025a00ac001010900460008ad2801f00040ed40098002040a001c1e9000300040048027000601bc00a85b51d32002c1508025064617da001c009001e0004013801900063a64030802500160c8c2fb8aff0039003e00780090dee0042007c00f0023002c0008e99004a009c0a783230bee2f049af400f800200f404084e3004e13cc0058e9900220014012805d064626ca004c0390032002c000870112ce4ed40138b29005601c489f93eb0dc22474125837f28f60094191801c8003003c00180010036) (ReplayFast.packedGroup 2 0x3a6400080130012009a000c0012386077c005802306ea001a000c01900020bfc0098021000e005400e8313001d000601b8005049200342f18013002a01ac00c80910026005c32b80a3002200840008e650216000a002c0190016007c00e80070036001200cc00b0032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33248 : (runProg 6 (evenMask 217) (s33248,get4 s33248 0) p33248).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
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
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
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
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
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
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h24 h36 h70 h76 h82 h88 h90 h92 h100 h102 h106 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33248 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3496,(R (R (R Z7211 u24 24) u82 82) u88 88),(R u1 Z3 1)⟩,⟨Z886,(R (R Z4568 u36 36) u100 100),Z886,Z886⟩,⟨Z1897,(R (R Z5470 u36 36) u100 100),Z1897,Z1897⟩,⟨(R u49 Z2706 49),(R (R Z6360 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u76 Z184 76),Z3691,Z7387,(R u76 Z184 76)⟩,⟨Z1075,(R Z4822 u90 90),Z1075,Z1075⟩,⟨Z2104,Z5683,Z2104,Z2104⟩,⟨Z2888,(R Z6462 u92 92),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z449 65),Z3875,(R (R Z7539 u24 24) u88 88),(R u65 Z449 65)⟩,⟨Z1350,(R (R Z5138 u36 36) u100 100),Z1350,Z1350⟩,⟨Z2326,Z5883,Z2326,Z2326⟩,⟨(R u124 (R Z3121 u92 92) 124),Z6602,(R u124 (R Z3121 u92 92) 124),(R u124 (R Z3121 u92 92) 124)⟩⟩,⟨⟨Z703,(R (R Z4274 u36 36) u100 100),(R Z7683 u92 92),Z703⟩,⟨Z1535,Z5303,Z1535,Z1535⟩,⟨(R u113 Z2527 113),(R Z6172 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3254 127),(R Z7043 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3560,(R (R Z7235 u82 82) u92 92),(R u65 Z26 65)⟩,⟨Z953,(R Z4650 u106 106),Z953,Z953⟩,⟨(R u102 Z1962 102),(R (R Z5535 u90 90) u106 106),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2762,(R (R Z6380 u24 24) u88 88),Z2762,Z2762⟩⟩,⟨⟨(R u102 (R u70 Z282 70) 102),Z3733,(R Z7423 u92 92),(R u102 (R u70 Z282 70) 102)⟩,⟨(R Z1154 u24 24),(R (R Z4863 u36 36) u100 100),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2140,Z5746,Z2140,Z2140⟩,⟨(R u49 Z2932 49),(R Z6487 u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z3986,(R (R Z7558 u24 24) u88 88),(R (R Z510 u90 90) u106 106)⟩,⟨Z1399,(R Z5173 u106 106),Z1399,Z1399⟩,⟨Z2361,Z5994,Z2361,Z2361⟩,⟨(R u127 Z3166 127),Z6639,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4378 u90 90),Z7723,(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5336 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2543 49),(R Z6204 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 (R u124 Z3291 124) 127),(R (R Z7091 u24 24) u88 88),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3614,(R Z7279 u82 82),(R u65 Z63 65)⟩,⟨Z985,Z4710,Z985,Z985⟩,⟨Z2010,(R (R Z5568 u90 90) u106 106),Z2010,Z2010⟩,⟨Z2794,(R Z6402 u92 92),Z2794,Z2794⟩⟩,⟨⟨(R u15 Z320 15),Z3769,(R (R (R Z7503 u24 24) u88 88) u92 92),(R u15 Z320 15)⟩,⟨Z1273,(R Z5059 u90 90),Z1273,Z1273⟩,⟨Z2156,(R (R Z5778 u36 36) u100 100),Z2156,Z2156⟩,⟨(R Z2986 u60 60),Z6527,(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R u76 Z600 76),Z4126,Z7581,(R u76 Z600 76)⟩,⟨Z1492,Z5205,Z1492,Z1492⟩,⟨(R Z2397 u106 106),(R Z6103 u82 82),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3208,Z6683,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z752 79),Z4438,Z7829,(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5374 u36 36) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2595 49),(R Z6248 u92 92),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3325,Z7123,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3647,(R (R Z7316 u24 24) u88 88),(R u65 Z126 65)⟩,⟨Z1032,Z4781,Z1032,Z1032⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z5613 u36 36) u100 100),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u127 Z2841 127),Z6434,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u70 Z380 70),Z3823,(R (R Z7519 u24 24) u88 88),(R u70 Z380 70)⟩,⟨Z1296,(R Z5104 u90 90),Z1296,Z1296⟩,⟨Z2241,Z5836,Z2241,Z2241⟩,⟨(R u127 (R u124 Z3051 124) 127),Z6559,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4186,(R Z7646 u92 92),(R u79 Z647 79)⟩,⟨Z1509,Z5264,Z1509,Z1509⟩,⟨Z2491,Z6135,Z2491,Z2491⟩,⟨Z3228,(R (R Z6796 u24 24) u88 88),Z3228,Z3228⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4502,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1789 u36 36),Z5412,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2645,Z6319,Z2645,Z2645⟩,⟨Z3417,(R (R Z7176 u82 82) u92 92),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3510,(R (R Z7215 u82 82) u92 92),(R u1 Z8 1)⟩,⟨Z917,(R (R Z4576 u36 36) u100 100),Z917,Z917⟩,⟨(R u102 Z1905 102),(R Z5509 u90 90),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2731 113),(R (R Z6366 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z218 u6 6),Z3697,(R (R Z7400 u24 24) u88 88),(R Z218 u6 6)⟩,⟨Z1085,Z4834,Z1085,Z1085⟩,⟨Z2109,(R (R (R Z5710 u36 36) u100 100) u106 106),Z2109,Z2109⟩,⟨Z2899,(R Z6467 u92 92),Z2899,Z2899⟩⟩,⟨⟨Z459,Z3881,(R (R Z7545 u24 24) u88 88),Z459⟩,⟨Z1361,Z5144,Z1361,Z1361⟩,⟨Z2343,(R Z5964 u82 82),Z2343,Z2343⟩,⟨(R u63 Z3126 63),Z6608,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u70 Z708 70),(R Z4288 u106 106),Z7688,(R u70 Z708 70)⟩,⟨Z1542,Z5311,Z1542,Z1542⟩,⟨(R u113 Z2531 113),(R (R (R Z6180 u24 24) u82 82) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3258 127),(R Z7052 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3578,(R Z7241 u82 82),(R u65 Z30 65)⟩,⟨Z965,(R Z4658 u106 106),Z965,Z965⟩,⟨(R u102 (R u70 Z1966 70) 102),(R Z5539 u90 90),(R u102 (R u70 Z1966 70) 102),(R u102 (R u70 Z1966 70) 102)⟩,⟨(R Z2774 u38 38),(R (R Z6386 u24 24) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u102 (R u70 Z286 70) 102),Z3742,Z7440,(R u102 (R u70 Z286 70) 102)⟩,⟨Z1174,(R Z4876 u106 106),Z1174,Z1174⟩,⟨Z2144,(R (R Z5763 u36 36) u100 100),Z2144,Z2144⟩,⟨(R u113 Z2947 113),Z6495,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z531 15),Z4006,(R (R Z7562 u24 24) u88 88),(R u15 Z531 15)⟩,⟨Z1452,Z5183,Z1452,Z1452⟩,⟨(R Z2372 u38 38),Z6000,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3185,Z6650,Z3185,Z3185⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4396 u90 90) u106 106),Z7729,(R u15 Z739 15)⟩,⟨Z1606,Z5341,Z1606,Z1606⟩,⟨(R u49 Z2547 49),(R Z6212 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 (R u124 Z3295 124) 127),Z7097,(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3618,(R Z7286 u82 82),(R u65 Z70 65)⟩,⟨Z1006,Z4753,Z1006,Z1006⟩,⟨Z2019,(R Z5573 u90 90),Z2019,Z2019⟩,⟨(R u102 Z2798 102),Z6407,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u79 Z335 79),Z3787,(R (R (R Z7507 u24 24) u88 88) u92 92),(R u79 Z335 79)⟩,⟨(R Z1282 u90 90),(R Z5066 u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2198,(R (R Z5783 u36 36) u100 100),Z2198,Z2198⟩,⟨Z2990,Z6535,Z2990,Z2990⟩⟩,⟨⟨(R u76 Z609 76),Z4142,Z7607,(R u76 Z609 76)⟩,⟨Z1496,(R Z5224 u90 90),Z1496,Z1496⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6114 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3214,Z6703,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z757 79),Z4454,Z7845,(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5378 u36 36) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2608 49),Z6275,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3352,Z7133,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3663,(R Z7332 u92 92),(R u65 Z130 65)⟩,⟨Z1048,(R Z4799 u90 90),Z1048,Z1048⟩,⟨(R u102 Z2059 102),(R Z5634 u106 106),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u127 Z2850 127),Z6442,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z404 u88 88),Z3830,(R (R Z7523 u24 24) u88 88),(R Z404 u88 88)⟩,⟨Z1300,(R Z5111 u90 90),Z1300,Z1300⟩,⟨(R (R (R Z2266 u12 12) u36 36) u60 60),(R Z5844 u106 106),(R (R (R Z2266 u12 12) u36 36) u60 60),(R (R (R Z2266 u12 12) u36 36) u60 60)⟩,⟨(R u127 Z3062 127),Z6568,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4210,(R Z7656 u92 92),(R u79 Z658 79)⟩,⟨Z1513,(R (R Z5271 u36 36) u100 100),Z1513,Z1513⟩,⟨Z2503,Z6143,Z2503,Z2503⟩,⟨(R u63 Z3235 63),(R (R Z6802 u24 24) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z793 79),Z4522,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1810,(R (R Z5424 u90 90) u106 106),Z1810,Z1810⟩,⟨(R (R Z2671 u36 36) u60 60),Z6334,(R (R Z2671 u36 36) u60 60),(R (R Z2671 u36 36) u60 60)⟩,⟨Z3452,(R (R Z7190 u82 82) u92 92),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3528,(R Z7221 u82 82),(R u1 Z18 1)⟩,⟨Z934,(R (R Z4588 u36 36) u100 100),Z934,Z934⟩,⟨(R u102 (R u70 Z1954 70) 102),(R Z5521 u90 90),(R u102 (R u70 Z1954 70) 102),(R u102 (R u70 Z1954 70) 102)⟩,⟨(R u113 Z2739 113),(R (R Z6371 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3704,(R (R Z7404 u24 24) u88 88),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1111,(R (R Z4849 u36 36) u100 100),Z1111,Z1111⟩,⟨(R Z2130 u106 106),(R (R Z5714 u36 36) u100 100),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z2909 u88 88),(R Z6474 u92 92),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z478,Z3886,(R (R Z7549 u24 24) u88 88),Z478⟩,⟨Z1382,(R (R Z5152 u36 36) u100 100),Z1382,Z1382⟩,⟨Z2348,Z5978,Z2348,Z2348⟩,⟨(R u127 Z3151 127),Z6622,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u70 Z714 70),Z4298,Z7693,(R u70 Z714 70)⟩,⟨(R Z1549 u90 90),Z5323,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2535 113),(R (R Z6188 u82 82) u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3262 127),(R (R Z7068 u24 24) u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨Z35,Z3587,(R Z7247 u82 82),Z35⟩,⟨Z970,Z4678,Z970,Z970⟩,⟨(R u102 (R u70 Z1970 70) 102),(R (R (R Z5546 u36 36) u90 90) u100 100),(R u102 (R u70 Z1970 70) 102),(R u102 (R u70 Z1970 70) 102)⟩,⟨Z2781,(R (R Z6391 u24 24) u88 88),Z2781,Z2781⟩⟩,⟨⟨(R u70 Z290 70),Z3758,(R (R Z7491 u24 24) u88 88),(R u70 Z290 70)⟩,⟨(R Z1180 u88 88),(R Z4885 u106 106),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2148,(R (R (R Z5768 u36 36) u100 100) u106 106),Z2148,Z2148⟩,⟨(R u113 Z2956 113),Z6504,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4022 u106 106),(R (R Z7566 u24 24) u88 88),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1470,(R Z5194 u90 90),Z1470,Z1470⟩,⟨Z2377,Z6008,Z2377,Z2377⟩,⟨Z3196,Z6659,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z744 79),(R Z4408 u90 90),Z7758,(R u79 Z744 79)⟩,⟨(R Z1630 u24 24),(R (R Z5353 u36 36) u100 100),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2551 49),(R Z6220 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3299 127),(R Z7108 u92 92),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3633,Z7305,(R u1 Z92 1)⟩,⟨(R (R Z1020 u82 82) u92 92),(R (R Z4758 u36 36) u100 100),(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨Z2027,(R Z5583 u90 90),Z2027,Z2027⟩,⟨(R u63 Z2808 63),Z6414,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3794,(R (R (R Z7511 u24 24) u88 88) u92 92),(R u79 Z344 79)⟩,⟨Z1287,(R Z5074 u90 90),Z1287,Z1287⟩,⟨Z2219,(R Z5819 u106 106),Z2219,Z2219⟩,⟨(R (R Z3016 u90 90) u106 106),Z6542,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R (R u76 Z616 76) u92 92),Z4158,(R Z7633 u92 92),(R (R u76 Z616 76) u92 92)⟩,⟨Z1501,(R Z5234 u90 90),Z1501,Z1501⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6119,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3220,(R Z6753 u82 82),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4474 u36 36) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5397 u106 106),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2622 113),(R (R Z6294 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3392,Z7157,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3670,Z7345,(R (R Z163 u12 12) u36 36)⟩,⟨Z1063,Z4809,Z1063,Z1063⟩,⟨(R u102 Z2071 102),(R Z5656 u106 106),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2871,Z6448,Z2871,Z2871⟩⟩,⟨⟨(R u1 Z426 1),Z3848,(R (R Z7527 u24 24) u88 88),(R u1 Z426 1)⟩,⟨Z1304,(R Z5120 u106 106),Z1304,Z1304⟩,⟨(R u124 (R u76 Z2278 76) 124),(R Z5851 u106 106),(R u124 (R u76 Z2278 76) 124),(R u124 (R u76 Z2278 76) 124)⟩,⟨(R u124 Z3105 124),Z6575,(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨Z671,Z4238,(R Z7673 u92 92),Z671⟩,⟨Z1517,(R (R Z5276 u36 36) u100 100),Z1517,Z1517⟩,⟨(R u49 Z2510 49),Z6151,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3244 63),(R Z6818 u92 92),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4534,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1815 u100 100),(R Z5436 u106 106),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2680,Z6348,Z2680,Z2680⟩,⟨Z3460,(R (R (R (R Z7203 u24 24) u82 82) u88 88) u92 92),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3540,(R (R Z7227 u82 82) u92 92),(R u65 Z22 65)⟩,⟨Z949,Z4630,Z949,Z949⟩,⟨(R u102 Z1958 102),(R Z5528 u90 90),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2750,(R (R Z6375 u24 24) u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z239 65),Z3722,(R (R Z7408 u24 24) u88 88),(R u65 Z239 65)⟩,⟨Z1129,Z4856,Z1129,Z1129⟩,⟨Z2135,(R Z5734 u106 106),Z2135,Z2135⟩,⟨(R u49 Z2914 49),(R Z6480 u92 92),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z484,Z3955,(R (R Z7553 u24 24) u88 88),Z484⟩,⟨(R Z1392 u92 92),(R Z5165 u106 106),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2354,Z5987,Z2354,Z2354⟩,⟨(R u127 Z3162 127),Z6631,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z720,(R (R Z4330 u36 36) u100 100),Z7712,Z720⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5330 u36 36) u90 90) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2539 113),(R Z6196 u82 82),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3268 63),(R (R Z7085 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3594,(R Z7267 u82 82),(R u1 Z43 1)⟩,⟨Z978,Z4692,Z978,Z978⟩,⟨Z2001,(R (R Z5559 u90 90) u106 106),Z2001,Z2001⟩,⟨(R u102 Z2789 102),(R (R Z6396 u24 24) u88 88),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u70 Z294 70),Z3762,(R (R Z7499 u24 24) u88 88),(R u70 Z294 70)⟩,⟨Z1248,Z4897,Z1248,Z1248⟩,⟨Z2152,(R (R (R Z5773 u36 36) u100 100) u106 106),Z2152,Z2152⟩,⟨Z2971,Z6515,Z2971,Z2971⟩⟩,⟨⟨(R u79 Z556 79),Z4034,(R Z7572 u92 92),(R u79 Z556 79)⟩,⟨Z1480,(R (R Z5198 u36 36) u100 100),Z1480,Z1480⟩,⟨(R u102 Z2388 102),Z6022,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3200,Z6668,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z748 79),Z4422,Z7811,(R u79 Z748 79)⟩,⟨(R (R Z1657 u88 88) u92 92),(R Z5366 u106 106),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u113 Z2572 113),(R Z6228 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3319,(R Z7114 u92 92),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3641,(R (R Z7310 u24 24) u88 88),(R u65 Z115 65)⟩,⟨Z1025,(R (R Z4774 u36 36) u100 100),Z1025,Z1025⟩,⟨Z2038,(R Z5601 u106 106),Z2038,Z2038⟩,⟨(R u63 Z2826 63),Z6423,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),Z3811,(R (R Z7515 u24 24) u88 88),(R (R Z374 u6 6) u24 24)⟩,⟨Z1292,(R (R Z5092 u36 36) u100 100),Z1292,Z1292⟩,⟨Z2236,Z5824,Z2236,Z2236⟩,⟨(R u63 Z3037 63),Z6548,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4170,(R Z7639 u92 92),(R u15 Z622 15)⟩,⟨Z1505,Z5247,Z1505,Z1505⟩,⟨Z2476,Z6127,Z2476,Z2476⟩,⟨Z3224,Z6776,Z3224,Z3224⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4488 u106 106),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1765,Z5403,Z1765,Z1765⟩,⟨(R u113 Z2633 113),Z6307,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3399,Z7166,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3686,Z7356,(R u76 Z172 76)⟩,⟨Z1070,(R (R (R Z4816 u36 36) u90 90) u100 100),Z1070,Z1070⟩,⟨Z2083,(R (R Z5668 u36 36) u100 100),Z2083,Z2083⟩,⟨(R Z2883 u24 24),(R Z6455 u92 92),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u65 Z440 65),Z3866,(R (R Z7532 u24 24) u88 88),(R u65 Z440 65)⟩,⟨Z1308,Z5132,Z1308,Z1308⟩,⟨Z2303,Z5859,Z2303,Z2303⟩,⟨(R u124 Z3114 124),Z6594,(R u124 Z3114 124),(R u124 Z3114 124)⟩⟩,⟨⟨(R Z695 u6 6),(R Z4260 u90 90),(R Z7678 u92 92),(R Z695 u6 6)⟩,⟨Z1528,(R Z5293 u106 106),Z1528,Z1528⟩,⟨(R u49 Z2518 49),Z6162,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3250 127),Z6836,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4558 u36 36) u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1892 u38 38),(R (R (R Z5466 u36 36) u100 100) u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u124 Z2688 124),(R (R (R Z6355 u24 24) u88 88) u92 92),(R u124 Z2688 124),(R u124 Z2688 124)⟩,⟨Z3489,(R (R (R Z7207 u24 24) u82 82) u88 88),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3498,(R (R (R Z7212 u24 24) u82 82) u88 88),(R u1 Z4 1)⟩,⟨Z887,(R (R Z4570 u36 36) u100 100),Z887,Z887⟩,⟨(R u102 Z1899 102),(R (R Z5472 u36 36) u100 100),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2707 49),(R (R Z6362 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z190 u100 100),Z3692,Z7393,(R Z190 u100 100)⟩,⟨Z1076,(R Z4823 u90 90),Z1076,Z1076⟩,⟨Z2105,(R Z5689 u106 106),Z2105,Z2105⟩,⟨Z2891,(R Z6463 u92 92),Z2891,Z2891⟩⟩,⟨⟨(R u65 Z450 65),Z3878,(R (R Z7542 u24 24) u88 88),(R u65 Z450 65)⟩,⟨Z1355,(R Z5141 u106 106),Z1355,Z1355⟩,⟨Z2327,Z5959,Z2327,Z2327⟩,⟨(R u124 (R Z3122 u92 92) 124),Z6603,(R u124 (R Z3122 u92 92) 124),(R u124 (R Z3122 u92 92) 124)⟩⟩,⟨⟨Z704,(R (R Z4276 u36 36) u100 100),(R Z7684 u92 92),Z704⟩,⟨Z1536,Z5306,Z1536,Z1536⟩,⟨(R u113 Z2528 113),(R Z6176 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3255 127),(R Z7046 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3561,(R (R Z7236 u82 82) u92 92),(R u65 Z27 65)⟩,⟨Z960,(R Z4652 u106 106),Z960,Z960⟩,⟨(R u102 (R u70 Z1963 70) 102),(R Z5536 u90 90),(R u102 (R u70 Z1963 70) 102),(R u102 (R u70 Z1963 70) 102)⟩,⟨Z2764,(R (R Z6382 u24 24) u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u102 (R u70 Z283 70) 102),Z3735,(R Z7429 u92 92),(R u102 (R u70 Z283 70) 102)⟩,⟨Z1167,(R (R Z4864 u36 36) u100 100),Z1167,Z1167⟩,⟨Z2141,Z5751,Z2141,Z2141⟩,⟨(R u113 Z2940 113),(R Z6488 u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z512,(R Z3994 u90 90),(R (R Z7559 u24 24) u88 88),Z512⟩,⟨Z1405,(R Z5174 u106 106),Z1405,Z1405⟩,⟨Z2364,Z5995,Z2364,Z2364⟩,⟨Z3175,Z6643,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z4382 u36 36) u90 90) u100 100),Z7725,(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5337 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2544 49),(R Z6207 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3292 127),(R (R Z7092 u24 24) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3615,(R Z7282 u82 82),(R u65 Z65 65)⟩,⟨Z986,Z4718,Z986,Z986⟩,⟨Z2013,(R (R Z5569 u90 90) u106 106),Z2013,Z2013⟩,⟨(R u102 Z2795 102),(R Z6403 u92 92),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u79 Z328 79),Z3771,(R (R (R Z7504 u24 24) u88 88) u92 92),(R u79 Z328 79)⟩,⟨Z1274,Z5061,Z1274,Z1274⟩,⟨Z2189,(R (R Z5779 u36 36) u100 100),Z2189,Z2189⟩,⟨(R Z2987 u60 60),Z6528,(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨(R u76 Z602 76),Z4128,Z7584,(R u76 Z602 76)⟩,⟨Z1493,Z5207,Z1493,Z1493⟩,⟨Z2401,(R Z6104 u82 82),Z2401,Z2401⟩,⟨Z3209,Z6691,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z753 79),(R Z4442 u106 106),Z7833,(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5375 u36 36) u100 100) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2596 49),Z6255,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3326,Z7127,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3649,(R (R Z7317 u24 24) u88 88),(R u65 Z127 65)⟩,⟨Z1037,Z4788,Z1037,Z1037⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z5614 u36 36) u100 100),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u127 Z2846 127),Z6436,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u70 Z383 70),Z3826,(R (R Z7520 u24 24) u88 88),(R u70 Z383 70)⟩,⟨Z1297,(R (R (R Z5105 u36 36) u90 90) u100 100),Z1297,Z1297⟩,⟨Z2242,(R Z5838 u106 106),Z2242,Z2242⟩,⟨(R u127 Z3056 127),Z6563,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4190,(R Z7647 u92 92),(R u79 Z648 79)⟩,⟨Z1510,Z5267,Z1510,Z1510⟩,⟨Z2498,Z6138,Z2498,Z2498⟩,⟨Z3229,(R (R Z6799 u24 24) u88 88),Z3229,Z3229⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4510,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1791,Z5414,Z1791,Z1791⟩,⟨Z2647,Z6320,Z2647,Z2647⟩,⟨Z3418,(R Z7177 u82 82),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3517,(R Z7216 u82 82),(R u1 Z9 1)⟩,⟨Z922,(R (R Z4578 u36 36) u100 100),Z922,Z922⟩,⟨Z1911,(R Z5510 u90 90),Z1911,Z1911⟩,⟨(R u113 Z2732 113),(R (R Z6367 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3699,(R (R Z7401 u24 24) u88 88),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1094,Z4838,Z1094,Z1094⟩,⟨Z2121,(R (R Z5711 u36 36) u100 100),Z2121,Z2121⟩,⟨Z2906,(R Z6470 u92 92),Z2906,Z2906⟩⟩,⟨⟨Z465,Z3882,(R (R Z7546 u24 24) u88 88),Z465⟩,⟨Z1364,Z5147,Z1364,Z1364⟩,⟨Z2344,Z5970,Z2344,Z2344⟩,⟨(R u63 Z3127 63),Z6611,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z709,Z4290,Z7690,Z709⟩,⟨Z1546,(R Z5313 u90 90),Z1546,Z1546⟩,⟨(R u113 Z2532 113),(R Z6184 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3259 127),Z7058,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3579,(R Z7243 u82 82),(R u65 Z31 65)⟩,⟨Z966,(R Z4660 u106 106),Z966,Z966⟩,⟨(R u102 Z1967 102),(R (R (R Z5543 u36 36) u90 90) u100 100),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2775,(R (R Z6387 u24 24) u88 88),Z2775,Z2775⟩⟩,⟨⟨(R u70 Z287 70),Z3745,Z7482,(R u70 Z287 70)⟩,⟨(R Z1176 u88 88),Z4879,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2145,(R (R Z5764 u36 36) u100 100),Z2145,Z2145⟩,⟨(R u113 Z2952 113),Z6496,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4010 u36 36) u100 100),(R (R Z7563 u24 24) u88 88),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1464,Z5186,Z1464,Z1464⟩,⟨(R Z2373 u38 38),Z6002,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3189,Z6652,Z3189,Z3189⟩⟩,⟨⟨(R u15 Z741 15),(R Z4401 u90 90),Z7743,(R u15 Z741 15)⟩,⟨(R Z1627 u24 24),(R (R Z5342 u36 36) u100 100),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2548 49),(R Z6215 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 (R u124 Z3296 124) 127),Z7100,(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩⟩,⟨⟨⟨Z88,Z3619,(R Z7289 u82 82),Z88⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),(R Z4754 u90 90),(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨Z2022,(R Z5577 u90 90),Z2022,Z2022⟩,⟨(R u102 Z2799 102),Z6408,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u79 Z340 79),Z3791,(R (R (R Z7508 u24 24) u88 88) u92 92),(R u79 Z340 79)⟩,⟨(R Z1283 u90 90),Z5068,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2212,(R (R Z5785 u36 36) u100 100),Z2212,Z2212⟩,⟨(R Z2991 u60 60),Z6536,(R Z2991 u60 60),(R Z2991 u60 60)⟩⟩,⟨⟨(R (R u76 Z612 76) u92 92),Z4146,Z7618,(R (R u76 Z612 76) u92 92)⟩,⟨Z1497,(R (R (R Z5225 u36 36) u90 90) u100 100),Z1497,Z1497⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6115 u24 24) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3215,Z6712,Z3215,Z3215⟩⟩,⟨⟨Z758,Z4458,Z758,Z758⟩,⟨Z1712,(R (R Z5379 u36 36) u100 100),Z1712,Z1712⟩,⟨(R u49 Z2610 49),Z6283,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3357,Z7136,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z141,Z3665,(R Z7339 u92 92),Z141⟩,⟨Z1051,Z4802,Z1051,Z1051⟩,⟨(R u102 Z2060 102),Z5639,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u127 Z2852 127),Z6443,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z406,Z3831,(R (R Z7524 u24 24) u88 88),Z406⟩,⟨Z1301,(R Z5112 u90 90),Z1301,Z1301⟩,⟨(R (R (R Z2267 u12 12) u36 36) u60 60),(R Z5846 u106 106),(R (R (R Z2267 u12 12) u36 36) u60 60),(R (R (R Z2267 u12 12) u36 36) u60 60)⟩,⟨(R u127 Z3063 127),Z6570,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4214 u36 36) u100 100),(R Z7662 u92 92),(R u79 Z659 79)⟩,⟨Z1514,(R (R Z5272 u36 36) u100 100),Z1514,Z1514⟩,⟨Z2504,Z6144,Z2504,Z2504⟩,⟨(R u63 Z3238 63),(R (R Z6803 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z794 79),(R Z4526 u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1812 u100 100),(R Z5427 u90 90),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R Z2672 u36 36) u60 60),Z6335,(R (R Z2672 u36 36) u60 60),(R (R Z2672 u36 36) u60 60)⟩,⟨Z3455,(R Z7195 u82 82),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3536,(R Z7222 u82 82),(R u65 Z19 65)⟩,⟨Z935,(R Z4622 u106 106),Z935,Z935⟩,⟨(R u102 Z1955 102),(R (R (R Z5522 u36 36) u90 90) u100 100),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2743 113),(R (R Z6372 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3706,(R (R Z7405 u24 24) u88 88),(R u65 Z232 65)⟩,⟨(R u70 Z1112 70),(R Z4852 u106 106),(R u70 Z1112 70),(R u70 Z1112 70)⟩,⟨(R Z2131 u106 106),(R (R Z5716 u36 36) u100 100),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2910 u88 88),(R Z6475 u92 92),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R Z481 u12 12),Z3895,(R (R Z7550 u24 24) u88 88),(R Z481 u12 12)⟩,⟨(R Z1388 u92 92),(R (R Z5153 u36 36) u100 100),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2349,Z5979,Z2349,Z2349⟩,⟨(R u127 Z3152 127),Z6623,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u70 Z715 70),Z4300,Z7696,(R u70 Z715 70)⟩,⟨Z1550,(R Z5327 u90 90),Z1550,Z1550⟩,⟨(R u113 Z2536 113),(R Z6192 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3263 127),(R (R Z7082 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3589,(R Z7251 u82 82),(R u1 Z37 1)⟩,⟨Z972,Z4680,Z972,Z972⟩,⟨(R u102 Z1971 102),(R (R (R Z5547 u36 36) u90 90) u100 100),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u102 Z2782 102),(R (R Z6392 u24 24) u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u102 (R u70 Z291 70) 102),Z3759,(R (R Z7494 u24 24) u88 88),(R u102 (R u70 Z291 70) 102)⟩,⟨Z1181,(R Z4886 u106 106),Z1181,Z1181⟩,⟨Z2149,(R (R (R Z5769 u36 36) u100 100) u106 106),Z2149,Z2149⟩,⟨(R u113 Z2958 113),Z6507,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4024 u106 106),(R Z7567 u92 92),(R u79 Z550 79)⟩,⟨Z1471,Z5195,Z1471,Z1471⟩,⟨(R u102 Z2382 102),Z6011,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3197,Z6660,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z745 79),(R Z4410 u90 90),Z7759,(R u79 Z745 79)⟩,⟨(R Z1631 u24 24),(R Z5356 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2568 113),(R Z6222 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3300 127),(R Z7111 u92 92),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3635,(R (R Z7307 u24 24) u88 88),(R u1 Z102 1)⟩,⟨(R (R Z1021 u88 88) u92 92),(R Z4761 u106 106),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2028,(R Z5585 u90 90),Z2028,Z2028⟩,⟨(R u63 Z2811 63),Z6418,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3797,(R (R Z7512 u24 24) u88 88),(R u79 Z346 79)⟩,⟨Z1289,(R (R Z5078 u36 36) u100 100),Z1289,Z1289⟩,⟨Z2223,(R Z5820 u106 106),Z2223,Z2223⟩,⟨Z3018,Z6543,Z3018,Z3018⟩⟩,⟨⟨(R (R u76 Z617 76) u92 92),(R Z4162 u106 106),(R Z7634 u92 92),(R (R u76 Z617 76) u92 92)⟩,⟨Z1502,(R (R Z5237 u36 36) u100 100),Z1502,Z1502⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6122 u92 92),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3221,(R Z6759 u82 82),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4476 u36 36) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1736 u36 36),(R Z5398 u106 106),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2623 113),(R (R Z6295 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3393,Z7158,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3680,Z7346,(R Z164 u36 36)⟩,⟨Z1064,Z4812,Z1064,Z1064⟩,⟨(R u102 Z2072 102),Z5657,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2880,(R Z6450 u92 92),Z2880,Z2880⟩⟩,⟨⟨Z429,Z3849,(R (R Z7528 u24 24) u88 88),Z429⟩,⟨Z1305,Z5127,Z1305,Z1305⟩,⟨(R u124 (R u76 Z2287 76) 124),Z5853,(R u124 (R u76 Z2287 76) 124),(R u124 (R u76 Z2287 76) 124)⟩,⟨(R u124 Z3108 124),Z6576,(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨(R Z692 u6 6),Z4242,(R Z7674 u92 92),(R Z692 u6 6)⟩,⟨Z1518,(R Z5285 u106 106),Z1518,Z1518⟩,⟨(R u49 Z2511 49),Z6152,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3247 63),(R Z6824 u92 92),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4538,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1817,(R Z5447 u106 106),Z1817,Z1817⟩,⟨(R u124 Z2682 124),(R (R Z6350 u24 24) u88 88),(R u124 Z2682 124),(R u124 Z2682 124)⟩,⟨Z3464,(R (R (R Z7204 u24 24) u82 82) u88 88),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3542,(R (R Z7231 u82 82) u92 92),(R u65 Z23 65)⟩,⟨Z950,Z4634,Z950,Z950⟩,⟨(R u102 (R u70 Z1959 70) 102),(R Z5529 u90 90),(R u102 (R u70 Z1959 70) 102),(R u102 (R u70 Z1959 70) 102)⟩,⟨Z2753,(R (R Z6376 u24 24) u88 88),Z2753,Z2753⟩⟩,⟨⟨(R u70 Z276 70),Z3725,(R (R Z7409 u24 24) u88 88),(R u70 Z276 70)⟩,⟨Z1141,Z4858,Z1141,Z1141⟩,⟨Z2137,(R Z5737 u106 106),Z2137,Z2137⟩,⟨(R u49 Z2920 49),(R Z6482 u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z485 u12 12),Z3971,(R (R Z7555 u24 24) u88 88),(R Z485 u12 12)⟩,⟨Z1393,Z5167,Z1393,Z1393⟩,⟨Z2355,Z5990,Z2355,Z2355⟩,⟨(R u127 Z3163 127),Z6632,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4332 u36 36) u100 100),Z7718,(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5333 u90 90) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2540 113),(R Z6199 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3272 63),(R (R Z7088 u24 24) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3595,(R Z7274 u82 82),(R u1 Z44 1)⟩,⟨Z979,Z4694,Z979,Z979⟩,⟨Z2002,(R Z5562 u90 90),Z2002,Z2002⟩,⟨Z2790,(R (R Z6398 u24 24) u88 88),Z2790,Z2790⟩⟩,⟨⟨Z300,Z3763,(R (R Z7500 u24 24) u88 88),Z300⟩,⟨Z1257,Z4900,Z1257,Z1257⟩,⟨Z2153,(R (R Z5774 u36 36) u100 100),Z2153,Z2153⟩,⟨Z2972,Z6516,Z2972,Z2972⟩⟩,⟨⟨(R u79 Z557 79),Z4038,(R Z7573 u92 92),(R u79 Z557 79)⟩,⟨Z1482,Z5200,Z1482,Z1482⟩,⟨(R u102 Z2389 102),Z6023,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3201,Z6672,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z749 79),Z4426,Z7819,(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5368,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2573 113),(R Z6232 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3320,Z7118,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3642,(R (R Z7312 u24 24) u88 88),(R u65 Z116 65)⟩,⟨Z1026,Z4776,Z1026,Z1026⟩,⟨Z2039,Z5604,Z2039,Z2039⟩,⟨(R u127 Z2834 127),Z6426,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z377 u6 6) u24 24),Z3813,(R (R Z7516 u24 24) u88 88),(R (R Z377 u6 6) u24 24)⟩,⟨Z1293,Z5101,Z1293,Z1293⟩,⟨Z2237,Z5828,Z2237,Z2237⟩,⟨(R u127 (R u124 Z3045 124) 127),Z6551,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4174,(R Z7640 u92 92),(R u15 Z634 15)⟩,⟨Z1506,(R (R Z5248 u36 36) u100 100),Z1506,Z1506⟩,⟨Z2477,Z6128,Z2477,Z2477⟩,⟨Z3225,(R (R Z6779 u24 24) u88 88),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z786 79),Z4490,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1786 u36 36),Z5404,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2634 113),Z6311,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3405,Z7169,Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3688,Z7360,(R u76 Z175 76)⟩,⟨Z1071,(R Z4818 u90 90),Z1071,Z1071⟩,⟨Z2084,(R (R Z5669 u36 36) u100 100),Z2084,Z2084⟩,⟨(R Z2884 u24 24),(R Z6456 u92 92),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u65 Z441 65),Z3868,(R (R Z7534 u24 24) u88 88),(R u65 Z441 65)⟩,⟨Z1313,Z5134,Z1313,Z1313⟩,⟨Z2304,Z5863,Z2304,Z2304⟩,⟨(R u124 Z3118 124),Z6595,(R u124 Z3118 124),(R u124 Z3118 124)⟩⟩,⟨⟨(R Z696 u6 6),Z4262,(R Z7679 u92 92),(R Z696 u6 6)⟩,⟨Z1529,(R Z5294 u106 106),Z1529,Z1529⟩,⟨(R u49 Z2524 49),Z6163,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3251 127),Z6865,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4560 u36 36) u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1893 u38 38),(R (R Z5467 u36 36) u100 100),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u124 Z2691 124),(R (R (R Z6356 u24 24) u88 88) u92 92),(R u124 Z2691 124),(R u124 Z2691 124)⟩,⟨Z3491,(R (R (R Z7208 u24 24) u82 82) u88 88),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3500,(R (R (R Z7213 u24 24) u82 82) u88 88),(R u1 Z5 1)⟩,⟨Z888,(R (R Z4572 u36 36) u100 100),Z888,Z888⟩,⟨(R u102 Z1900 102),(R Z5493 u106 106),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2719 49),(R (R Z6363 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z194,Z3694,(R (R Z7398 u24 24) u88 88),Z194⟩,⟨Z1081,(R Z4825 u90 90),Z1081,Z1081⟩,⟨Z2107,Z5694,Z2107,Z2107⟩,⟨Z2896,(R Z6464 u92 92),Z2896,Z2896⟩⟩,⟨⟨(R u65 Z452 65),Z3879,(R (R Z7543 u24 24) u88 88),(R u65 Z452 65)⟩,⟨Z1356,Z5142,Z1356,Z1356⟩,⟨Z2339,(R Z5962 u82 82),Z2339,Z2339⟩,⟨(R u124 (R Z3123 u92 92) 124),Z6604,(R u124 (R Z3123 u92 92) 124),(R u124 (R Z3123 u92 92) 124)⟩⟩,⟨⟨(R u70 Z705 70),Z4282,(R Z7685 u92 92),(R u70 Z705 70)⟩,⟨Z1540,Z5307,Z1540,Z1540⟩,⟨(R u113 Z2529 113),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3256 127),(R Z7047 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3566,(R (R Z7237 u82 82) u92 92),(R u65 Z28 65)⟩,⟨Z961,(R Z4654 u106 106),Z961,Z961⟩,⟨(R u102 Z1964 102),(R Z5537 u90 90),(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨Z2768,(R (R Z6383 u24 24) u88 88),Z2768,Z2768⟩⟩,⟨⟨(R u70 Z284 70),Z3739,(R Z7432 u92 92),(R u70 Z284 70)⟩,⟨Z1168,(R (R Z4865 u36 36) u100 100),Z1168,Z1168⟩,⟨Z2142,(R (R (R Z5761 u36 36) u100 100) u106 106),Z2142,Z2142⟩,⟨(R u113 Z2943 113),(R Z6490 u92 92),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z525 15),Z3998,(R (R Z7560 u24 24) u88 88),(R u15 Z525 15)⟩,⟨(R (R Z1418 u12 12) u60 60),(R Z5177 u106 106),(R (R Z1418 u12 12) u60 60),(R (R Z1418 u12 12) u60 60)⟩,⟨Z2367,Z5998,Z2367,Z2367⟩,⟨Z3177,Z6647,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z4384 u36 36) u90 90) u100 100),Z7726,(R u15 Z734 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5339 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2545 49),(R Z6208 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3293 127),(R (R Z7093 u24 24) u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3616,(R Z7283 u82 82),(R u70 (R u65 Z66 65) 70)⟩,⟨Z990,Z4720,Z990,Z990⟩,⟨Z2015,(R (R Z5571 u90 90) u106 106),Z2015,Z2015⟩,⟨(R u102 Z2796 102),(R Z6404 u92 92),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u79 Z331 79),Z3773,(R (R (R Z7505 u24 24) u88 88) u92 92),(R u79 Z331 79)⟩,⟨Z1277,Z5062,Z1277,Z1277⟩,⟨Z2191,(R (R Z5780 u36 36) u100 100),Z2191,Z2191⟩,⟨(R Z2988 u60 60),Z6532,(R Z2988 u60 60),(R Z2988 u60 60)⟩⟩,⟨⟨(R u76 Z604 76),(R Z4134 u90 90),Z7587,(R u76 Z604 76)⟩,⟨Z1494,(R (R Z5212 u36 36) u100 100),Z1494,Z1494⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6110,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3210,Z6695,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z754 79),(R Z4444 u106 106),Z7836,(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5376 u36 36) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2597 49),Z6263,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3327,Z7131,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3651,(R (R Z7318 u24 24) u88 88),(R u65 Z128 65)⟩,⟨Z1038,(R (R Z4789 u36 36) u100 100),Z1038,Z1038⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z5616 u36 36) u100 100),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z2847 127),Z6438,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u70 Z390 70),Z3827,(R (R Z7521 u24 24) u88 88),(R u70 Z390 70)⟩,⟨Z1298,(R (R Z5108 u90 90) u106 106),Z1298,Z1298⟩,⟨Z2243,(R Z5839 u106 106),Z2243,Z2243⟩,⟨(R u127 Z3057 127),Z6564,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4202,(R Z7648 u92 92),(R u79 Z656 79)⟩,⟨Z1511,(R (R Z5269 u36 36) u100 100),Z1511,Z1511⟩,⟨Z2501,Z6139,Z2501,Z2501⟩,⟨(R u63 Z3232 63),(R (R Z6800 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z4514 u36 36) u100 100),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1808,(R Z5420 u90 90),Z1808,Z1808⟩,⟨(R Z2669 u60 60),Z6326,(R Z2669 u60 60),(R Z2669 u60 60)⟩,⟨Z3420,(R Z7186 u82 82),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3524,(R Z7217 u82 82),(R u1 Z10 1)⟩,⟨Z925,(R (R Z4580 u36 36) u100 100),Z925,Z925⟩,⟨Z1923,(R (R (R Z5511 u36 36) u90 90) u100 100),Z1923,Z1923⟩,⟨(R u113 Z2733 113),(R (R Z6368 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3701,(R (R Z7402 u24 24) u88 88),(R u70 (R u65 Z225 65) 70)⟩,⟨(R (R Z1100 u6 6) u24 24),(R Z4842 u106 106),(R (R Z1100 u6 6) u24 24),(R (R Z1100 u6 6) u24 24)⟩,⟨Z2122,(R (R Z5712 u36 36) u100 100),Z2122,Z2122⟩,⟨(R Z2907 u88 88),(R Z6471 u92 92),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z469,Z3884,(R (R Z7547 u24 24) u88 88),Z469⟩,⟨Z1366,(R (R Z5149 u36 36) u100 100),Z1366,Z1366⟩,⟨Z2345,(R (R Z5974 u24 24) u88 88),Z2345,Z2345⟩,⟨(R u63 Z3128 63),Z6615,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u70 Z711 70),Z4294,Z7691,(R u70 Z711 70)⟩,⟨(R Z1547 u90 90),(R (R Z5317 u36 36) u100 100),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u113 Z2533 113),(R (R Z6186 u82 82) u92 92),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3260 127),Z7062,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3582,(R Z7244 u82 82),(R u65 Z32 65)⟩,⟨Z967,(R Z4662 u106 106),Z967,Z967⟩,⟨(R u102 (R u70 Z1968 70) 102),(R (R (R (R Z5544 u36 36) u90 90) u100 100) u106 106),(R u102 (R u70 Z1968 70) 102),(R u102 (R u70 Z1968 70) 102)⟩,⟨(R Z2776 u38 38),(R (R Z6388 u24 24) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u102 (R u70 Z288 70) 102),Z3746,(R (R (R Z7489 u24 24) u88 88) u92 92),(R u102 (R u70 Z288 70) 102)⟩,⟨(R Z1177 u88 88),Z4882,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2146,(R (R Z5765 u36 36) u100 100),Z2146,Z2146⟩,⟨(R u113 Z2953 113),Z6499,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4012 u36 36) u100 100),(R (R Z7564 u24 24) u88 88),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1465,Z5187,Z1465,Z1465⟩,⟨(R Z2374 u38 38),Z6003,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3194,Z6655,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z742 79),(R Z4402 u90 90),Z7754,(R u79 Z742 79)⟩,⟨(R Z1628 u24 24),(R Z5345 u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2549 49),(R Z6216 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 (R u124 Z3297 124) 127),Z7101,(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3620,(R (R Z7293 u24 24) u88 88),(R u1 Z90 1)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),Z4756,(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨Z2024,(R Z5580 u90 90),Z2024,Z2024⟩,⟨Z2801,Z6410,Z2801,Z2801⟩⟩,⟨⟨(R u79 Z341 79),Z3792,(R (R (R Z7509 u24 24) u88 88) u92 92),(R u79 Z341 79)⟩,⟨(R Z1285 u90 90),Z5069,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2217,(R (R Z5787 u36 36) u100 100),Z2217,Z2217⟩,⟨(R u124 Z2992 124),Z6538,(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R (R u76 Z614 76) u92 92),(R (R Z4150 u36 36) u100 100),Z7623,(R (R u76 Z614 76) u92 92)⟩,⟨Z1499,(R (R Z5228 u90 90) u106 106),Z1499,Z1499⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6116 u24 24) u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3216,(R (R (R Z6750 u24 24) u82 82) u88 88),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z760 15),Z4466,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5381 u36 36) u100 100),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2619,Z6287,Z2619,Z2619⟩,⟨Z3359,Z7152,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z147,Z3666,(R Z7340 u92 92),Z147⟩,⟨Z1053,(R (R Z4803 u36 36) u100 100),Z1053,Z1053⟩,⟨Z2066,Z5646,Z2066,Z2066⟩,⟨Z2855,Z6444,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z414 1),Z3832,(R (R Z7525 u24 24) u88 88),(R u1 Z414 1)⟩,⟨Z1302,(R Z5114 u90 90),Z1302,Z1302⟩,⟨(R u124 Z2274 124),(R Z5847 u106 106),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3099 124),Z6571,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4216 u36 36) u100 100),(R Z7669 u92 92),(R u79 Z660 79)⟩,⟨Z1515,(R (R Z5273 u36 36) u100 100),Z1515,Z1515⟩,⟨Z2505,Z6147,Z2505,Z2505⟩,⟨(R u63 Z3239 63),(R (R Z6804 u24 24) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z811,(R Z4528 u106 106),Z811,Z811⟩,⟨(R Z1813 u100 100),(R Z5430 u90 90),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2673 u36 36) u60 60),Z6339,(R (R Z2673 u36 36) u60 60),(R (R Z2673 u36 36) u60 60)⟩,⟨Z3456,(R Z7197 u82 82),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3538,(R Z7223 u82 82),(R u65 Z20 65)⟩,⟨Z941,(R Z4624 u106 106),Z941,Z941⟩,⟨(R u102 Z1956 102),(R (R Z5525 u90 90) u106 106),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2744 113),(R (R Z6373 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3718,(R (R Z7406 u24 24) u88 88),(R u65 Z237 65)⟩,⟨(R u70 Z1122 70),Z4854,(R u70 Z1122 70),(R u70 Z1122 70)⟩,⟨(R Z2133 u106 106),(R Z5725 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2911 u88 88),(R Z6476 u92 92),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R Z482 u12 12),Z3931,(R (R Z7551 u24 24) u88 88),(R Z482 u12 12)⟩,⟨(R Z1389 u92 92),(R (R Z5154 u36 36) u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2351,(R Z5983 u92 92),Z2351,Z2351⟩,⟨(R u127 Z3153 127),Z6624,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z716,Z4302,Z7701,Z716⟩,⟨(R Z1551 u90 90),(R Z5328 u90 90),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2537 113),(R Z6194 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3266 63),(R (R (R Z7083 u24 24) u88 88) u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3591,(R Z7252 u82 82),(R u1 Z38 1)⟩,⟨Z973,Z4682,Z973,Z973⟩,⟨Z1977,(R (R (R Z5548 u36 36) u90 90) u100 100),Z1977,Z1977⟩,⟨(R u102 Z2787 102),(R (R Z6394 u24 24) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u102 (R u70 Z292 70) 102),Z3760,(R (R Z7496 u24 24) u88 88),(R u102 (R u70 Z292 70) 102)⟩,⟨Z1235,(R Z4888 u106 106),Z1235,Z1235⟩,⟨Z2150,(R (R (R Z5770 u36 36) u100 100) u106 106),Z2150,Z2150⟩,⟨Z2961,Z6508,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z551 79),Z4026,(R Z7569 u92 92),(R u79 Z551 79)⟩,⟨Z1478,Z5196,Z1478,Z1478⟩,⟨(R u102 Z2383 102),Z6015,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3198,Z6663,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z746 79),(R Z4418 u90 90),Z7762,(R u79 Z746 79)⟩,⟨(R (R Z1653 u88 88) u92 92),Z5362,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u113 Z2569 113),(R Z6223 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3317,(R Z7112 u92 92),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3637,(R (R (R Z7308 u24 24) u88 88) u92 92),(R u1 Z103 1)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),Z4767,(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨Z2029,(R Z5591 u106 106),Z2029,Z2029⟩,⟨(R u63 Z2814 63),Z6420,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z349,Z3799,(R (R Z7513 u24 24) u88 88),Z349⟩,⟨Z1290,(R Z5088 u90 90),Z1290,Z1290⟩,⟨Z2229,(R Z5822 u106 106),Z2229,Z2229⟩,⟨(R u63 Z3030 63),Z6544,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z618,(R Z4164 u106 106),(R Z7637 u92 92),Z618⟩,⟨Z1503,(R Z5240 u106 106),Z1503,Z1503⟩,⟨Z2454,(R Z6123 u92 92),Z2454,Z2454⟩,⟨Z3222,(R (R Z6765 u24 24) u88 88),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z767 15),Z4482,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1737 u38 38),(R Z5399 u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2624 113),Z6298,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3395,Z7159,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3682,Z7349,(R (R Z165 u12 12) u36 36)⟩,⟨Z1065,(R Z4814 u90 90),Z1065,Z1065⟩,⟨Z2076,Z5659,Z2076,Z2076⟩,⟨(R Z2881 u24 24),(R Z6452 u92 92),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z434 65),Z3854,(R (R Z7529 u24 24) u88 88),(R u65 Z434 65)⟩,⟨Z1306,(R (R Z5128 u36 36) u100 100),Z1306,Z1306⟩,⟨Z2295,Z5856,Z2295,Z2295⟩,⟨(R u124 Z3109 124),Z6587,(R u124 Z3109 124),(R u124 Z3109 124)⟩⟩,⟨⟨(R Z693 u6 6),Z4250,(R Z7675 u92 92),(R Z693 u6 6)⟩,⟨Z1519,Z5288,Z1519,Z1519⟩,⟨(R u49 Z2514 49),Z6155,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3248 127),(R Z6825 u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4542,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1871,(R (R Z5454 u36 36) u100 100),Z1871,Z1871⟩,⟨(R u124 Z2684 124),(R (R Z6352 u24 24) u88 88),(R u124 Z2684 124),(R u124 Z2684 124)⟩,⟨Z3465,(R (R (R Z7205 u24 24) u82 82) u88 88),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3553,(R (R Z7233 u82 82) u92 92),(R u65 Z24 65)⟩,⟨Z951,Z4638,Z951,Z951⟩,⟨(R u102 (R u70 Z1960 70) 102),(R Z5531 u90 90),(R u102 (R u70 Z1960 70) 102),(R u102 (R u70 Z1960 70) 102)⟩,⟨Z2755,(R (R Z6378 u24 24) u88 88),Z2755,Z2755⟩⟩,⟨⟨(R u102 (R u70 Z277 70) 102),Z3726,(R (R Z7410 u24 24) u88 88),(R u102 (R u70 Z277 70) 102)⟩,⟨Z1142,(R (R Z4860 u36 36) u100 100),Z1142,Z1142⟩,⟨Z2138,Z5739,Z2138,Z2138⟩,⟨(R u49 Z2921 49),(R Z6483 u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u76 Z486 76),Z3978,(R (R Z7556 u24 24) u88 88),(R u76 Z486 76)⟩,⟨Z1395,Z5168,Z1395,Z1395⟩,⟨Z2358,Z5991,Z2358,Z2358⟩,⟨(R u127 Z3164 127),Z6635,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4344 u106 106),Z7719,(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5334 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2541,(R Z6200 u82 82),Z2541,Z2541⟩,⟨(R u63 Z3273 63),(R (R Z7089 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3596,(R Z7277 u82 82),(R u1 Z45 1)⟩,⟨Z980,Z4698,Z980,Z980⟩,⟨Z2004,(R Z5563 u90 90),Z2004,Z2004⟩,⟨(R u102 Z2791 102),(R (R Z6399 u24 24) u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u15 Z308 15),Z3764,(R (R (R Z7501 u24 24) u88 88) u92 92),(R u15 Z308 15)⟩,⟨Z1259,Z4902,Z1259,Z1259⟩,⟨Z2154,(R (R Z5775 u36 36) u100 100),Z2154,Z2154⟩,⟨Z2983,Z6520,Z2983,Z2983⟩⟩,⟨⟨(R u76 Z593 76),Z4046,(R Z7574 u92 92),(R u76 Z593 76)⟩,⟨Z1490,(R Z5201 u106 106),Z1490,Z1490⟩,⟨Z2390,Z6024,Z2390,Z2390⟩,⟨Z3202,Z6675,Z3202,Z3202⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4430 u36 36) u100 100),Z7822,(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5369,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2575 113),(R (R Z6238 u24 24) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3321,Z7121,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3644,(R (R Z7313 u24 24) u88 88),(R u65 Z117 65)⟩,⟨Z1027,(R Z4777 u106 106),Z1027,Z1027⟩,⟨Z2040,(R (R (R Z5610 u36 36) u100 100) u106 106),Z2040,Z2040⟩,⟨(R u127 Z2837 127),Z6430,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z378 u24 24),Z3814,(R (R Z7517 u24 24) u88 88),(R Z378 u24 24)⟩,⟨Z1294,(R Z5102 u90 90),Z1294,Z1294⟩,⟨Z2238,Z5831,Z2238,Z2238⟩,⟨(R u127 (R u124 Z3049 124) 127),Z6552,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4176,(R Z7641 u92 92),(R u79 Z645 79)⟩,⟨Z1507,(R (R Z5258 u36 36) u100 100),Z1507,Z1507⟩,⟨Z2478,Z6131,Z2478,Z2478⟩,⟨Z3226,(R (R (R Z6794 u24 24) u88 88) u92 92),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z787 79),Z4494,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1787 u36 36),Z5408,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2635 113),Z6314,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3408,(R (R (R Z7174 u24 24) u82 82) u88 88),Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3689,Z7361,(R u76 Z178 76)⟩,⟨Z1072,(R (R Z4819 u90 90) u106 106),Z1072,Z1072⟩,⟨Z2086,(R (R Z5671 u36 36) u100 100),Z2086,Z2086⟩,⟨(R Z2885 u24 24),(R Z6459 u92 92),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u65 Z446 65),Z3873,(R (R Z7535 u24 24) u88 88),(R u65 Z446 65)⟩,⟨Z1341,Z5135,Z1341,Z1341⟩,⟨Z2318,Z5865,Z2318,Z2318⟩,⟨(R u124 (R Z3119 u92 92) 124),Z6598,(R u124 (R Z3119 u92 92) 124),(R u124 (R Z3119 u92 92) 124)⟩⟩,⟨⟨(R Z697 u6 6),Z4266,(R Z7681 u92 92),(R Z697 u6 6)⟩,⟨Z1530,(R Z5295 u106 106),Z1530,Z1530⟩,⟨(R u113 Z2525 113),Z6166,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3252 127),Z6875,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z875,(R (R (R Z4562 u36 36) u100 100) u106 106),Z875,Z875⟩,⟨(R Z1894 u38 38),(R (R Z5468 u36 36) u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2696 u100 100),(R (R Z6358 u24 24) u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3493,(R (R (R Z7209 u24 24) u82 82) u88 88),Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3505,(R (R (R Z7214 u24 24) u82 82) u88 88),(R u1 Z7 1)⟩,⟨Z889,(R (R Z4574 u36 36) u100 100),Z889,Z889⟩,⟨(R u102 Z1901 102),Z5502,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2727 113),(R (R Z6364 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3696,(R (R (R Z7399 u24 24) u88 88) u92 92),(R u1 Z213 1)⟩,⟨Z1083,(R (R Z4828 u36 36) u100 100),Z1083,Z1083⟩,⟨Z2108,(R (R Z5709 u36 36) u100 100),Z2108,Z2108⟩,⟨Z2897,(R Z6466 u92 92),Z2897,Z2897⟩⟩,⟨⟨Z455,Z3880,(R (R Z7544 u24 24) u88 88),Z455⟩,⟨Z1357,Z5143,Z1357,Z1357⟩,⟨Z2342,(R Z5963 u82 82),Z2342,Z2342⟩,⟨Z3124,Z6607,Z3124,Z3124⟩⟩,⟨⟨(R u70 Z706 70),(R Z4286 u106 106),(R Z7686 u92 92),(R u70 Z706 70)⟩,⟨Z1541,Z5309,Z1541,Z1541⟩,⟨(R u113 Z2530 113),(R (R (R Z6179 u24 24) u82 82) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3257 127),(R Z7048 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3575,(R Z7238 u82 82),(R u65 Z29 65)⟩,⟨Z964,(R Z4656 u106 106),Z964,Z964⟩,⟨(R u102 (R u70 Z1965 70) 102),(R Z5538 u90 90),(R u102 (R u70 Z1965 70) 102),(R u102 (R u70 Z1965 70) 102)⟩,⟨Z2771,(R (R Z6384 u24 24) u88 88),Z2771,Z2771⟩⟩,⟨⟨(R u70 Z285 70),Z3741,Z7437,(R u70 Z285 70)⟩,⟨Z1171,(R (R Z4867 u36 36) u100 100),Z1171,Z1171⟩,⟨Z2143,(R (R Z5762 u36 36) u100 100),Z2143,Z2143⟩,⟨(R u113 Z2946 113),(R Z6492 u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z530 15),Z4002,(R (R Z7561 u24 24) u88 88),(R u15 Z530 15)⟩,⟨Z1447,Z5179,Z1447,Z1447⟩,⟨(R Z2369 u38 38),Z5999,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3183,Z6648,Z3183,Z3183⟩⟩,⟨⟨(R u15 Z737 15),(R Z4390 u90 90),Z7727,(R u15 Z737 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5340,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2546 49),(R Z6211 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3294 127),(R (R Z7094 u24 24) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3617,(R Z7284 u82 82),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z995 u24 24),Z4726,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2016,(R Z5572 u90 90),Z2016,Z2016⟩,⟨Z2797,Z6406,Z2797,Z2797⟩⟩,⟨⟨(R u79 Z334 79),Z3774,(R (R (R Z7506 u24 24) u88 88) u92 92),(R u79 Z334 79)⟩,⟨Z1280,(R (R Z5063 u36 36) u100 100),Z1280,Z1280⟩,⟨Z2197,(R (R Z5782 u36 36) u100 100),Z2197,Z2197⟩,⟨(R Z2989 u60 60),Z6534,(R Z2989 u60 60),(R Z2989 u60 60)⟩⟩,⟨⟨(R u76 Z606 76),Z4138,Z7592,(R u76 Z606 76)⟩,⟨Z1495,(R Z5223 u90 90),Z1495,Z1495⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6111,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3212,Z6700,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z755 79),Z4450,Z7839,(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5377 u36 36) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2598 49),Z6264,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3328,Z7132,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3661,(R (R Z7319 u24 24) u88 88),(R u65 Z129 65)⟩,⟨Z1046,Z4795,Z1046,Z1046⟩,⟨(R u102 Z2058 102),(R Z5633 u106 106),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u127 Z2849 127),Z6439,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u70 Z392 70),Z3829,(R (R Z7522 u24 24) u88 88),(R u70 Z392 70)⟩,⟨Z1299,(R Z5109 u90 90),Z1299,Z1299⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z5843 u106 106),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u127 Z3061 127),Z6566,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4206,(R Z7651 u92 92),(R u79 Z657 79)⟩,⟨Z1512,(R (R (R Z5270 u36 36) u100 100) u106 106),Z1512,Z1512⟩,⟨Z2502,Z6140,Z2502,Z2502⟩,⟨(R u63 Z3234 63),(R (R Z6801 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z4516 u36 36) u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1809,(R (R (R Z5421 u36 36) u90 90) u100 100),Z1809,Z1809⟩,⟨(R Z2670 u36 36),Z6328,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3451,(R (R (R Z7188 u24 24) u82 82) u88 88),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3525,(R Z7220 u82 82),(R u1 Z12 1)⟩,⟨Z926,(R (R Z4586 u36 36) u100 100),Z926,Z926⟩,⟨(R u102 Z1953 102),(R (R Z5514 u90 90) u106 106),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u113 Z2738 113),(R (R Z6370 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3703,(R (R Z7403 u24 24) u88 88),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u70 Z1110 70),Z4845,(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨Z2128,(R (R Z5713 u36 36) u100 100),Z2128,Z2128⟩,⟨(R Z2908 u88 88),(R Z6472 u92 92),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z476,Z3885,(R (R Z7548 u24 24) u88 88),Z476⟩,⟨Z1381,(R (R (R Z5150 u36 36) u100 100) u106 106),Z1381,Z1381⟩,⟨Z2347,(R (R Z5976 u24 24) u88 88),Z2347,Z2347⟩,⟨(R u63 Z3140 63),Z6619,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u70 Z712 70),Z4296,Z7692,(R u70 Z712 70)⟩,⟨(R Z1548 u90 90),(R Z5320 u106 106),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u113 Z2534 113),(R (R Z6187 u82 82) u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3261 127),Z7067,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3585,(R Z7245 u82 82),(R u65 Z34 65)⟩,⟨Z969,(R Z4672 u106 106),Z969,Z969⟩,⟨(R u102 (R u70 Z1969 70) 102),(R (R (R Z5545 u36 36) u90 90) u100 100),(R u102 (R u70 Z1969 70) 102),(R u102 (R u70 Z1969 70) 102)⟩,⟨(R Z2778 u38 38),(R (R Z6390 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u102 (R u70 Z289 70) 102),Z3756,(R (R Z7490 u24 24) u88 88),(R u102 (R u70 Z289 70) 102)⟩,⟨(R Z1179 u88 88),(R Z4884 u106 106),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2147,(R (R Z5767 u36 36) u100 100),Z2147,Z2147⟩,⟨(R u113 Z2955 113),Z6500,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4018,(R (R Z7565 u24 24) u88 88),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1469,Z5189,Z1469,Z1469⟩,⟨(R u102 Z2376 102),Z6007,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3195,Z6656,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z743 79),(R Z4406 u90 90),Z7755,(R u79 Z743 79)⟩,⟨Z1629,Z5352,Z1629,Z1629⟩,⟨(R u49 Z2550 49),(R Z6219 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3298 127),Z7102,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3632,Z7296,(R u1 Z91 1)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4757,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2025,(R Z5581 u90 90),Z2025,Z2025⟩,⟨Z2806,Z6411,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z343 79),Z3793,(R (R (R Z7510 u24 24) u88 88) u92 92),(R u79 Z343 79)⟩,⟨(R Z1286 u90 90),Z5070,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2218,(R Z5818 u106 106),Z2218,Z2218⟩,⟨(R u124 Z3002 124),Z6539,(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R (R u76 Z615 76) u92 92),(R (R Z4152 u36 36) u100 100),Z7626,(R (R u76 Z615 76) u92 92)⟩,⟨Z1500,(R Z5231 u90 90),Z1500,Z1500⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6118,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3218,(R (R Z6752 u82 82) u92 92),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z761 15),Z4470,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5393,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2621 113),Z6292,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3365,Z7154,Z3365,Z3365⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3668,Z7343,(R Z162 u12 12)⟩,⟨Z1058,Z4808,Z1058,Z1058⟩,⟨(R u102 Z2070 102),(R (R Z5653 u36 36) u100 100),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2859,Z6446,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z415 1),Z3847,(R (R Z7526 u24 24) u88 88),(R u1 Z415 1)⟩,⟨Z1303,Z5115,Z1303,Z1303⟩,⟨(R u76 Z2275 76),(R Z5849 u106 106),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u124 Z3100 124),Z6574,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z669,Z4234,(R Z7672 u92 92),Z669⟩,⟨Z1516,(R (R Z5274 u36 36) u100 100),Z1516,Z1516⟩,⟨(R u49 Z2509 49),Z6148,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3242 63),(R (R Z6805 u24 24) u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4530,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1814 u100 100),(R (R Z5433 u36 36) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u124 Z2678 124),Z6346,(R u124 Z2678 124),(R u124 Z2678 124)⟩,⟨Z3458,(R (R (R Z7202 u24 24) u82 82) u88 88),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3539,(R Z7226 u82 82),(R u65 Z21 65)⟩,⟨Z948,Z4626,Z948,Z948⟩,⟨(R u102 (R u70 Z1957 70) 102),(R Z5526 u90 90),(R u102 (R u70 Z1957 70) 102),(R u102 (R u70 Z1957 70) 102)⟩,⟨(R u113 Z2745 113),(R (R Z6374 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3719,(R (R Z7407 u24 24) u88 88),(R u65 Z238 65)⟩,⟨(R (R Z1124 u82 82) u88 88),Z4855,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R Z2134 u106 106),(R Z5733 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2912,(R Z6479 u92 92),Z2912,Z2912⟩⟩,⟨⟨(R Z483 u12 12),Z3951,(R (R Z7552 u24 24) u88 88),(R Z483 u12 12)⟩,⟨(R Z1390 u92 92),(R (R Z5156 u36 36) u100 100),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2352,(R Z5984 u92 92),Z2352,Z2352⟩,⟨(R u127 Z3154 127),Z6628,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u70 Z717 70),Z4310,Z7707,(R u70 Z717 70)⟩,⟨(R Z1552 u90 90),(R Z5329 u90 90),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u113 Z2538 113),(R Z6195 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3267 63),(R (R Z7084 u24 24) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3593,(R Z7256 u82 82),(R u1 Z39 1)⟩,⟨Z974,Z4690,Z974,Z974⟩,⟨Z1978,(R (R (R Z5550 u36 36) u90 90) u100 100),Z1978,Z1978⟩,⟨Z2788,(R (R Z6395 u24 24) u88 88),Z2788,Z2788⟩⟩,⟨⟨(R u102 (R u70 Z293 70) 102),Z3761,(R (R Z7497 u24 24) u88 88),(R u102 (R u70 Z293 70) 102)⟩,⟨Z1236,Z4890,Z1236,Z1236⟩,⟨Z2151,(R (R (R Z5771 u36 36) u100 100) u106 106),Z2151,Z2151⟩,⟨Z2965,Z6512,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z555 79),Z4030,(R Z7571 u92 92),(R u79 Z555 79)⟩,⟨Z1479,Z5197,Z1479,Z1479⟩,⟨Z2384,Z6019,Z2384,Z2384⟩,⟨Z3199,Z6667,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z747 79),(R Z4420 u90 90),Z7765,(R u79 Z747 79)⟩,⟨(R Z1656 u88 88),(R (R Z5363 u36 36) u100 100),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2570 113),(R Z6227 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3318,(R Z7113 u92 92),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3639,(R (R Z7309 u24 24) u88 88),(R u1 Z104 1)⟩,⟨Z1023,Z4768,Z1023,Z1023⟩,⟨Z2030,(R (R Z5598 u36 36) u100 100),Z2030,Z2030⟩,⟨(R u63 Z2815 63),Z6422,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z353,Z3810,(R (R Z7514 u24 24) u88 88),Z353⟩,⟨Z1291,Z5090,Z1291,Z1291⟩,⟨Z2231,Z5823,Z2231,Z2231⟩,⟨(R u63 Z3031 63),Z6547,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4166,(R Z7638 u92 92),(R u15 Z621 15)⟩,⟨Z1504,Z5241,Z1504,Z1504⟩,⟨Z2465,(R Z6124 u92 92),Z2465,Z2465⟩,⟨Z3223,(R Z6767 u92 92),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z768 15),(R Z4486 u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5402 u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2632 113),(R Z6302 u92 92),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3397,Z7162,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3684,Z7351,(R (R Z167 u12 12) u36 36)⟩,⟨Z1069,(R Z4815 u90 90),Z1069,Z1069⟩,⟨(R Z2081 u100 100),Z5662,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R Z2882 u24 24),(R Z6454 u92 92),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u65 Z437 65),Z3861,(R (R Z7530 u24 24) u88 88),(R u65 Z437 65)⟩,⟨Z1307,(R Z5131 u106 106),Z1307,Z1307⟩,⟨Z2300,Z5857,Z2300,Z2300⟩,⟨(R u124 Z3111 124),Z6591,(R u124 Z3111 124),(R u124 Z3111 124)⟩⟩,⟨⟨Z694,(R Z4258 u90 90),(R Z7677 u92 92),Z694⟩,⟨Z1520,Z5289,Z1520,Z1520⟩,⟨(R u49 Z2515 49),Z6159,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3249 127),(R Z6826 u92 92),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4550,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1886,(R (R Z5465 u36 36) u100 100),Z1886,Z1886⟩,⟨Z2686,(R (R (R Z6354 u24 24) u88 88) u92 92),Z2686,Z2686⟩,⟨Z3488,(R (R (R Z7206 u24 24) u82 82) u88 88),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3555,(R (R Z7234 u82 82) u92 92),(R u65 Z25 65)⟩,⟨Z952,Z4646,Z952,Z952⟩,⟨(R u102 Z1961 102),(R (R (R Z5532 u36 36) u90 90) u100 100),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2757,(R (R Z6379 u24 24) u88 88),Z2757,Z2757⟩⟩,⟨⟨(R u70 Z281 70),Z3729,Z7412,(R u70 Z281 70)⟩,⟨(R Z1153 u24 24),(R (R (R Z4861 u36 36) u100 100) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2139,Z5743,Z2139,Z2139⟩,⟨(R u49 Z2926 49),(R Z6486 u92 92),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u76 Z496 76),Z3982,(R (R Z7557 u24 24) u88 88),(R u76 Z496 76)⟩,⟨Z1396,(R Z5172 u106 106),Z1396,Z1396⟩,⟨Z2360,Z5992,Z2360,Z2360⟩,⟨(R u127 Z3165 127),Z6638,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4374 u90 90),Z7722,(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5335 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2542 49),(R Z6203 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3274 63),(R (R Z7090 u24 24) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3613,(R Z7278 u82 82),(R u70 (R u65 Z62 65) 70)⟩,⟨Z984,Z4706,Z984,Z984⟩,⟨Z2009,(R (R Z5567 u90 90) u106 106),Z2009,Z2009⟩,⟨(R u102 Z2793 102),(R (R Z6400 u24 24) u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u15 Z309 15),Z3765,(R (R (R Z7502 u24 24) u88 88) u92 92),(R u15 Z309 15)⟩,⟨Z1261,Z5057,Z1261,Z1261⟩,⟨Z2155,(R (R Z5776 u36 36) u100 100),Z2155,Z2155⟩,⟨Z2984,Z6526,Z2984,Z2984⟩⟩,⟨⟨(R u76 Z595 76),Z4122,(R Z7577 u92 92),(R u76 Z595 76)⟩,⟨Z1491,Z5204,Z1491,Z1491⟩,⟨(R u102 Z2394 102),Z6026,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3203,Z6679,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4432 u36 36) u100 100),Z7827,(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5372,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2594,(R (R Z6240 u24 24) u88 88),Z2594,Z2594⟩,⟨Z3324,Z7122,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3645,(R (R Z7315 u24 24) u88 88),(R u65 Z118 65)⟩,⟨Z1031,Z4780,Z1031,Z1031⟩,⟨Z2050,(R (R Z5611 u36 36) u100 100),Z2050,Z2050⟩,⟨(R u127 Z2840 127),Z6431,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z379 u6 6) u24 24),Z3817,(R (R Z7518 u24 24) u88 88),(R (R Z379 u6 6) u24 24)⟩,⟨Z1295,(R Z5103 u90 90),Z1295,Z1295⟩,⟨Z2240,Z5834,Z2240,Z2240⟩,⟨(R u127 (R u124 Z3050 124) 127),Z6555,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4178,(R Z7642 u92 92),(R u79 Z646 79)⟩,⟨Z1508,(R Z5261 u106 106),Z1508,Z1508⟩,⟨Z2479,Z6132,Z2479,Z2479⟩,⟨Z3227,(R (R Z6795 u24 24) u88 88),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z788 79),Z4498,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1788 u36 36),Z5411,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2636 113),Z6318,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3412,(R Z7175 u82 82),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3690,Z7375,(R u76 Z181 76)⟩,⟨Z1074,(R Z4821 u90 90),Z1074,Z1074⟩,⟨Z2089,(R Z5680 u106 106),Z2089,Z2089⟩,⟨Z2886,(R Z6460 u92 92),Z2886,Z2886⟩⟩,⟨⟨(R u65 Z447 65),Z3874,(R (R Z7537 u24 24) u88 88),(R u65 Z447 65)⟩,⟨Z1343,Z5137,Z1343,Z1343⟩,⟨Z2319,Z5870,Z2319,Z2319⟩,⟨(R u124 (R Z3120 u92 92) 124),Z6600,(R u124 (R Z3120 u92 92) 124),(R u124 (R Z3120 u92 92) 124)⟩⟩,⟨⟨(R u70 Z702 70),Z4270,(R Z7682 u92 92),(R u70 Z702 70)⟩,⟨Z1534,(R Z5297 u106 106),Z1534,Z1534⟩,⟨(R u113 Z2526 113),Z6168,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3253 127),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z885,(R (R (R Z4564 u36 36) u100 100) u106 106),Z885,Z885⟩,⟨(R Z1896 u38 38),(R (R Z5469 u36 36) u100 100),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2700,(R (R Z6359 u24 24) u88 88),Z2700,Z2700⟩,⟨Z3495,(R (R (R Z7210 u24 24) u82 82) u88 88),Z3495,Z3495⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33248 ok33248)
